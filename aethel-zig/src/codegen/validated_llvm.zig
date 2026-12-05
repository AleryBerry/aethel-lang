const std = @import("std");

const Value = std.json.Value;
const Writer = std.Io.Writer;
pub const Error = std.mem.Allocator.Error || Writer.Error || error{UnsupportedMIR};

/// Emits the supported byte-record subsets of previously admitted source MIR.
pub fn emit(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer) Error!void {
    const parsed = std.json.parseFromSlice(Value, allocator, artifact, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedMIR,
    };
    defer parsed.deinit();

    const module = parsed.value;
    if (module != .object) return error.UnsupportedMIR;
    const foreign = module.object.get("calls");
    const record = if (foreign != null) try field(module, "record") else module;
    if (try natural(try field(record, "version")) != 16) return error.UnsupportedMIR;
    const fields = try array(try field(record, "fields"));
    const result = try natural(try field(record, "result"));
    if (result >= fields.len) return error.UnsupportedMIR;
    const body = try field(record, "body");

    if (foreign == null and try canOptimize(body)) {
        return emitOptimized(fields, body, result, writer);
    }
    var lower = Retained{ .writer = writer, .fields = fields.len };
    return lower.emit(fields, body, result, foreign);
}

fn canOptimize(body: Value) Error!bool {
    var current = body;
    while (current != .string) {
        const node = try operation(current);
        if (!std.mem.eql(u8, node.name, "assign") and !std.mem.eql(u8, node.name, "copy")) return false;
        current = try field(node.data, "next");
    }
    if (!std.mem.eql(u8, current.string, "done")) return error.UnsupportedMIR;
    return true;
}

fn emitOptimized(fields: []const Value, body: Value, result: usize, writer: *Writer) Error!void {
    try writer.writeAll(
        \\target triple = "x86_64-unknown-linux-gnu"
        \\
        \\define void @_start() noreturn nounwind {
        \\entry:
        \\
    );
    try writer.print("  %record = alloca [{d} x i8], align 1\n", .{fields.len});
    for (fields, 0..) |item, index| {
        const pair = try array(item);
        if (pair.len != 2 or pair[0] != .string) return error.UnsupportedMIR;
        const byte = try byteValue(pair[1]);
        try writer.print("  %field{d} = getelementptr [{d} x i8], ptr %record, i64 0, i64 {d}\n", .{ index, fields.len, index });
        try writer.print("  store i8 {d}, ptr %field{d}, align 1\n", .{ byte, index });
    }

    var current = body;
    var copy_count: usize = 0;
    while (current != .string) {
        if (current != .object or current.object.count() != 1) return error.UnsupportedMIR;
        const key = current.object.keys()[0];
        const node = current.object.values()[0];
        const target = try offset(try field(node, "target"), fields.len);
        if (std.mem.eql(u8, key, "assign")) {
            const byte = try byteValue(try field(node, "value"));
            try writer.print("  store i8 {d}, ptr %field{d}, align 1\n", .{ byte, target });
        } else if (std.mem.eql(u8, key, "copy")) {
            const source = try offset(try field(node, "source"), fields.len);
            try writer.print("  %copy{d} = load i8, ptr %field{d}, align 1\n", .{ copy_count, source });
            try writer.print("  store i8 %copy{d}, ptr %field{d}, align 1\n", .{ copy_count, target });
            copy_count += 1;
        } else return error.UnsupportedMIR;
        current = try field(node, "next");
    }
    if (!std.mem.eql(u8, current.string, "done")) return error.UnsupportedMIR;

    try writer.print("  %result = load i8, ptr %field{d}, align 1\n", .{result});
    try writer.writeAll(
        \\  %status = zext i8 %result to i64
        \\  call void asm sideeffect "syscall", "{rax},{rdi},~{rcx},~{r11},~{memory}"(i64 60, i64 %status)
        \\  unreachable
        \\}
        \\
    );
}

fn field(value: Value, name: []const u8) Error!Value {
    if (value != .object) return error.UnsupportedMIR;
    return value.object.get(name) orelse error.UnsupportedMIR;
}

fn array(value: Value) Error![]const Value {
    return if (value == .array) value.array.items else error.UnsupportedMIR;
}

fn natural(value: Value) Error!usize {
    if (value != .integer) return error.UnsupportedMIR;
    return std.math.cast(usize, value.integer) orelse error.UnsupportedMIR;
}

fn byteValue(value: Value) Error!u8 {
    if (value != .integer) return error.UnsupportedMIR;
    return std.math.cast(u8, value.integer) orelse error.UnsupportedMIR;
}

fn offset(value: Value, count: usize) Error!usize {
    const slot = try natural(try field(try field(value, "field"), "offset"));
    return if (slot < count) slot else error.UnsupportedMIR;
}

fn operation(value: Value) Error!struct { name: []const u8, data: Value } {
    if (value != .object or value.object.count() != 1) return error.UnsupportedMIR;
    return .{ .name = value.object.keys()[0], .data = value.object.values()[0] };
}

const Retained = struct {
    writer: *Writer,
    fields: usize,
    labels: usize = 0,

    const View = struct { slot: usize, parent: ?*const View };
    const Kind = enum {
        assign,
        copy,
        discard,
        subtractFrom,
        branch,
        repeatFrom,
        range,
        sequence,
        call,
        withView,
        reborrow,
    };

    // Keep source byte accesses and control flow in the linked image. LLVM's
    // assembler lays out labels, and Lean checks the resulting encodings.
    fn line(self: *Retained, comptime format: []const u8, args: anytype) Error!void {
        try self.writer.print("module asm \"" ++ format ++ "\"\n", args);
    }

    fn label(self: *Retained) usize {
        const next = self.labels;
        self.labels += 1;
        return next;
    }

    // Incoming Linux process stack supplies the red zone for this leaf entry.
    // Successive slots run down from RSP-1 so each fits a signed displacement.
    fn displacement(slot: usize) i16 {
        return -1 - @as(i16, @intCast(slot));
    }

    fn emit(self: *Retained, fields: []const Value, body: Value, result: usize, foreign: ?Value) Error!void {
        if (fields.len > 128) return error.UnsupportedMIR;
        try self.writer.writeAll("target triple = \"x86_64-unknown-linux-gnu\"\n");
        try self.line(".text", .{});
        try self.line(".globl _start", .{});
        try self.line(".type _start,@function", .{});
        try self.line("_start:", .{});
        for (fields, 0..) |item, index| {
            const pair = try array(item);
            if (pair.len != 2 or pair[0] != .string) return error.UnsupportedMIR;
            try self.line("movb ${d}, {d}(%rsp)", .{ try byteValue(pair[1]), displacement(index) });
        }
        try self.operations(body, null, self.fields);
        if (foreign) |calls| {
            for (try array(calls)) |call| try self.foreignCall(call);
        }
        try self.line("movzbl {d}(%rsp), %edi", .{displacement(result)});
        try self.line("movl $60, %eax", .{});
        try self.line("syscall", .{});
        try self.line(".size _start, .-_start", .{});
    }

    fn place(self: *Retained, value: Value, views: ?*const View) Error!usize {
        if (value != .object or value.object.count() != 1) return error.UnsupportedMIR;
        if (value.object.get("view")) |view| {
            var current = views;
            const index = try natural(try field(view, "index"));
            for (0..index) |_| current = (current orelse return error.UnsupportedMIR).parent;
            const slot = (current orelse return error.UnsupportedMIR).slot;
            if (try natural(try field(view, "offset")) != slot) return error.UnsupportedMIR;
            return slot;
        }
        return offset(value, self.fields);
    }

    fn load(self: *Retained, slot: usize) Error!void {
        try self.line("movb {d}(%rsp), %al", .{displacement(slot)});
    }

    fn store(self: *Retained, slot: usize) Error!void {
        try self.line("movb %al, {d}(%rsp)", .{displacement(slot)});
    }

    fn subtract(self: *Retained, amount: u8) Error!void {
        const enough = self.label();
        const done = self.label();
        try self.line("cmpb ${d}, %al", .{amount});
        try self.line("jae .Laethel{d}", .{enough});
        try self.line("movb $0, %al", .{});
        try self.line("jmp .Laethel{d}", .{done});
        try self.line(".Laethel{d}:", .{enough});
        try self.line("subb ${d}, %al", .{amount});
        try self.line(".Laethel{d}:", .{done});
    }

    fn compare(self: *Retained, operand: Value, views: ?*const View) Error!void {
        const node = try operation(operand);
        if (std.mem.eql(u8, node.name, "literal")) {
            try self.line("cmpb ${d}, %al", .{try byteValue(try field(node.data, "value"))});
        } else if (std.mem.eql(u8, node.name, "place")) {
            const slot = try self.place(try field(node.data, "target"), views);
            try self.line("cmpb {d}(%rsp), %al", .{displacement(slot)});
        } else return error.UnsupportedMIR;
    }

    fn operations(self: *Retained, body: Value, views: ?*const View, scratch: usize) Error!void {
        var current = body;
        while (current != .string) {
            const node = try operation(current);
            const data = node.data;
            switch (std.meta.stringToEnum(Kind, node.name) orelse return error.UnsupportedMIR) {
                .assign => try self.line("movb ${d}, {d}(%rsp)", .{
                    try byteValue(try field(data, "value")),
                    displacement(try self.place(try field(data, "target"), views)),
                }),
                .copy => {
                    try self.load(try self.place(try field(data, "source"), views));
                    try self.store(try self.place(try field(data, "target"), views));
                },
                .discard => try self.load(try self.place(try field(data, "place"), views)),
                .subtractFrom => {
                    try self.load(try self.place(try field(data, "source"), views));
                    try self.subtract(try byteValue(try field(data, "amount")));
                    try self.store(try self.place(try field(data, "target"), views));
                },
                .sequence, .call, .reborrow => try self.operations(try field(data, "body"), views, scratch),
                .withView => {
                    const slot = try natural(try field(data, "offset"));
                    if (slot >= self.fields) return error.UnsupportedMIR;
                    const view: View = .{ .slot = slot, .parent = views };
                    try self.operations(try field(data, "body"), &view, scratch);
                },
                .branch => try self.branch(data, views, scratch),
                .repeatFrom => try self.repeat(data, views, scratch),
                .range => try self.range(data, views, scratch),
            }
            current = try field(data, "next");
        }
        if (!std.mem.eql(u8, current.string, "done")) return error.UnsupportedMIR;
    }

    fn branch(self: *Retained, data: Value, views: ?*const View, scratch: usize) Error!void {
        const comparison = try field(data, "comparison");
        if (comparison != .string) return error.UnsupportedMIR;
        const KindOfComparison = enum { equal, unequal, less, lessEqual, greater, greaterEqual };
        const opposite: []const u8 = switch (std.meta.stringToEnum(KindOfComparison, comparison.string) orelse return error.UnsupportedMIR) {
            .equal => "jne",
            .unequal => "je",
            .less => "jae",
            .lessEqual => "ja",
            .greater => "jbe",
            .greaterEqual => "jb",
        };
        const otherwise = self.label();
        const done = self.label();
        try self.load(try self.place(try field(data, "place"), views));
        try self.compare(try field(data, "right"), views);
        try self.line("{s} .Laethel{d}", .{ opposite, otherwise });
        try self.operations(try field(data, "yes"), views, scratch);
        try self.line("jmp .Laethel{d}", .{done});
        try self.line(".Laethel{d}:", .{otherwise});
        try self.operations(try field(data, "no"), views, scratch);
        try self.line(".Laethel{d}:", .{done});
    }

    fn repeat(self: *Retained, data: Value, views: ?*const View, scratch: usize) Error!void {
        if (scratch >= 128) return error.UnsupportedMIR;
        const count = try field(try field(data, "iterations"), "countdown");
        const amount = try byteValue(try field(count, "amount"));
        const threshold = try byteValue(try field(count, "threshold"));
        if (amount == 0) return error.UnsupportedMIR;
        const start = self.label();
        const done = self.label();
        try self.load(try self.place(try field(data, "bound"), views));
        try self.store(scratch);
        try self.line(".Laethel{d}:", .{start});
        try self.load(scratch);
        try self.line("cmpb ${d}, %al", .{threshold});
        try self.line("jbe .Laethel{d}", .{done});
        try self.subtract(amount);
        try self.store(scratch);
        try self.operations(try field(data, "body"), views, scratch + 1);
        try self.line("jmp .Laethel{d}", .{start});
        try self.line(".Laethel{d}:", .{done});
    }

    fn loadOperand(self: *Retained, operand: Value, views: ?*const View) Error!void {
        const node = try operation(operand);
        if (std.mem.eql(u8, node.name, "literal")) {
            try self.line("movb ${d}, %al", .{try byteValue(try field(node.data, "value"))});
        } else if (std.mem.eql(u8, node.name, "place")) {
            try self.load(try self.place(try field(node.data, "target"), views));
        } else return error.UnsupportedMIR;
    }

    fn range(self: *Retained, data: Value, views: ?*const View, scratch: usize) Error!void {
        if (scratch + 1 >= 128) return error.UnsupportedMIR;
        const start = self.label();
        const done = self.label();
        try self.loadOperand(try field(data, "first"), views);
        try self.store(scratch);
        try self.loadOperand(try field(data, "stop"), views);
        try self.store(scratch + 1);
        try self.line(".Laethel{d}:", .{start});
        try self.load(scratch);
        try self.line("cmpb {d}(%rsp), %al", .{displacement(scratch + 1)});
        try self.line("jae .Laethel{d}", .{done});
        try self.line("subb $255, %al", .{});
        try self.store(scratch);
        try self.operations(try field(data, "body"), views, scratch + 2);
        try self.line("jmp .Laethel{d}", .{start});
        try self.line(".Laethel{d}:", .{done});
    }

    fn foreignCall(self: *Retained, call: Value) Error!void {
        const args = try array(try field(call, "fields"));
        if (args.len != 1) return error.UnsupportedMIR;
        const arg = try array(args[0]);
        if (arg.len != 2 or arg[1] != .string or !std.mem.eql(u8, arg[1].string, "exclusive")) return error.UnsupportedMIR;
        const slot = try natural(arg[0]);
        if (slot >= self.fields) return error.UnsupportedMIR;

        const symbol = try field(try field(call, "target"), "symbol");
        if (symbol != .string or symbol.string.len == 0) return error.UnsupportedMIR;
        if (!(std.ascii.isAlphabetic(symbol.string[0]) or symbol.string[0] == '_')) return error.UnsupportedMIR;
        for (symbol.string) |char| {
            if (!(std.ascii.isAlphanumeric(char) or char == '_')) return error.UnsupportedMIR;
        }
        try self.line("leaq {d}(%rsp), %rdi", .{displacement(slot)});
        try self.line("movl $1, %esi", .{});
        // Reserve the entire red zone before CALL so the callee and return
        // address cannot overwrite the caller's record slots.
        try self.line("subq $128, %rsp", .{});
        try self.line("call {s}", .{symbol.string});
        try self.line("addq $128, %rsp", .{});
    }
};

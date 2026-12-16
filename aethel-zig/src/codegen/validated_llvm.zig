const std = @import("std");

const Value = std.json.Value;
const Writer = std.Io.Writer;
pub const Error = std.mem.Allocator.Error || Writer.Error || error{UnsupportedMIR};

fn isFloatBinTag(tag: []const u8) bool {
    return std.mem.eql(u8, tag, "fadd") or std.mem.eql(u8, tag, "fsub") or
        std.mem.eql(u8, tag, "fmul") or std.mem.eql(u8, tag, "fdiv");
}

/// Emits the supported byte-record subsets of previously admitted source MIR.
pub fn emit(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer) Error!void {
    return emitTarget(allocator, artifact, writer, false, false);
}

const PackedAccess = struct { owner: usize, read: ?usize = null, write: ?[2]usize = null };
const PackedPlan = struct {
    version: u8,
    alignment: usize,
    owner: usize,
    producer: Value,
    incoming: ?u8,
    initial: []const u8,
    final: []const u8,
    operations: []const PackedAccess,
    status: u8,

    fn validate(self: PackedPlan) Error!void {
        if (self.version != 1 or self.initial.len == 0 or self.initial.len > 128 or
            self.alignment > 16 or !std.math.isPowerOfTwo(self.alignment)) return error.UnsupportedMIR;
        var storage: [128]u8 = undefined;
        const bytes = storage[0..self.initial.len];
        @memcpy(bytes, self.initial);
        for (self.operations) |op| {
            if (op.owner != self.owner) return error.UnsupportedMIR;
            if (op.read) |index| {
                if (op.write != null or index >= bytes.len) return error.UnsupportedMIR;
            } else {
                const write = op.write orelse return error.UnsupportedMIR;
                if (write[0] >= bytes.len) return error.UnsupportedMIR;
                bytes[write[0]] = std.math.cast(u8, write[1]) orelse return error.UnsupportedMIR;
            }
        }
        if (!std.mem.eql(u8, bytes, self.final)) return error.UnsupportedMIR;
    }

    fn nibblePair(self: PackedPlan, layout: Value) Error!bool {
        const accesses = [_]PackedAccess{
            .{ .owner = 0, .read = 0 },
            .{ .owner = 0, .write = .{ 0, 0xa6 } },
            .{ .owner = 0, .read = 0 },
        };
        if (self.initial.len != 1 or self.initial[0] != 0xa3 or self.status != 10 or
            self.operations.len != accesses.len) return false;
        for (self.operations, accesses) |actual, expected| if (!std.meta.eql(actual, expected)) return false;
        const fields = try array(try field(layout, "fields"));
        if (fields.len != 2) return false;
        for (fields, 0..) |f, i| {
            const path = try array(try field(f, "path"));
            if (path.len != 1 or try natural(path[0]) != i or try natural(try field(f, "width")) != 4 or
                try natural(try field(f, "byteOffset")) != 0 or try natural(try field(f, "bitOffset")) != 4 * i)
                return false;
        }
        return true;
    }
};

fn parseJson(comptime T: type, allocator: std.mem.Allocator, text: []const u8) Error!std.json.Parsed(T) {
    return std.json.parseFromSlice(T, allocator, text, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedMIR,
    };
}

/// Emit the validated byte schedule verbatim. Each access uses the entry
/// stack's aligned red zone, with increasing offsets starting at RSP-128.
pub fn emitPacked(zig_entry: bool, allocator: std.mem.Allocator, artifact: []const u8, admitted: []const u8, writer: *Writer) Error!void {
    const candidate = try parseJson(Value, allocator, artifact);
    defer candidate.deinit();
    const parsed = try parseJson(PackedPlan, allocator, admitted);
    defer parsed.deinit();
    const plan = parsed.value;
    try plan.validate();
    const layout = try field(candidate.value, "layout");
    if (try natural(try field(candidate.value, "version")) != 2 or plan.producer != .null or plan.incoming != null or
        try natural(try field(layout, "alignment")) != plan.alignment or
        try natural(try field(layout, "byteCount")) != plan.initial.len) return error.UnsupportedMIR;
    for (try array(try field(candidate.value, "operations"))) |op| {
        if (std.mem.eql(u8, (try operation(op)).name, "fork")) return error.UnsupportedMIR;
    }

    var lower = Retained{ .zig_entry = zig_entry, .writer = writer, .fields = plan.initial.len };
    try lower.begin();
    if (try plan.nibblePair(layout)) {
        // Keep the original retained arithmetic example and its slot mapping.
        try lower.storeByte(0, plan.initial[0]);
        try lower.load(0);
        try lower.line("andb $240, %al", .{});
        try lower.line("orb ${d}, %al", .{plan.final[0] & 15});
        try lower.store(0);
        try lower.load(0);
        try lower.line("shrb $4, %al", .{});
    } else {
        try lower.packedSchedule(plan);
    }
    if (zig_entry) try lower.line("movzx %al, %edi", .{}) else try lower.line("movzbl %al, %edi", .{});
    try lower.exit();
}

/// The admitted mixed producer chooses the third shared view through two
/// comparisons, copies its byte to the first record, then returns that byte.
/// Keep the guards in the linked image and require the certified handoff.
pub fn emitMixed(zig_entry: bool, allocator: std.mem.Allocator, artifact: []const u8, admitted: []const u8, writer: *Writer) Error!void {
    const candidate = try parseJson(Value, allocator, artifact);
    defer candidate.deinit();
    const parsed = try parseJson(PackedPlan, allocator, admitted);
    defer parsed.deinit();
    const plan = parsed.value;
    try plan.validate();
    const producer = plan.producer;
    if (try natural(try field(candidate.value, "version")) != 1 or
        try natural(try field(producer, "version")) != 1 or try natural(try field(producer, "result")) != 1 or
        plan.alignment != 1 or plan.initial.len > 122 or plan.incoming != 37) return error.UnsupportedMIR;

    const records = try array(try field(producer, "records"));
    if (records.len != 3) return error.UnsupportedMIR;
    var lower = Retained{ .zig_entry = zig_entry, .writer = writer, .fields = 6 };
    try lower.begin();
    for (records, 0..) |record, i| {
        const pair = try array(record);
        if (pair.len != 2) return error.UnsupportedMIR;
        const fields = try array(pair[1]);
        if (fields.len != 2) return error.UnsupportedMIR;
        for (fields, 0..) |item, j| {
            const entry = try array(item);
            if (entry.len != 2) return error.UnsupportedMIR;
            try lower.storeByte(2 * i + j, try byteValue(entry[1]));
        }
    }

    var choice = try field(producer, "choice");
    for (0..2) |i| {
        const branch = try field(choice, "nested");
        if (try natural(try field(branch, "guard")) != 2 * i) return error.UnsupportedMIR;
        try lower.guardLiteral(2 * i, branch, "je");
        choice = try field(branch, "no");
    }
    if (try natural(try field(try field(try field(choice, "field"), "field"), "handle")) != 4)
        return error.UnsupportedMIR;
    const caller = try field(try field(producer, "callerLoan"), "branch");
    try lower.guardLiteral(4, caller, "jne");
    try lower.load(4);
    try lower.store(1);
    try lower.load(1);
    try lower.line("cmpb ${d}, %al", .{plan.incoming.?});
    try lower.line("jne .LbadHandoff", .{});
    try lower.packedSchedule(plan);
    try lower.line("jmp .LpackedExit", .{});
    try lower.line(".LbadHandoff:", .{});
    try lower.line("movb $1, %al", .{});
    try lower.line(".LpackedExit:", .{});
    if (zig_entry) try lower.line("movzx %al, %edi", .{}) else try lower.line("movzbl %al, %edi", .{});
    try lower.exit();
}

/// AArch64 currently supports only a Lean-admitted, constant fix64 result.
pub fn emitFixedArm(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer) Error!void {
    return emitTarget(allocator, artifact, writer, true, false);
}

pub fn emitZigRecord(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer) Error!void {
    return emitTarget(allocator, artifact, writer, false, true);
}

fn emitTarget(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer, arm: bool, zig_entry: bool) Error!void {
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

    if (arm) {
        const contract = try field(record, "contract");
        if (foreign != null or contract != .string or !std.mem.eql(u8, contract.string, "aethel-fix64-v1") or
            fields.len != 1 or body != .string or !std.mem.eql(u8, body.string, "done")) return error.UnsupportedMIR;
        const pair = try array(fields[result]);
        if (pair.len != 2 or pair[0] != .string or !std.mem.eql(u8, pair[0].string, "answer")) return error.UnsupportedMIR;
        const status = try byteValue(pair[1]);
        try writer.print(
            \\target triple = "aarch64-unknown-linux-gnu"
            \\module asm ".text"
            \\module asm ".global _start"
            \\module asm ".p2align 2"
            \\module asm "_start:"
            \\module asm "movz w0, #{d}"
            \\module asm "movz w8, #93"
            \\module asm "svc #0"
            \\
        , .{status});
        return;
    }

    if (foreign == null and try canOptimize(body)) {
        if (zig_entry) return @import("validated_record.zig").emitExit(allocator, artifact, writer);
        return emitOptimized(fields, body, result, writer);
    }
    var lower = Retained{ .zig_entry = zig_entry, .writer = writer, .fields = fields.len };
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
    zig_entry: bool = false,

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
    fn zigAsm(comptime input: []const u8) []const u8 {
        const pos = std.mem.indexOfScalar(u8, input, '%') orelse return input;
        return input[0..pos] ++ "%%" ++ zigAsm(input[pos + 1 ..]);
    }

    fn line(self: *Retained, comptime format: []const u8, args: anytype) Error!void {
        if (self.zig_entry) {
            try self.writer.writeAll("        \\\\");
            try self.writer.print(comptime zigAsm(format), args);
            try self.writer.writeByte('\n');
            return;
        }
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

    fn begin(self: *Retained) Error!void {
        if (self.zig_entry) return self.writer.writeAll("pub export fn _start() callconv(.naked) noreturn {\n    asm volatile (\n");
        try self.writer.writeAll("target triple = \"x86_64-unknown-linux-gnu\"\n");
        try self.line(".text", .{});
        try self.line(".globl _start", .{});
        try self.line(".type _start,@function", .{});
        try self.line("_start:", .{});
    }

    fn emit(self: *Retained, fields: []const Value, body: Value, result: usize, foreign: ?Value) Error!void {
        if (fields.len > 128) return error.UnsupportedMIR;
        try self.begin();
        for (fields, 0..) |item, index| {
            const pair = try array(item);
            if (pair.len != 2 or pair[0] != .string) return error.UnsupportedMIR;
            try self.line("movb ${d}, {d}(%rsp)", .{ try byteValue(pair[1]), displacement(index) });
        }
        try self.operations(body, null, self.fields);
        if (foreign) |calls| {
            for (try array(calls)) |call| try self.foreignCall(call);
        }
        if (self.zig_entry) {
            try self.load(result);
            try self.line("movzx %al, %edi", .{});
        } else try self.line("movzbl {d}(%rsp), %edi", .{displacement(result)});
        try self.exit();
    }

    fn exit(self: *Retained) Error!void {
        try self.line("movl $60, %eax", .{});
        try self.line("syscall", .{});
        if (self.zig_entry) return self.writer.writeAll("    ::: .{.memory=true});\n}\n");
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

    fn guardLiteral(self: *Retained, slot: usize, branch_node: Value, comptime fail_if: []const u8) Error!void {
        const comparison = try field(branch_node, "comparison");
        if (comparison != .string or !std.mem.eql(u8, comparison.string, "equal")) return error.UnsupportedMIR;
        const literal = try field(try field(branch_node, "right"), "literal");
        try self.load(slot);
        try self.line("cmpb ${d}, %al", .{try byteValue(try field(literal, "value"))});
        try self.line(fail_if ++ " .LbadHandoff", .{});
    }

    fn packedSchedule(self: *Retained, plan: PackedPlan) Error!void {
        for (plan.initial, 0..) |byte, i| try self.storeByte(127 - i, byte);
        for (plan.operations) |op| {
            if (op.read) |index| {
                try self.load(127 - index);
            } else {
                const write = op.write.?;
                try self.storeByte(127 - write[0], @intCast(write[1]));
            }
        }
        try self.line("movb ${d}, %al", .{plan.status});
    }

    fn storeByte(self: *Retained, slot: usize, byte: u8) Error!void {
        try self.line("movb ${d}, {d}(%rsp)", .{ byte, displacement(slot) });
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

/// Emit direct LLVM IR for an admitted scalar/folded `aethel-point-mir` v2
/// artifact targeting a static x86-64 Linux ELF executable.
pub fn emitPointScalar(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer) Error!void {
    const parsed = try parseJson(Value, allocator, artifact);
    defer parsed.deinit();
    const root = parsed.value;
    if (root != .object) return error.UnsupportedMIR;
    const fmt = try field(root, "format");
    if (fmt != .string or !std.mem.eql(u8, fmt.string, "aethel-point-mir")) return error.UnsupportedMIR;
    if (try natural(try field(root, "version")) != 2) return error.UnsupportedMIR;
    const params = try array(try field(root, "parameters"));
    if (params.len != 0) return error.UnsupportedMIR;
    const result_width = try natural(try field(root, "resultWidth"));
    const entry_name = try field(root, "function");
    if (entry_name != .string or !std.mem.eql(u8, entry_name.string, "main") or result_width != 8) return error.UnsupportedMIR;
    const main_flow = try field(root, "flow");

    try writer.writeAll("target triple = \"x86_64-unknown-linux-gnu\"\n\n");

    if (root.object.get("functions")) |fns_val| {
        const fns = try array(fns_val);
        for (fns) |fn_node| {
            const items = try array(fn_node);
            if (items.len != 8 or items[0] != .string or !std.mem.eql(u8, items[0].string, "fn")) {
                return error.UnsupportedMIR;
            }
            if (items[1] != .string) return error.UnsupportedMIR;
            const fn_name = items[1].string;
            const fn_params = try array(items[2]);
            const fn_ret_width = try natural(items[3]);
            if (fn_ret_width == 0 or fn_ret_width > 64) return error.UnsupportedMIR;
            const fn_flow = items[7];

            var emitter = PointScalarEmitter{
                .allocator = allocator,
                .writer = writer,
                .is_entry = false,
                .result_width = fn_ret_width,
            };
            defer emitter.deinit();
            try emitter.emitFunction(fn_name, fn_params.len, fn_flow);
        }
    }

    var entry_emitter = PointScalarEmitter{
        .allocator = allocator,
        .writer = writer,
        .is_entry = true,
        .result_width = result_width,
    };
    defer entry_emitter.deinit();
    try entry_emitter.emitFunction("_start", 0, main_flow);
}

const PointScalarEmitter = struct {
    allocator: std.mem.Allocator,
    writer: *Writer,
    is_entry: bool,
    result_width: usize,
    next_tmp: usize = 0,
    next_lbl: usize = 0,
    slots: std.AutoHashMapUnmanaged(usize, void) = .empty,

    fn deinit(self: *PointScalarEmitter) void {
        self.slots.deinit(self.allocator);
    }

    fn tmp(self: *PointScalarEmitter) Error![]const u8 {
        const id = self.next_tmp;
        self.next_tmp += 1;
        return std.fmt.allocPrint(self.allocator, "%t{d}", .{id});
    }

    fn lbl(self: *PointScalarEmitter, prefix: []const u8) Error![]const u8 {
        const id = self.next_lbl;
        self.next_lbl += 1;
        return std.fmt.allocPrint(self.allocator, "{s}_{d}", .{ prefix, id });
    }

    fn u64Value(v: Value) Error!u64 {
        return switch (v) {
            .integer => |n| std.math.cast(u64, n) orelse return error.UnsupportedMIR,
            .number_string => |s| std.fmt.parseInt(u64, s, 10) catch return error.UnsupportedMIR,
            else => error.UnsupportedMIR,
        };
    }

    fn maskForWidth(width: usize) u64 {
        if (width >= 64) return std.math.maxInt(u64);
        return (@as(u64, 1) << @intCast(width)) - 1;
    }

    fn collectSlots(self: *PointScalarEmitter, node: Value) Error!void {
        const items = try array(node);
        if (items.len == 0 or items[0] != .string) return error.UnsupportedMIR;
        const tag = items[0].string;
        if (std.mem.eql(u8, tag, "return") or std.mem.eql(u8, tag, "cont") or std.mem.eql(u8, tag, "unreachable")) {
            return;
        } else if (std.mem.eql(u8, tag, "castWidth")) {
            if (items.len != 8) return error.UnsupportedMIR;
            try self.slots.put(self.allocator, try natural(items[1]), {});
            try self.collectSlots(items[7]);
        } else if (std.mem.eql(u8, tag, "bind")) {
            if (items.len != 4) return error.UnsupportedMIR;
            try self.slots.put(self.allocator, try natural(items[1]), {});
            try self.collectSlots(items[3]);
        } else if (isFloatBinTag(tag)) {
            if (items.len != 6) return error.UnsupportedMIR;
            try self.slots.put(self.allocator, try natural(items[1]), {});
            try self.collectSlots(items[5]);
        } else if (std.mem.eql(u8, tag, "call")) {
            if (items.len != 5) return error.UnsupportedMIR;
            try self.slots.put(self.allocator, try natural(items[1]), {});
            try self.collectSlots(items[4]);
        } else if (std.mem.eql(u8, tag, "bounds")) {
            if (items.len != 3) return error.UnsupportedMIR;
            try self.collectSlots(items[2]);
        } else if (std.mem.eql(u8, tag, "assert")) {
            if (items.len != 4) return error.UnsupportedMIR;
            try self.collectSlots(items[3]);
        } else if (std.mem.eql(u8, tag, "apply")) {
            if (items.len != 6) return error.UnsupportedMIR;
            try self.collectSlots(items[5]);
        } else if (std.mem.eql(u8, tag, "branch")) {
            if (items.len != 4) return error.UnsupportedMIR;
            try self.collectSlots(items[2]);
            try self.collectSlots(items[3]);
        } else if (std.mem.eql(u8, tag, "ifJoin")) {
            if (items.len != 5) return error.UnsupportedMIR;
            try self.collectSlots(items[2]);
            try self.collectSlots(items[3]);
            try self.collectSlots(items[4]);
        } else if (std.mem.eql(u8, tag, "while")) {
            if (items.len != 7) return error.UnsupportedMIR;
            for (try array(items[5])) |upd| {
                const pair = try array(upd);
                if (pair.len != 2) return error.UnsupportedMIR;
                try self.slots.put(self.allocator, try natural(pair[0]), {});
            }
            try self.collectSlots(items[4]);
            try self.collectSlots(items[6]);
        } else if (std.mem.eql(u8, tag, "whileUnmeasured")) {
            if (items.len != 6) return error.UnsupportedMIR;
            for (try array(items[4])) |upd| {
                const pair = try array(upd);
                if (pair.len != 2) return error.UnsupportedMIR;
                try self.slots.put(self.allocator, try natural(pair[0]), {});
            }
            try self.collectSlots(items[3]);
            try self.collectSlots(items[5]);
        } else if (std.mem.eql(u8, tag, "for")) {
            if (items.len != 8) return error.UnsupportedMIR;
            try self.slots.put(self.allocator, try natural(items[1]), {});
            for (try array(items[6])) |upd| {
                const pair = try array(upd);
                if (pair.len != 2) return error.UnsupportedMIR;
                try self.slots.put(self.allocator, try natural(pair[0]), {});
            }
            try self.collectSlots(items[5]);
            try self.collectSlots(items[7]);
        } else {
            return error.UnsupportedMIR;
        }
    }

    fn emitFunction(self: *PointScalarEmitter, name: []const u8, param_count: usize, body: Value) Error!void {
        for (0..param_count) |p| {
            try self.slots.put(self.allocator, p, {});
        }
        try self.collectSlots(body);

        if (self.is_entry) {
            try self.writer.writeAll("define void @_start() noreturn nounwind {\nentry:\n");
        } else {
            try self.writer.print("define internal i64 @fn_{s}(", .{name});
            for (0..param_count) |p| {
                if (p != 0) try self.writer.writeAll(", ");
                try self.writer.print("i64 %p{d}", .{p});
            }
            try self.writer.writeAll(") nounwind {\nentry:\n");
        }

        var it = self.slots.keyIterator();
        while (it.next()) |slot_ptr| {
            try self.writer.print("  %slot_{d} = alloca i64, align 8\n", .{slot_ptr.*});
        }
        for (0..param_count) |p| {
            try self.writer.print("  store i64 %p{d}, ptr %slot_{d}, align 8\n", .{ p, p });
        }

        if (!try self.emitFlow(body)) {
            try self.writer.writeAll("  unreachable\n");
        }
        try self.writer.writeAll("}\n\n");
    }

    fn emitExpr(self: *PointScalarEmitter, node: Value) Error![]const u8 {
        const items = try array(node);
        if (items.len == 0 or items[0] != .string) return error.UnsupportedMIR;
        const tag = items[0].string;
        if (std.mem.eql(u8, tag, "local")) {
            if (items.len != 2) return error.UnsupportedMIR;
            const id = try natural(items[1]);
            const t = try self.tmp();
            try self.writer.print("  {s} = load i64, ptr %slot_{d}, align 8\n", .{ t, id });
            return t;
        }
        if (std.mem.eql(u8, tag, "constant")) {
            if (items.len != 2) return error.UnsupportedMIR;
            const val = try u64Value(items[1]);
            return std.fmt.allocPrint(self.allocator, "{d}", .{val});
        }
        if (std.mem.eql(u8, tag, "floatBits")) {
            if (items.len != 3) return error.UnsupportedMIR;
            const width = try natural(items[1]);
            if (width != 32 and width != 64) return error.UnsupportedMIR;
            const raw = try self.emitExpr(items[2]);
            if (width == 64) return raw;
            const masked = try self.tmp();
            try self.writer.print("  {s} = and i64 {s}, 4294967295\n", .{ masked, raw });
            return masked;
        }
        // Arithmetic is admitted only as a typed flow operation handled by
        // emitFloatBin. Never route a legacy expression-form float opcode
        // through the integer expression fallback below.
        if (isFloatBinTag(tag) or std.mem.eql(u8, tag, "floatConst")) return error.UnsupportedMIR;
        if (std.mem.eql(u8, tag, "mulConst")) {
            if (items.len != 3) return error.UnsupportedMIR;
            const c = try u64Value(items[1]);
            const rhs = try self.emitExpr(items[2]);
            const t = try self.tmp();
            try self.writer.print("  {s} = mul i64 {d}, {s}\n", .{ t, c, rhs });
            return t;
        }
        if (std.mem.eql(u8, tag, "wrap")) {
            if (items.len != 3) return error.UnsupportedMIR;
            const width = try natural(items[1]);
            const inner = try self.emitExpr(items[2]);
            if (width == 0) return "0";
            if (width >= 64) return inner;
            const t = try self.tmp();
            try self.writer.print("  {s} = and i64 {s}, {d}\n", .{ t, inner, maskForWidth(width) });
            return t;
        }
        if (items.len != 3) return error.UnsupportedMIR;
        const lhs = try self.emitExpr(items[1]);
        const rhs = try self.emitExpr(items[2]);
        if (std.mem.eql(u8, tag, "subSat")) {
            const cmp = try self.tmp();
            const diff = try self.tmp();
            const res = try self.tmp();
            try self.writer.print("  {s} = icmp ugt i64 {s}, {s}\n", .{ cmp, lhs, rhs });
            try self.writer.print("  {s} = sub i64 {s}, {s}\n", .{ diff, lhs, rhs });
            try self.writer.print("  {s} = select i1 {s}, i64 {s}, i64 0\n", .{ res, cmp, diff });
            return res;
        }
        if (std.mem.eql(u8, tag, "min") or std.mem.eql(u8, tag, "max")) {
            const pred = if (std.mem.eql(u8, tag, "min")) "ult" else "ugt";
            const cmp = try self.tmp();
            const res = try self.tmp();
            try self.writer.print("  {s} = icmp {s} i64 {s}, {s}\n", .{ cmp, pred, lhs, rhs });
            try self.writer.print("  {s} = select i1 {s}, i64 {s}, i64 {s}\n", .{ res, cmp, lhs, rhs });
            return res;
        }
        const llvm_op: []const u8 = if (std.mem.eql(u8, tag, "add"))
            "add"
        else if (std.mem.eql(u8, tag, "mul"))
            "mul"
        else if (std.mem.eql(u8, tag, "div"))
            "udiv"
        else if (std.mem.eql(u8, tag, "mod"))
            "urem"
        else if (std.mem.eql(u8, tag, "bitAnd"))
            "and"
        else if (std.mem.eql(u8, tag, "bitOr"))
            "or"
        else if (std.mem.eql(u8, tag, "bitXor"))
            "xor"
        else if (std.mem.eql(u8, tag, "shiftLeft"))
            "shl"
        else if (std.mem.eql(u8, tag, "shiftRight"))
            "lshr"
        else
            return error.UnsupportedMIR;

        const t = try self.tmp();
        try self.writer.print("  {s} = {s} i64 {s}, {s}\n", .{ t, llvm_op, lhs, rhs });
        return t;
    }

    fn emitFloatBin(self: *PointScalarEmitter, items: []const Value) Error!void {
        if (items.len != 6 or items[2] != .integer) return error.UnsupportedMIR;
        const width = try natural(items[2]);
        if (width != 32 and width != 64) return error.UnsupportedMIR;
        for (items[3..5]) |operand| {
            const typed = try array(operand);
            if (typed.len != 3 or typed[0] != .string or
                !std.mem.eql(u8, typed[0].string, "floatBits") or
                try natural(typed[1]) != width) return error.UnsupportedMIR;
        }
        const tag = items[0].string;
        const opcode: []const u8 = if (std.mem.eql(u8, tag, "fadd")) "fadd"
            else if (std.mem.eql(u8, tag, "fsub")) "fsub"
            else if (std.mem.eql(u8, tag, "fmul")) "fmul"
            else if (std.mem.eql(u8, tag, "fdiv")) "fdiv"
            else return error.UnsupportedMIR;
        const id = try natural(items[1]);
        const int_ty: []const u8 = if (width == 32) "i32" else "i64";
        const float_ty: []const u8 = if (width == 32) "float" else "double";
        const lhs64 = try self.emitExpr(items[3]);
        const rhs64 = try self.emitExpr(items[4]);
        var lhs = lhs64;
        var rhs = rhs64;
        if (width == 32) {
            lhs = try self.tmp();
            rhs = try self.tmp();
            try self.writer.print("  {s} = trunc i64 {s} to i32\n", .{ lhs, lhs64 });
            try self.writer.print("  {s} = trunc i64 {s} to i32\n", .{ rhs, rhs64 });
        }
        const lhs_f = try self.tmp();
        const rhs_f = try self.tmp();
        const result_f = try self.tmp();
        const result_i = try self.tmp();
        try self.writer.print("  {s} = bitcast {s} {s} to {s}\n", .{ lhs_f, int_ty, lhs, float_ty });
        try self.writer.print("  {s} = bitcast {s} {s} to {s}\n", .{ rhs_f, int_ty, rhs, float_ty });
        // No fast-math or contract flags: each MIR operation rounds on its own.
        try self.writer.print("  {s} = {s} {s} {s}, {s}\n", .{ result_f, opcode, float_ty, lhs_f, rhs_f });
        try self.writer.print("  {s} = bitcast {s} {s} to {s}\n", .{ result_i, float_ty, result_f, int_ty });

        const exp_mask: u64 = if (width == 32) 0x7f800000 else 0x7ff0000000000000;
        const frac_mask: u64 = if (width == 32) 0x007fffff else 0x000fffffffffffff;
        const canonical_nan: u64 = if (width == 32) 0x7fc00000 else 0x7ff8000000000000;
        const exp_bits = try self.tmp();
        const frac_bits = try self.tmp();
        const exp_all_ones = try self.tmp();
        const frac_nonzero = try self.tmp();
        const is_nan = try self.tmp();
        const canonical = try self.tmp();
        try self.writer.print("  {s} = and {s} {s}, {d}\n", .{ exp_bits, int_ty, result_i, exp_mask });
        try self.writer.print("  {s} = and {s} {s}, {d}\n", .{ frac_bits, int_ty, result_i, frac_mask });
        try self.writer.print("  {s} = icmp eq {s} {s}, {d}\n", .{ exp_all_ones, int_ty, exp_bits, exp_mask });
        try self.writer.print("  {s} = icmp ne {s} {s}, 0\n", .{ frac_nonzero, int_ty, frac_bits });
        try self.writer.print("  {s} = and i1 {s}, {s}\n", .{ is_nan, exp_all_ones, frac_nonzero });
        try self.writer.print("  {s} = select i1 {s}, {s} {d}, {s} {s}\n", .{ canonical, is_nan, int_ty, canonical_nan, int_ty, result_i });
        var raw64 = canonical;
        if (width == 32) {
            raw64 = try self.tmp();
            try self.writer.print("  {s} = zext i32 {s} to i64\n", .{ raw64, canonical });
        }
        try self.writer.print("  store i64 {s}, ptr %slot_{d}, align 8\n", .{ raw64, id });
    }

    fn emitProp(self: *PointScalarEmitter, node: Value) Error![]const u8 {
        const items = try array(node);
        if (items.len == 0 or items[0] != .string) return error.UnsupportedMIR;
        const tag = items[0].string;
        if (std.mem.eql(u8, tag, "true")) return "1";
        if (std.mem.eql(u8, tag, "false")) return "0";
        if (std.mem.eql(u8, tag, "not")) {
            if (items.len != 2) return error.UnsupportedMIR;
            const inner = try self.emitProp(items[1]);
            const t = try self.tmp();
            try self.writer.print("  {s} = xor i1 {s}, 1\n", .{ t, inner });
            return t;
        }
        if (items.len != 3) return error.UnsupportedMIR;
        if (std.mem.eql(u8, tag, "and") or std.mem.eql(u8, tag, "or")) {
            const lhs = try self.emitProp(items[1]);
            const rhs = try self.emitProp(items[2]);
            const t = try self.tmp();
            try self.writer.print("  {s} = {s} i1 {s}, {s}\n", .{ t, tag, lhs, rhs });
            return t;
        }
        if (std.mem.eql(u8, tag, "imp")) {
            const lhs = try self.emitProp(items[1]);
            const rhs = try self.emitProp(items[2]);
            const nl = try self.tmp();
            const t = try self.tmp();
            try self.writer.print("  {s} = xor i1 {s}, 1\n", .{ nl, lhs });
            try self.writer.print("  {s} = or i1 {s}, {s}\n", .{ t, nl, rhs });
            return t;
        }
        const pred: []const u8 = if (std.mem.eql(u8, tag, "eq"))
            "eq"
        else if (std.mem.eql(u8, tag, "ne"))
            "ne"
        else if (std.mem.eql(u8, tag, "le"))
            "ule"
        else if (std.mem.eql(u8, tag, "lt"))
            "ult"
        else
            return error.UnsupportedMIR;
        const lhs = try self.emitExpr(items[1]);
        const rhs = try self.emitExpr(items[2]);
        const t = try self.tmp();
        try self.writer.print("  {s} = icmp {s} i64 {s}, {s}\n", .{ t, pred, lhs, rhs });
        return t;
    }

    fn emitUpdates(self: *PointScalarEmitter, updates_val: Value) Error!void {
        const updates = try array(updates_val);
        if (updates.len == 0) return;
        const vals = try self.allocator.alloc([]const u8, updates.len);
        const ids = try self.allocator.alloc(usize, updates.len);
        for (updates, 0..) |upd, i| {
            const pair = try array(upd);
            if (pair.len != 2) return error.UnsupportedMIR;
            ids[i] = try natural(pair[0]);
            vals[i] = try self.emitExpr(pair[1]);
        }
        for (ids, vals) |id, val| {
            try self.writer.print("  store i64 {s}, ptr %slot_{d}, align 8\n", .{ val, id });
        }
    }

    fn emitFlow(self: *PointScalarEmitter, node: Value) Error!bool {
        const items = try array(node);
        if (items.len == 0 or items[0] != .string) return error.UnsupportedMIR;
        const tag = items[0].string;
        if (std.mem.eql(u8, tag, "return")) {
            if (items.len != 2) return error.UnsupportedMIR;
            const val = try self.emitExpr(items[1]);
            if (self.is_entry) {
                var status = val;
                if (self.result_width < 64) {
                    const masked = try self.tmp();
                    try self.writer.print("  {s} = and i64 {s}, {d}\n", .{ masked, val, maskForWidth(self.result_width) });
                    status = masked;
                }
                try self.writer.print(
                    "  call void asm sideeffect \"syscall\", \"{{rax}},{{rdi}},~{{rcx}},~{{r11}},~{{memory}}\"(i64 60, i64 {s})\n  unreachable\n",
                    .{status},
                );
            } else {
                try self.writer.print("  ret i64 {s}\n", .{val});
            }
            return true;
        }
        if (std.mem.eql(u8, tag, "cont")) return false;
        if (std.mem.eql(u8, tag, "unreachable")) {
            try self.writer.writeAll("  unreachable\n");
            return true;
        }
        if (std.mem.eql(u8, tag, "castWidth")) {
            if (items.len != 8 or items[3] != .bool or items[5] != .bool) return error.UnsupportedMIR;
            const id = try natural(items[1]);
            const src = try natural(items[2]);
            const dst = try natural(items[4]);
            if (src == 0 or src > 64 or dst == 0 or dst > 64) return error.UnsupportedMIR;
            // This scalar backend has no numerical float conversion path.
            if (items[3].bool or items[5].bool) return error.UnsupportedMIR;
            const value = try self.emitExpr(items[6]);
            const masked = try self.tmp();
            try self.writer.print("  {s} = and i64 {s}, {d}\n", .{ masked, value, maskForWidth(dst) });
            try self.writer.print("  store i64 {s}, ptr %slot_{d}, align 8\n", .{ masked, id });
            return self.emitFlow(items[7]);
        }
        if (std.mem.eql(u8, tag, "bind")) {
            if (items.len != 4) return error.UnsupportedMIR;
            const id = try natural(items[1]);
            const val = try self.emitExpr(items[2]);
            try self.writer.print("  store i64 {s}, ptr %slot_{d}, align 8\n", .{ val, id });
            return self.emitFlow(items[3]);
        }
        if (isFloatBinTag(tag)) {
            try self.emitFloatBin(items);
            return self.emitFlow(items[5]);
        }
        if (std.mem.eql(u8, tag, "call")) {
            if (items.len != 5 or items[2] != .string) return error.UnsupportedMIR;
            const id = try natural(items[1]);
            const callee = items[2].string;
            const args = try array(items[3]);
            const arg_vals = try self.allocator.alloc([]const u8, args.len);
            for (args, 0..) |a, i| arg_vals[i] = try self.emitExpr(a);
            const res = try self.tmp();
            try self.writer.print("  {s} = call i64 @fn_{s}(", .{ res, callee });
            for (arg_vals, 0..) |av, i| {
                if (i != 0) try self.writer.writeAll(", ");
                try self.writer.print("i64 {s}", .{av});
            }
            try self.writer.writeAll(")\n");
            try self.writer.print("  store i64 {s}, ptr %slot_{d}, align 8\n", .{ res, id });
            return self.emitFlow(items[4]);
        }
        if (std.mem.eql(u8, tag, "bounds")) {
            if (items.len != 3) return error.UnsupportedMIR;
            return self.emitFlow(items[2]);
        }
        if (std.mem.eql(u8, tag, "assert")) {
            if (items.len != 4) return error.UnsupportedMIR;
            return self.emitFlow(items[3]);
        }
        if (std.mem.eql(u8, tag, "apply")) {
            if (items.len != 6) return error.UnsupportedMIR;
            return self.emitFlow(items[5]);
        }
        if (std.mem.eql(u8, tag, "branch")) {
            if (items.len != 4) return error.UnsupportedMIR;
            const cond = try self.emitProp(items[1]);
            const lbl_yes = try self.lbl("then");
            const lbl_no = try self.lbl("else");
            try self.writer.print("  br i1 {s}, label %{s}, label %{s}\n", .{ cond, lbl_yes, lbl_no });
            try self.writer.print("{s}:\n", .{lbl_yes});
            if (!try self.emitFlow(items[2])) try self.writer.writeAll("  unreachable\n");
            try self.writer.print("{s}:\n", .{lbl_no});
            if (!try self.emitFlow(items[3])) try self.writer.writeAll("  unreachable\n");
            return true;
        }
        if (std.mem.eql(u8, tag, "ifJoin")) {
            if (items.len != 5) return error.UnsupportedMIR;
            const cond = try self.emitProp(items[1]);
            const lbl_yes = try self.lbl("then");
            const lbl_no = try self.lbl("else");
            const lbl_join = try self.lbl("join");
            try self.writer.print("  br i1 {s}, label %{s}, label %{s}\n", .{ cond, lbl_yes, lbl_no });
            try self.writer.print("{s}:\n", .{lbl_yes});
            if (!try self.emitFlow(items[2])) try self.writer.print("  br label %{s}\n", .{lbl_join});
            try self.writer.print("{s}:\n", .{lbl_no});
            if (!try self.emitFlow(items[3])) try self.writer.print("  br label %{s}\n", .{lbl_join});
            try self.writer.print("{s}:\n", .{lbl_join});
            return self.emitFlow(items[4]);
        }
        if (std.mem.eql(u8, tag, "while") or std.mem.eql(u8, tag, "whileUnmeasured")) {
            const unmeasured = std.mem.eql(u8, tag, "whileUnmeasured");
            if (items.len != (if (unmeasured) @as(usize, 6) else 7)) return error.UnsupportedMIR;
            const body_idx: usize = if (unmeasured) 3 else 4;
            const upd_idx: usize = if (unmeasured) 4 else 5;
            const next_idx: usize = if (unmeasured) 5 else 6;
            const lbl_cond = try self.lbl("while_cond");
            const lbl_body = try self.lbl("while_body");
            const lbl_exit = try self.lbl("while_exit");
            try self.writer.print("  br label %{s}\n{s}:\n", .{ lbl_cond, lbl_cond });
            const cond = try self.emitProp(items[1]);
            try self.writer.print("  br i1 {s}, label %{s}, label %{s}\n{s}:\n", .{ cond, lbl_body, lbl_exit, lbl_body });
            if (!try self.emitFlow(items[body_idx])) {
                try self.emitUpdates(items[upd_idx]);
                try self.writer.print("  br label %{s}\n", .{lbl_cond});
            }
            try self.writer.print("{s}:\n", .{lbl_exit});
            return self.emitFlow(items[next_idx]);
        }
        if (std.mem.eql(u8, tag, "for")) {
            if (items.len != 8) return error.UnsupportedMIR;
            const idx_slot = try natural(items[1]);
            const lo_val = try self.emitExpr(items[2]);
            const hi_val = try self.emitExpr(items[3]);
            try self.writer.print("  store i64 {s}, ptr %slot_{d}, align 8\n", .{ lo_val, idx_slot });
            const lbl_cond = try self.lbl("for_cond");
            const lbl_body = try self.lbl("for_body");
            const lbl_exit = try self.lbl("for_exit");
            try self.writer.print("  br label %{s}\n{s}:\n", .{ lbl_cond, lbl_cond });
            const cur = try self.tmp();
            const cond = try self.tmp();
            try self.writer.print("  {s} = load i64, ptr %slot_{d}, align 8\n", .{ cur, idx_slot });
            try self.writer.print("  {s} = icmp ult i64 {s}, {s}\n", .{ cond, cur, hi_val });
            try self.writer.print("  br i1 {s}, label %{s}, label %{s}\n{s}:\n", .{ cond, lbl_body, lbl_exit, lbl_body });
            if (!try self.emitFlow(items[5])) {
                try self.emitUpdates(items[6]);
                const cur2 = try self.tmp();
                const next_i = try self.tmp();
                try self.writer.print("  {s} = load i64, ptr %slot_{d}, align 8\n", .{ cur2, idx_slot });
                try self.writer.print("  {s} = add i64 {s}, 1\n", .{ next_i, cur2 });
                try self.writer.print("  store i64 {s}, ptr %slot_{d}, align 8\n", .{ next_i, idx_slot });
                try self.writer.print("  br label %{s}\n", .{lbl_cond});
            }
            try self.writer.print("{s}:\n", .{lbl_exit});
            return self.emitFlow(items[7]);
        }
        return error.UnsupportedMIR;
    }
};

test "emitPointScalar emits valid LLVM IR for folded and scalar point MIR v2" {
    var arena_impl = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_impl.deinit();
    const allocator = arena_impl.allocator();
    const mir =
        \\{"format":"aethel-point-mir","version":2,"source":{"entry":"main.aethel"},"function":"main","parameters":[],"resultWidth":8,"flow":["bind",0,["subSat",["constant",10],["constant",3]],["return",["local",0]]]}
    ;
    var buf: std.Io.Writer.Allocating = .init(allocator);
    try emitPointScalar(allocator, mir, &buf.writer);
    const ir = buf.written();
    try std.testing.expect(std.mem.indexOf(u8, ir, "target triple = \"x86_64-unknown-linux-gnu\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ir, "define void @_start() noreturn nounwind") != null);
    try std.testing.expect(std.mem.indexOf(u8, ir, "i64 60, i64") != null);
}

test "emitPointScalar lowers typed strict f32 and f64 operations and canonicalizes NaNs" {
    var arena_impl = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_impl.deinit();
    const allocator = arena_impl.allocator();
    const mir =
        \\{"format":"aethel-point-mir","version":2,"source":{"entry":"main.aethel"},"function":"main","parameters":[],"resultWidth":8,"flow":["fadd",0,32,["floatBits",32,["constant",1065353216]],["floatBits",32,["constant",1065353216]],["fdiv",1,64,["floatBits",64,["local",0]],["floatBits",64,["constant",0]], ["return",["local",1]]]]}
    ;
    var buf: std.Io.Writer.Allocating = .init(allocator);
    try emitPointScalar(allocator, mir, &buf.writer);
    const ir = buf.written();
    try std.testing.expect(std.mem.indexOf(u8, ir, " = fadd float ") != null);
    try std.testing.expect(std.mem.indexOf(u8, ir, " = fdiv double ") != null);
    try std.testing.expect(std.mem.indexOf(u8, ir, "select i1") != null);
    try std.testing.expect(std.mem.indexOf(u8, ir, "2143289344") != null);
    try std.testing.expect(std.mem.indexOf(u8, ir, "9221120237041090560") != null);
    try std.testing.expect(std.mem.indexOf(u8, ir, "contract") == null);
}

test "emitPointScalar rejects mistyped float raw-bit operands" {
    var arena_impl = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_impl.deinit();
    const allocator = arena_impl.allocator();
    const mir =
        \\{"format":"aethel-point-mir","version":2,"source":{"entry":"main.aethel"},"function":"main","parameters":[],"resultWidth":8,"flow":["fadd",0,32,["floatBits",64,["constant",0]],["floatBits",32,["constant",0]],["return",["constant",0]]]}
    ;
    var buf: std.Io.Writer.Allocating = .init(allocator);
    try std.testing.expectError(error.UnsupportedMIR, emitPointScalar(allocator, mir, &buf.writer));
}

test "emitPointScalar rejects legacy expression-form float opcodes" {
    var arena_impl = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_impl.deinit();
    const allocator = arena_impl.allocator();
    const mir =
        \\{"format":"aethel-point-mir","version":2,"source":{"entry":"main.aethel"},"function":"main","parameters":[],"resultWidth":8,"flow":["bind",0,["fadd",["constant",1065353216],["constant",1065353216]],["return",["local",0]]]}
    ;
    var buf: std.Io.Writer.Allocating = .init(allocator);
    try std.testing.expectError(error.UnsupportedMIR, emitPointScalar(allocator, mir, &buf.writer));
}

test "emitPointScalar rejects float casts instead of treating them as integer truncations" {
    var arena_impl = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_impl.deinit();
    const allocator = arena_impl.allocator();
    const mir =
        \\{"format":"aethel-point-mir","version":2,"source":{"entry":"main.aethel"},"function":"main","parameters":[],"resultWidth":8,"flow":["castWidth",0,32,true,64,true,["constant",1065353216],["return",["local",0]]]}
    ;
    var buf: std.Io.Writer.Allocating = .init(allocator);
    try std.testing.expectError(error.UnsupportedMIR, emitPointScalar(allocator, mir, &buf.writer));
}

test "emitPointScalar keeps float multiplication and subtraction as separate operations" {
    var arena_impl = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_impl.deinit();
    const allocator = arena_impl.allocator();
    const mir =
        \\{"format":"aethel-point-mir","version":2,"source":{"entry":"main.aethel"},"function":"main","parameters":[],"resultWidth":8,"flow":["fmul",0,32,["floatBits",32,["constant",1065353217]],["floatBits",32,["constant",1065353214]],["fsub",1,32,["floatBits",32,["local",0]],["floatBits",32,["constant",1065353216]],["return",["local",1]]]]}
    ;
    var buf: std.Io.Writer.Allocating = .init(allocator);
    try emitPointScalar(allocator, mir, &buf.writer);
    const ir = buf.written();
    const multiply_at = std.mem.indexOf(u8, ir, " = fmul float ") orelse return error.UnsupportedMIR;
    const subtract_at = std.mem.indexOf(u8, ir, " = fsub float ") orelse return error.UnsupportedMIR;
    try std.testing.expect(multiply_at < subtract_at);
    try std.testing.expect(std.mem.indexOf(u8, ir, "llvm.fma") == null);
}

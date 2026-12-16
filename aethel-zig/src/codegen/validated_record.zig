const std = @import("std");

const Value = std.json.Value;
const Writer = std.Io.Writer;
pub const Error = std.mem.Allocator.Error || Writer.Error || error{UnsupportedMIR};

/// Translate an admitted record operation tree to Zig. The record's byte
/// slots are its storage. A view changes which slot an operand names.
pub fn emit(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer) Error!void {
    const module = std.json.parseFromSliceLeaky(Value, allocator, artifact, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedMIR,
    };
    try writer.writeAll("const std = @import(\"std\");\n");
    try writer.writeAll("pub fn main() void {\n");
    const result = if (module == .object and module.object.contains("calls"))
        try emitBody(allocator, try field(module, "record"), try field(module, "calls"), writer)
    else
        try emitBody(allocator, module, null, writer);
    try writer.print("    const status = slots[{d}];\n    if (status != 0) std.process.exit(status);\n}}\n", .{result});
}

fn emitBody(allocator: std.mem.Allocator, module: Value, calls: ?Value, writer: *Writer) Error!usize {
    const format: Format = switch (try natural(try field(module, "version"))) {
        1 => .returned,
        16 => .single,
        else => return error.UnsupportedMIR,
    };
    var initial: std.ArrayList(u8) = .empty;
    defer initial.deinit(allocator);
    switch (format) {
        .single => try appendFields(allocator, &initial, try field(module, "fields")),
        .returned => for (try array(try field(module, "records"))) |record| {
            const pair = try array(record);
            if (pair.len != 2 or pair[0] != .string) return error.UnsupportedMIR;
            try appendFields(allocator, &initial, pair[1]);
        },
    }
    const result = try natural(try field(module, "result"));
    if (result >= initial.items.len) return error.UnsupportedMIR;
    try writer.print("    var slots: [{d}]u8 = .{{", .{initial.items.len});
    for (initial.items) |value| try writer.print("{d},", .{value});
    try writer.writeAll("};\n    _ = &slots;\n");
    const lower: Lower = .{ .writer = writer, .slots = initial.items.len, .format = format };
    switch (format) {
        .single => try lower.operations(try field(module, "body"), null, 0, 1),
        .returned => {
            try lower.operations(try field(module, "helperBody"), null, 0, 1);
            try lower.returnChoice(try field(module, "choice"), try field(module, "callerLoan"), 1);
            try lower.operations(try field(module, "callerTail"), null, 0, 1);
        },
    }
    if (calls) |foreign| try lower.foreignCalls(allocator, foreign);
    return result;
}

/// Lean specializes this physical schedule at the checked producer handoff.
/// Check that the generated producer reaches the same byte and that the
/// physical run produces the certified final image before reporting its result.
pub fn emitPacked(allocator: std.mem.Allocator, plan_text: []const u8, writer: *Writer) Error!void {
    const plan = std.json.parseFromSliceLeaky(Value, allocator, plan_text, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedMIR,
    };
    if (try natural(try field(plan, "version")) != 1) return error.UnsupportedMIR;
    const initial = try array(try field(plan, "initial"));
    const final = try array(try field(plan, "final"));
    if (initial.len != final.len) return error.UnsupportedMIR;
    const alignment = try natural(try field(plan, "alignment"));
    if (!std.math.isPowerOfTwo(alignment)) return error.UnsupportedMIR;
    const owner = try natural(try field(plan, "owner"));
    try writer.writeAll("const std = @import(\"std\");\n");
    const producer = try field(plan, "producer");
    try writer.writeAll("pub fn main() void {\n");
    if (producer != .null) {
        const result = try emitBody(allocator, producer, null, writer);
        try writer.print("    if (slots[{d}] != {d}) @panic(\"packed handoff mismatch\");\n", .{
            result, try byte(try field(plan, "incoming")),
        });
    }
    try writer.print("    var packed_bytes: [{d}]u8 align({d}) = .{{", .{ initial.len, alignment });
    for (initial) |value| try writer.print("{d},", .{try byte(value)});
    try writer.writeAll("};\n    const memory: [*]volatile u8 = &packed_bytes;\n");
    for (try array(try field(plan, "operations"))) |op| {
        if (try natural(try field(op, "owner")) != owner) return error.UnsupportedMIR;
        if (op.object.get("read")) |read| {
            const offset = try natural(read);
            if (offset >= initial.len) return error.UnsupportedMIR;
            try writer.print("    _ = memory[{d}];\n", .{offset});
        } else {
            const write = try array(try field(op, "write"));
            if (write.len != 2) return error.UnsupportedMIR;
            const offset = try natural(write[0]);
            if (offset >= initial.len) return error.UnsupportedMIR;
            try writer.print("    memory[{d}] = {d};\n", .{ offset, try byte(write[1]) });
        }
    }
    for (final, 0..) |value, offset| {
        try writer.print("    if (memory[{d}] != {d}) @panic(\"packed result image mismatch\");\n", .{
            offset, try byte(value),
        });
    }
    if (producer != .null) try writer.writeAll("    std.mem.doNotOptimizeAway(&slots);\n");
    const status = try byte(try field(plan, "status"));
    if (status != 0) try writer.print("    std.process.exit({d});\n", .{status});
    try writer.writeAll("}\n");
}

const Format = enum { single, returned };

fn appendFields(allocator: std.mem.Allocator, initial: *std.ArrayList(u8), values: Value) Error!void {
    for (try array(values)) |entry| {
        const pair = try array(entry);
        if (pair.len != 2 or pair[0] != .string) return error.UnsupportedMIR;
        try initial.append(allocator, try byte(pair[1]));
    }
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

fn byte(value: Value) Error!u8 {
    if (value != .integer) return error.UnsupportedMIR;
    return std.math.cast(u8, value.integer) orelse error.UnsupportedMIR;
}

const View = struct {
    parent: ?*const View,
    slot: usize,
    id: usize = 0,
};

const Lower = struct {
    writer: *Writer,
    slots: usize,
    format: Format,

    fn line(self: Lower, indent: usize, comptime format: []const u8, args: anytype) Error!void {
        try self.writer.splatByteAll(' ', 4 * indent);
        try self.writer.print(format, args);
        try self.writer.writeByte('\n');
    }

    fn slot(self: Lower, value: Value) Error!usize {
        const index = try natural(value);
        if (index >= self.slots) return error.UnsupportedMIR;
        return index;
    }

    fn viewSlot(views: ?*const View, index: usize) Error!usize {
        var current = views;
        var remaining = index;
        while (current) |view| : (current = view.parent) {
            if (remaining == 0) return view.slot;
            remaining -= 1;
        }
        return error.UnsupportedMIR;
    }

    fn namedView(views: ?*const View, id: usize) Error!usize {
        var current = views;
        while (current) |view| : (current = view.parent) {
            if (view.id == id) return view.slot;
        }
        return error.UnsupportedMIR;
    }

    fn viewId(base: usize, offset: Value) Error!usize {
        return std.math.add(usize, base, try natural(offset)) catch error.UnsupportedMIR;
    }

    fn place(self: Lower, value: Value, views: ?*const View, base: usize) Error!usize {
        if (value != .object) return error.UnsupportedMIR;
        if (self.format == .returned) {
            if (value.object.get("handle")) |handle| return self.slot(try field(handle, "id"));
            return namedView(views, try viewId(base, try field(try field(value, "view"), "id")));
        }
        if (value.object.get("field")) |at| return self.slot(try field(at, "offset"));
        const view = try field(value, "view");
        const resolved = try viewSlot(views, try natural(try field(view, "index")));
        if (resolved != try self.slot(try field(view, "offset"))) return error.UnsupportedMIR;
        return resolved;
    }

    const Operand = union(enum) {
        literal: u8,
        slot: usize,

        pub fn format(self: Operand, writer: *Writer) Writer.Error!void {
            switch (self) {
                .literal => |value| try writer.print("@as(u8, {d})", .{value}),
                .slot => |at| try writer.print("slots[{d}]", .{at}),
            }
        }
    };

    fn operand(self: Lower, value: Value, views: ?*const View, base: usize) Error!Operand {
        if (value != .object) return error.UnsupportedMIR;
        if (value.object.get("literal")) |literal| return .{ .literal = try byte(try field(literal, "value")) };
        return .{ .slot = try self.place(try field(try field(value, "place"), "target"), views, base) };
    }

    fn foreignCalls(self: Lower, allocator: std.mem.Allocator, value: Value) Error!void {
        for (try array(value), 0..) |call, index| {
            const name = try field(call, "name");
            if (name != .string) return error.UnsupportedMIR;
            const bridge_symbol = try @import("../interop/rust_symbol.zig").validated(allocator, name.string);
            defer allocator.free(bridge_symbol);
            const args = try array(try field(call, "fields"));
            try self.writer.print("    const foreign_{d} = @extern(*const fn (", .{index});
            for (args) |argument| {
                const pair = try array(argument);
                if (pair.len != 2 or pair[1] != .string) return error.UnsupportedMIR;
                if (std.mem.eql(u8, pair[1].string, "shared")) {
                    try self.writer.writeAll("[*]const u8, usize, ");
                } else if (std.mem.eql(u8, pair[1].string, "exclusive")) {
                    try self.writer.writeAll("[*]u8, usize, ");
                } else return error.UnsupportedMIR;
            }
            try self.writer.print(") callconv(.c) void, .{{ .name = \"{f}\" }});\n", .{std.zig.fmtString(bridge_symbol)});
            try self.writer.print("    foreign_{d}(", .{index});
            for (args) |argument| {
                const pair = try array(argument);
                const offset = try self.slot(pair[0]);
                try self.writer.print("slots[{d}..][0..1].ptr, 1, ", .{offset});
            }
            try self.writer.writeAll(");\n");
        }
    }

    fn tasks(self: Lower, value: Value, indent: usize) Error!void {
        for (try array(value)) |task| {
            for (try array(task)) |access| {
                if (access != .object) return error.UnsupportedMIR;
                if (access.object.get("read")) |read| {
                    try self.line(indent, "_ = slots[{d}];", .{try self.slot(try field(read, "place"))});
                } else {
                    const write = try field(access, "write");
                    try self.line(indent, "slots[{d}] = {d};", .{
                        try self.slot(try field(write, "place")),
                        try byte(try field(write, "value")),
                    });
                }
            }
        }
    }

    const Operation = enum {
        discard,
        assign,
        copy,
        subtractFrom,
        subtract,
        withView,
        branch,
        range,
        repeatFrom,
        countdown,
        scope,
        call,
        sequence,
        reborrow,
        fork,
    };

    fn comparison(value: Value) Error![]const u8 {
        if (value != .string) return error.UnsupportedMIR;
        const Comparison = enum { equal, unequal, less, lessEqual, greater, greaterEqual };
        return switch (std.meta.stringToEnum(Comparison, value.string) orelse return error.UnsupportedMIR) {
            .equal => "==",
            .unequal => "!=",
            .less => "<",
            .lessEqual => "<=",
            .greater => ">",
            .greaterEqual => ">=",
        };
    }

    fn returnChoice(self: Lower, choice: Value, loan: Value, indent: usize) Error!void {
        if (choice != .object or choice.object.count() != 1) return error.UnsupportedMIR;
        if (choice.object.get("field")) |leaf| return self.returnedLeaf(try field(leaf, "field"), loan, indent);
        const flat = choice.object.get("branch");
        const branch = flat orelse try field(choice, "nested");
        const value = try field(branch, "right");
        if (value != .object) return error.UnsupportedMIR;
        const right: Operand = if (value.object.get("literal")) |literal|
            .{ .literal = try byte(try field(literal, "value")) }
        else
            .{ .slot = try self.slot(try field(try field(value, "place"), "target")) };
        try self.line(indent, "if (slots[{d}] {s} {f}) {{", .{
            try self.slot(try field(branch, "guard")),
            try comparison(try field(branch, "comparison")),
            right,
        });
        if (flat != null) {
            try self.returnedLeaf(try field(branch, "yes"), loan, indent + 1);
        } else {
            try self.returnChoice(try field(branch, "yes"), loan, indent + 1);
        }
        try self.line(indent, "}} else {{", .{});
        if (flat != null) {
            try self.returnedLeaf(try field(branch, "no"), loan, indent + 1);
        } else {
            try self.returnChoice(try field(branch, "no"), loan, indent + 1);
        }
        try self.line(indent, "}}", .{});
    }

    fn returnedLeaf(self: Lower, value: Value, loan: Value, indent: usize) Error!void {
        const returned: View = .{ .slot = try self.slot(try field(value, "handle")), .parent = null };
        try self.operations(loan, &returned, 0, indent);
    }

    fn operations(self: Lower, start: Value, views: ?*const View, base: usize, indent: usize) Error!void {
        var current = start;
        while (current != .string) {
            if (current != .object or current.object.count() != 1) return error.UnsupportedMIR;
            const key = current.object.keys()[0];
            const op = std.meta.stringToEnum(Operation, key) orelse return error.UnsupportedMIR;
            const data = current.object.values()[0];
            switch (op) {
                .discard => try self.line(indent, "_ = slots[{d}];", .{try self.place(
                    try field(data, if (self.format == .single) "place" else "target"),
                    views,
                    base,
                )}),
                .assign => try self.line(indent, "slots[{d}] = {d};", .{
                    try self.place(try field(data, "target"), views, base),
                    try byte(try field(data, "value")),
                }),
                .copy => try self.line(indent, "slots[{d}] = slots[{d}];", .{
                    try self.place(try field(data, "target"), views, base),
                    try self.place(try field(data, "source"), views, base),
                }),
                .subtractFrom, .subtract => try self.line(indent, "slots[{d}] = slots[{d}] -| {d};", .{
                    try self.place(try field(data, "target"), views, base),
                    try self.place(try field(data, "source"), views, base),
                    try byte(try field(data, "amount")),
                }),
                .withView => {
                    const view: View = .{ .slot = try self.slot(try field(data, "offset")), .parent = views };
                    try self.operations(try field(data, "body"), &view, base, indent);
                },
                .scope => {
                    const view: View = .{
                        .slot = try self.slot(try field(data, "handle")),
                        .id = try viewId(base, try field(data, "view")),
                        .parent = views,
                    };
                    try self.operations(try field(data, "body"), &view, base, indent);
                    try self.operations(try field(data, "after"), views, base, indent);
                },
                .reborrow => {
                    if (self.format == .single) {
                        _ = try viewSlot(views, try natural(try field(data, "parent")));
                    } else {
                        _ = try namedView(views, try viewId(base, try field(data, "view")));
                    }
                    try self.operations(try field(data, "body"), views, base, indent);
                },
                .call, .sequence => {
                    const call_base = if (op == .call and self.format == .returned)
                        try viewId(base, try field(data, "firstView"))
                    else
                        base;
                    try self.operations(try field(data, "body"), views, call_base, indent);
                },
                .branch => {
                    const operator = try comparison(try field(data, "comparison"));
                    const guard = try field(data, if (self.format == .single) "place" else "guard");
                    try self.line(indent, "if (slots[{d}] {s} {f}) {{", .{
                        try self.place(guard, views, base),
                        operator,
                        try self.operand(try field(data, "right"), views, base),
                    });
                    try self.operations(try field(data, "yes"), views, base, indent + 1);
                    try self.line(indent, "}} else {{", .{});
                    try self.operations(try field(data, "no"), views, base, indent + 1);
                    try self.line(indent, "}}", .{});
                },
                .range => {
                    try self.line(indent, "for (0..@as(usize, {f} -| {f})) |_| {{", .{
                        try self.operand(try field(data, "stop"), views, base),
                        try self.operand(try field(data, "first"), views, base),
                    });
                    try self.operations(try field(data, "body"), views, base, indent + 1);
                    try self.line(indent, "}}", .{});
                },
                .repeatFrom, .countdown => {
                    const countdown = if (op == .repeatFrom) try field(try field(data, "iterations"), "countdown") else data;
                    const bound = try self.place(try field(data, if (op == .repeatFrom) "bound" else "counter"), views, base);
                    const amount = try byte(try field(countdown, "amount"));
                    if (amount == 0) return error.UnsupportedMIR;
                    try self.line(indent, "for (0..((@as(usize, slots[{d}]) -| {d}) + {d}) / {d}) |_| {{", .{
                        bound,
                        try byte(try field(countdown, "threshold")),
                        amount - 1,
                        amount,
                    });
                    if (op == .countdown) try self.line(indent + 1, "slots[{d}] -|= {d};", .{ bound, amount });
                    try self.operations(try field(data, "body"), views, base, indent + 1);
                    try self.line(indent, "}}", .{});
                },
                .fork => try self.tasks(try field(data, "tasks"), indent),
            }
            current = try field(data, "next");
        }
        if (!std.mem.eql(u8, current.string, "done")) return error.UnsupportedMIR;
    }
};

/// Only closed straight-line byte records admit elimination of all private accesses.
/// Evaluate the actual record operations in Zig and independently check the final ELF.
pub fn emitExit(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer) Error!void {
    const module = std.json.parseFromSliceLeaky(Value, allocator, artifact, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedMIR,
    };
    if (try natural(try field(module, "version")) != 16) return error.UnsupportedMIR;
    var op = try field(module, "body");
    while (op != .string) {
        if (op != .object) return error.UnsupportedMIR;
        const data = op.object.get("assign") orelse op.object.get("copy") orelse return error.UnsupportedMIR;
        op = try field(data, "next");
    }
    try writer.writeAll("fn result() u8 {\n    @setEvalBranchQuota(1000000);\n");
    const slot = try emitBody(allocator, module, null, writer);
    try writer.print("    return slots[{d}];\n}}\n", .{slot});
    try writer.writeAll(
        \\pub export fn _start() callconv(.naked) noreturn {
        \\    asm volatile ("movl $60, %%eax; movl %[code], %%edi; syscall" : : [code] "i" (@as(u32, comptime result())) : .{.memory=true});
        \\}
        \\
    );
}

const std = @import("std");

const Value = std.json.Value;
const Writer = std.Io.Writer;
pub const Error = std.mem.Allocator.Error || Writer.Error || error{UnsupportedMIR};

/// Emits the straight-line byte-record subset of previously admitted source MIR.
pub fn emit(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer) Error!void {
    const parsed = std.json.parseFromSlice(Value, allocator, artifact, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedMIR,
    };
    defer parsed.deinit();

    const record = parsed.value;
    if (try natural(try field(record, "version")) != 16) return error.UnsupportedMIR;
    for ([_][]const u8{ "functions", "scopedHelpers" }) |key| {
        if ((try array(try field(record, key))).len != 0) return error.UnsupportedMIR;
    }
    const fields = try array(try field(record, "fields"));
    const result = try natural(try field(record, "result"));
    if (result >= fields.len) return error.UnsupportedMIR;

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

    var operation = try field(record, "body");
    var copy_count: usize = 0;
    while (operation != .string) {
        if (operation != .object or operation.object.count() != 1) return error.UnsupportedMIR;
        const key = operation.object.keys()[0];
        const node = operation.object.values()[0];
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
        operation = try field(node, "next");
    }
    if (!std.mem.eql(u8, operation.string, "done")) return error.UnsupportedMIR;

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

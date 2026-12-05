const std = @import("std");

const Value = std.json.Value;
const Writer = std.Io.Writer;
pub const Error = std.mem.Allocator.Error || Writer.Error || error{UnsupportedMIR};

/// Lower the admitted ownership byte programs, including their cleanup suffix.
/// Transfer metadata records source binding changes. Those commands preserve
/// the byte-machine state and have empty instruction lists.
pub fn emit(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer) Error!void {
    const parsed = std.json.parseFromSlice(Value, allocator, artifact, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedMIR,
    };
    defer parsed.deinit();
    const module = parsed.value;
    if (try natural(try field(module, "version")) != 1 or
        !std.mem.eql(u8, try string(try field(module, "fragment")), "ownership"))
        return error.UnsupportedMIR;

    try writer.writeAll(
        \\const std = @import("std");
        \\const allocator = std.heap.page_allocator;
        \\fn run() !u8 {
        \\    var observed: u8 = undefined;
        \\
    );
    for (try array(try field(module, "programs"))) |program| {
        for (try array(program)) |instruction| try emitInstruction(writer, try array(instruction));
    }
    try writer.writeAll(
        \\    return observed;
        \\}
        \\pub fn main() !void {
        \\    const status = try run();
        \\    if (status != 0) std.process.exit(status);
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

fn string(value: Value) Error![]const u8 {
    return if (value == .string) value.string else error.UnsupportedMIR;
}

fn natural(value: Value) Error!usize {
    if (value != .integer) return error.UnsupportedMIR;
    return std.math.cast(usize, value.integer) orelse error.UnsupportedMIR;
}

fn byte(value: Value) Error!u8 {
    return std.math.cast(u8, try natural(value)) orelse error.UnsupportedMIR;
}

fn pointerType(value: Value) Error![]const u8 {
    const Mode = enum { shared, exclusive };
    return switch (std.meta.stringToEnum(Mode, try string(value)) orelse return error.UnsupportedMIR) {
        .shared => "*const u8",
        .exclusive => "*u8",
    };
}

const Instruction = enum {
    alloc,
    alias,
    read,
    write,
    reserve,
    readView,
    writeView,
    release,
    forget,
    destroy,

    fn arity(self: Instruction) usize {
        return switch (self) {
            .read, .readView, .release, .forget, .destroy => 2,
            .alloc, .write, .writeView => 3,
            .reserve => 4,
            .alias => 5,
        };
    }
};

fn emitInstruction(writer: *Writer, code: []const Value) Error!void {
    if (code.len == 0) return error.UnsupportedMIR;
    const op = std.meta.stringToEnum(Instruction, try string(code[0])) orelse return error.UnsupportedMIR;
    if (code.len != op.arity()) return error.UnsupportedMIR;
    const id = try natural(code[1]);
    switch (op) {
        .alloc => {
            try writer.print("    var owner{d}: ?[]u8 = try allocator.dupe(u8, &.{{", .{id});
            for (try array(code[2])) |value| try writer.print("{d},", .{try byte(value)});
            try writer.writeAll("});\n");
        },
        .alias => try writer.print("    var handle{d}: ?{s} = &owner{d}.?[{d}];\n", .{
            id,
            try pointerType(code[4]),
            try natural(code[2]),
            try natural(code[3]),
        }),
        .reserve => try writer.print("    var view{d}: ?{s} = handle{d}.?;\n", .{
            id,
            try pointerType(code[3]),
            try natural(code[2]),
        }),
        .read, .readView => try writer.print("    observed = {s}{d}.?.*;\n", .{
            if (op == .read) "handle" else "view",
            id,
        }),
        .write, .writeView => try writer.print("    {s}{d}.?.* = {d};\n", .{
            if (op == .write) "handle" else "view",
            id,
            try byte(code[2]),
        }),
        .release => try writer.print("    view{d} = null;\n", .{id}),
        .forget => try writer.print("    handle{d} = null;\n", .{id}),
        .destroy => try writer.print("    allocator.free(owner{d}.?);\n    owner{d} = null;\n", .{ id, id }),
    }
}

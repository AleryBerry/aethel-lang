const std = @import("std");
const llvm = @import("codegen/validated_llvm.zig");

pub fn main(init: std.process.Init) void {
    run(init) catch |err| {
        std.debug.print("strict float LLVM emitter failed: {s}\n", .{@errorName(err)});
        std.process.exit(1);
    };
}

fn run(init: std.process.Init) !void {
    const allocator = init.arena.allocator();
    const args = try init.minimal.args.toSlice(allocator);
    if (args.len != 3) return error.Usage;
    const mir = try std.Io.Dir.cwd().readFileAllocOptions(
        init.io,
        args[1],
        allocator,
        .limited(16 * 1024 * 1024),
        .of(u8),
        0,
    );
    var ir: std.Io.Writer.Allocating = .init(allocator);
    try llvm.emitPointScalar(allocator, mir, &ir.writer);
    try std.Io.Dir.cwd().writeFile(init.io, .{ .sub_path = args[2], .data = ir.written() });
}

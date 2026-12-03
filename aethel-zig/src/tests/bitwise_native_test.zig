const std = @import("std");
const build_options = @import("build_options");
const parser = @import("../frontend/parser.zig");
const sema = @import("../sema/sema.zig");
const codegen_zig = @import("../codegen/codegen_zig.zig");

const Io = std.Io;

fn compileFixture(
    arena: std.mem.Allocator,
    io: Io,
    comptime name: []const u8,
) !std.process.RunResult {
    const src_path = "../tests/bitwise-inference/" ++ name ++ ".aethel";
    const source = try Io.Dir.cwd().readFileAllocOptions(io, src_path, arena, .limited(1 << 20), .of(u8), 0);
    const source_z: [:0]const u8 = source;

    var tree = try parser.parse(arena, source_z);
    defer tree.deinit();
    try std.testing.expect(!tree.hasErrors());

    var checked = try sema.analyze(arena, &tree);
    defer checked.deinit();
    try std.testing.expect(!checked.hasErrors());

    var zig_buf: Io.Writer.Allocating = .init(arena);
    try codegen_zig.emitZig(&tree, &checked, &zig_buf.writer);

    const dir_path = ".aethel-build/test_bitwise_inference";
    try Io.Dir.cwd().createDirPath(io, dir_path);
    const zig_path = try std.fmt.allocPrint(arena, "{s}/{s}.zig", .{ dir_path, name });
    const bin_path = try std.fmt.allocPrint(arena, "{s}/{s}_bin", .{ dir_path, name });
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = zig_path, .data = zig_buf.written() });

    const emit_bin = try std.fmt.allocPrint(arena, "-femit-bin={s}", .{bin_path});
    const argv = [_][]const u8{
        build_options.zig_exe,
        "build-exe",
        zig_path,
        "-fno-llvm",
        "-fno-lld",
        emit_bin,
        "--cache-dir",
        ".aethel-build/cache",
    };
    const bres = try std.process.run(arena, io, .{ .argv = &argv });
    if (!bres.term.success()) {
        std.debug.print("zig build-exe {s} stderr:\n{s}\n", .{ name, bres.stderr });
    }
    try std.testing.expect(bres.term.success());

    const run_argv = [_][]const u8{bin_path};
    return std.process.run(arena, io, .{ .argv = &run_argv });
}

fn expectExitCode(arena: std.mem.Allocator, io: Io, comptime name: []const u8, code: u8) !void {
    const run_res = try compileFixture(arena, io, name);
    const actual: u8 = switch (run_res.term) {
        .exited => |c| c,
        else => 255,
    };
    if (actual != code) {
        std.debug.print("{s}: expected exit {d}, got {d}\nstdout: {s}\nstderr: {s}\n", .{ name, code, actual, run_res.stdout, run_res.stderr });
    }
    try std.testing.expectEqual(code, actual);
}

fn expectReject(arena: std.mem.Allocator, io: Io, comptime name: []const u8) !void {
    const src_path = "../tests/bitwise-inference/" ++ name ++ ".aethel";
    const source = try Io.Dir.cwd().readFileAllocOptions(io, src_path, arena, .limited(1 << 20), .of(u8), 0);
    const source_z: [:0]const u8 = source;

    var tree = try parser.parse(arena, source_z);
    defer tree.deinit();
    try std.testing.expect(!tree.hasErrors());

    var checked = try sema.analyze(arena, &tree);
    defer checked.deinit();
    if (!checked.hasErrors()) {
        std.debug.print("{s}: expected sema rejection, but analysis passed\n", .{name});
    }
    try std.testing.expect(checked.hasErrors());
}

test "bitwise interval fixtures: native values and rejected range declarations" {
    var arena_state = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const io = std.testing.io;

    try expectExitCode(arena, io, "bitwise_unsigned_results", 7);
    try expectExitCode(arena, io, "bitwise_signed_results", 7);
    try expectExitCode(arena, io, "bitwise_narrowed_and_result", 0);

    try expectReject(arena, io, "bitwise_and_below_range");
    try expectReject(arena, io, "bitwise_or_exceeds_range");
    try expectReject(arena, io, "bitwise_xor_exceeds_range");
}

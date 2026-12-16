const std = @import("std");

pub const StdModule = struct {
    key: []const u8,
    source: [:0]const u8,
};

pub const modules = [_]StdModule{
    .{ .key = "std/cmp", .source = @embedFile("cmp.aethel") },
    .{ .key = "std/traits", .source = @embedFile("traits.aethel") },
    .{ .key = "std/option", .source = @embedFile("option.aethel") },
    .{ .key = "std/result", .source = @embedFile("result.aethel") },
    .{ .key = "std/math", .source = @embedFile("math.aethel") },
    .{ .key = "std/str", .source = @embedFile("str.aethel") },
    .{ .key = "std/io", .source = @embedFile("io.aethel") },
    .{ .key = "std/vec", .source = @embedFile("vec.aethel") },
    .{ .key = "std/pool", .source = @embedFile("pool.aethel") },
    .{ .key = "std/map", .source = @embedFile("map.aethel") },
    .{ .key = "std/set", .source = @embedFile("set.aethel") },
    .{ .key = "std/deque", .source = @embedFile("deque.aethel") },
    .{ .key = "std/complex", .source = @embedFile("complex.aethel") },
};

pub fn lookup(key: []const u8) ?[:0]const u8 {
    for (modules) |m| {
        if (std.mem.eql(u8, m.key, key)) return m.source;
    }
    return null;
}

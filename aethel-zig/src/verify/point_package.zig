const std = @import("std");
const loader = @import("../frontend/module_loader.zig");

const Source = struct {
    key: []const u8,
    source: []const u8,
};

/// Serialize the original source slices. Byte offsets in combined_source are
/// irrelevant to package identity and are deliberately excluded.
pub fn encodeSnapshot(
    allocator: std.mem.Allocator,
    slices: []const loader.SourceSlice,
    entry_id: usize,
) (std.mem.Allocator.Error || error{MissingEntryModule})![]u8 {
    const modules = try allocator.alloc(Source, slices.len);
    defer allocator.free(modules);
    var entry: ?[]const u8 = null;
    for (slices, modules) |slice, *module| {
        module.* = .{ .key = slice.module_key, .source = slice.source };
        if (slice.module_id == entry_id) entry = slice.module_key;
    }
    return std.json.Stringify.valueAlloc(allocator, .{
        .version = @as(usize, 1),
        .entry = entry orelse return error.MissingEntryModule,
        .modules = modules,
    }, .{});
}

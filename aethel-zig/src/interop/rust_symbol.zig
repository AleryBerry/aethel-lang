const std = @import("std");

/// Shared C ABI symbol used by the Rust adapter and native call lowering.
pub fn external(allocator: std.mem.Allocator, package: []const u8, symbol: []const u8) std.mem.Allocator.Error![]const u8 {
    var name: std.ArrayList(u8) = .empty;
    try name.appendSlice(allocator, "ext_");
    for (package) |c| try name.append(allocator, if (std.ascii.isAlphanumeric(c)) c else '_');
    try name.appendSlice(allocator, "__");
    for (symbol) |c| try name.append(allocator, if (std.ascii.isAlphanumeric(c)) c else '_');
    return name.toOwnedSlice(allocator);
}

pub const validated_prefix = "aethel_checked_rust_";

/// A validated import is identified by its source declaration name.
pub fn validated(allocator: std.mem.Allocator, name: []const u8) std.mem.Allocator.Error![]const u8 {
    var symbol: std.ArrayList(u8) = .empty;
    try symbol.appendSlice(allocator, validated_prefix);
    for (name) |byte| try symbol.appendSlice(allocator, &std.fmt.bytesToHex([_]u8{byte}, .lower));
    return symbol.toOwnedSlice(allocator);
}

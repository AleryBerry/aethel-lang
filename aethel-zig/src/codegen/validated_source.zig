const std = @import("std");
const record = @import("validated_record.zig");

pub const Error = record.Error;

pub const Format = enum { record, pure, collection, ownership, rust, mixed, @"packed" };

pub fn classify(allocator: std.mem.Allocator, artifact: []const u8) Error!Format {
    const module = std.json.parseFromSliceLeaky(std.json.Value, allocator, artifact, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedMIR,
    };
    if (module != .object) return error.UnsupportedMIR;
    if (module.object.contains("schema") and module.object.contains("operations")) return .@"packed";
    if (module.object.contains("packed") and module.object.contains("producer")) return .mixed;
    if (module.object.contains("imports") and module.object.contains("calls")) return .rust;
    if (module.object.get("fragment")) |fragment| {
        if (fragment == .string and std.mem.eql(u8, fragment.string, "ownership")) return .ownership;
        return error.UnsupportedMIR;
    }
    const version = module.object.get("version") orelse return error.UnsupportedMIR;
    if (version != .integer) return error.UnsupportedMIR;
    return switch (version.integer) {
        1, 16 => .record,
        2, 15 => .pure,
        18 => .collection,
        else => error.UnsupportedMIR,
    };
}

pub fn emit(format: Format, allocator: std.mem.Allocator, artifact: []const u8, writer: *std.Io.Writer) Error!void {
    return switch (format) {
        .record, .rust => record.emit(allocator, artifact, writer),
        .mixed, .@"packed" => record.emitPacked(allocator, artifact, writer),
        .pure => @import("validated_pure.zig").emit(allocator, artifact, writer),
        .collection => @import("validated_collection.zig").emit(allocator, artifact, writer),
        .ownership => @import("validated_ownership.zig").emit(allocator, artifact, writer),
    };
}

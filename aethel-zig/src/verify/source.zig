const std = @import("std");
const ast = @import("../frontend/ast.zig");
const sema = @import("../sema/sema.zig");

const Error = std.mem.Allocator.Error || error{UnsupportedRecord};

/// Emit a candidate for Lean's --source-mir validator. Each encoder derives
/// its candidate from Zig's AST. Lean independently checks source admission.
pub fn encode(allocator: std.mem.Allocator, tree: *const ast.Ast, checked: *const sema.CheckedModule) Error![]const u8 {
    if (tree.hasErrors() or tree.module.decls.len == 0) return error.UnsupportedRecord;
    const first = tree.module.decls[0];
    if (first.attrs.len != 0) {
        const name = first.attrs[0].name.slice(tree.source);
        if (std.mem.eql(u8, name, "external")) return @import("source_rust.zig").encode(allocator, tree, checked);
        if (std.mem.eql(u8, name, "layout")) return @import("source_collection.zig").encode(allocator, tree, checked);
    }
    if (first.kind == .fn_decl) return @import("source_pure.zig").encode(allocator, tree, checked);
    if (first.kind != .type_decl) return error.UnsupportedRecord;
    if (@import("source_ownership.zig").targets(tree)) return @import("source_ownership.zig").encode(allocator, tree, checked);
    if (@import("source_mixed.zig").encode(allocator, tree, checked)) |artifact| return artifact else |err| {
        if (err != error.UnsupportedRecord) return err;
    }
    return @import("source_record.zig").encodeCandidate(allocator, tree, checked) catch |err| switch (err) {
        error.UnsupportedRecord => @import("source_two_records.zig").encode(allocator, tree, checked),
        else => err,
    };
}

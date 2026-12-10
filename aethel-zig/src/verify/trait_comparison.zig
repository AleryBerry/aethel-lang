const std = @import("std");
const ast = @import("../frontend/ast.zig");

const Error = std.mem.Allocator.Error || error{UnsupportedTraitComparison};

fn parameterSlot(expr: *const ast.Expr, first: []const u8, second: []const u8, source: []const u8) Error!u8 {
    if (expr.* != .ident) return error.UnsupportedTraitComparison;
    const name = expr.ident.slice(source);
    if (std.mem.eql(u8, name, first)) return 0;
    if (std.mem.eql(u8, name, second)) return 1;
    return error.UnsupportedTraitComparison;
}

pub fn encode(allocator: std.mem.Allocator, tree: *const ast.Ast) Error![]const u8 {
    const declarations = tree.module.decls;
    if (declarations.len != 1 or declarations[0].kind != .fn_decl)
        return error.UnsupportedTraitComparison;
    const function = declarations[0].kind.fn_decl;
    if (function.params.len != 2 or function.constraints.len != 1 or function.body.stmts.len != 0)
        return error.UnsupportedTraitComparison;
    const constraint = function.constraints[0];
    if (constraint.path.len != 1) return error.UnsupportedTraitComparison;
    const trait_name = constraint.path[0].slice(tree.source);
    const has_ord = std.mem.eql(u8, trait_name, "Ord");
    if (!has_ord and !std.mem.eql(u8, trait_name, "Eq")) return error.UnsupportedTraitComparison;

    const tail = function.body.tail orelse return error.UnsupportedTraitComparison;
    if (tail.* != .binary) return error.UnsupportedTraitComparison;
    const binary = tail.binary;
    const comparison = switch (binary.op) {
        .eq => "equal",
        .ne => "unequal",
        .lt => "less",
        .le => "lessEqual",
        .gt => "greater",
        .ge => "greaterEqual",
        else => return error.UnsupportedTraitComparison,
    };
    const needs_eq = binary.op == .eq or binary.op == .ne;
    if (!needs_eq and !has_ord) return error.UnsupportedTraitComparison;

    const first = function.params[0].name.slice(tree.source);
    const second = function.params[1].name.slice(tree.source);
    const operation = try std.json.Stringify.valueAlloc(allocator, .{
        .function = function.name.slice(tree.source),
        .comparison = comparison,
        .leftSlot = try parameterSlot(binary.left, first, second, tree.source),
        .rightSlot = try parameterSlot(binary.right, first, second, tree.source),
    }, .{});
    defer allocator.free(operation);

    const evidence = if (needs_eq and has_ord)
        "{\"project\":{\"trait\":0,\"source\":{\"local\":{\"index\":0}}}}"
    else
        "{\"local\":{\"index\":0}}";
    return std.fmt.allocPrint(allocator, "{{\"operation\":{s},\"dictionaries\":{{\"version\":1,\"selections\":[{{\"site\":0,\"evidence\":{s}}}]}}}}", .{ operation, evidence });
}

const std = @import("std");
const ast = @import("../frontend/ast.zig");
const parser = @import("../frontend/parser.zig");
const sema = @import("../sema/sema.zig");

test "Rust calls use the live owner and preserve shared argument positions" {
    const source =
        \\@external(rust, "batch", "compare")
        \\pub fn compare(a: [u8], b: [u8], total: [mut u8]) -> ()
        \\type Pair { value: u8, total: u8, }
        \\fn main() -> u8 {
        \\  let mut seed = Pair { value: 52, total: 8, };
        \\  let mut row = move seed;
        \\  compare(row.value, row.value, row.total);
        \\  row.value
        \\}
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    var tree = try parser.parse(allocator, source);
    defer tree.deinit();
    var checked = try sema.analyze(allocator, &tree);
    defer checked.deinit();
    const expected =
        \\{"calls":[{"fields":[[0,"shared"],[0,"shared"],[1,"exclusive"]],"name":"compare","target":{"package":"batch","symbol":"compare"}}],"imports":[{"name":"compare","parameters":[{"mode":"shared","name":"a"},{"mode":"shared","name":"b"},{"mode":"exclusive","name":"total"}],"target":{"package":"batch","symbol":"compare"}}],"record":{"body":"done","fields":[["value",52],["total",8]],"functions":[],"moves":[{"fromName":"seed","toName":"row"}],"record":"Pair","result":0,"scopedHelpers":[],"version":16}}
    ;
    try std.testing.expectEqualStrings(expected, try encode(allocator, &tree, &checked));
}

const Error = std.mem.Allocator.Error || error{UnsupportedRecord};
const Mode = enum { shared, exclusive };
const Target = struct { package: []const u8, symbol: []const u8 };
const Parameter = struct { mode: Mode, name: []const u8 };
const Import = struct { name: []const u8, parameters: []const Parameter, target: Target };
const Argument = struct { usize, Mode };
const Call = struct { fields: []const Argument, name: []const u8, target: Target };

pub fn encode(allocator: std.mem.Allocator, tree: *const ast.Ast, checked: *const sema.CheckedModule) Error![]const u8 {
    if (tree.hasErrors() or checked.hasErrors() or checked.records.len != 1) return error.UnsupportedRecord;
    const source = tree.source;
    const decls = tree.module.decls;
    var imports: std.ArrayList(Import) = .empty;
    for (decls) |decl| {
        if (decl.attrs.len == 0 or !equal(decl.attrs[0].name.slice(source), "external")) break;
        try imports.append(allocator, try readImport(allocator, source, decl));
    }
    const start = imports.items.len;
    if (start == 0 or decls.len - start < 2) return error.UnsupportedRecord;
    const entry = decls[decls.len - 1];
    if (entry.kind != .fn_decl) return error.UnsupportedRecord;
    const body = entry.kind.fn_decl.body;
    if (body.stmts.len == 0 or body.stmts[0] != .let_stmt or body.stmts[0].let_stmt.pattern.* != .ident)
        return error.UnsupportedRecord;

    var boundary = body.stmts.len;
    while (boundary > 0) : (boundary -= 1) {
        const stmt = body.stmts[boundary - 1];
        if (stmt != .expr_stmt or stmt.expr_stmt.expr.* != .call) break;
        const callee = stmt.expr_stmt.expr.call.callee;
        if (callee.* != .ident or findImport(imports.items, callee.ident.slice(source)) == null) break;
    }
    if (boundary == body.stmts.len or boundary == 0) return error.UnsupportedRecord;

    var root = body.stmts[0].let_stmt.pattern.ident.name.slice(source);
    for (body.stmts[1..boundary]) |stmt| {
        if (stmt != .let_stmt or stmt.let_stmt.pattern.* != .ident or stmt.let_stmt.value.* != .unary or
            stmt.let_stmt.value.unary.op != .move_op) break;
        root = stmt.let_stmt.pattern.ident.name.slice(source);
    }
    const fields = checked.records[0].fields;
    var calls: std.ArrayList(Call) = .empty;
    for (body.stmts[boundary..]) |stmt| {
        const call = stmt.expr_stmt.expr.call;
        const imported = findImport(imports.items, call.callee.ident.slice(source)).?;
        if (call.args.len != imported.parameters.len) return error.UnsupportedRecord;
        const arguments = try allocator.alloc(Argument, call.args.len);
        for (call.args, imported.parameters, 0..) |argument, param, index| {
            const arg = argument.value;
            if (arg.* != .field or arg.field.target.* != .ident or
                !equal(arg.field.target.ident.slice(source), root)) return error.UnsupportedRecord;
            const name = arg.field.name.slice(source);
            for (fields, 0..) |field, offset| {
                if (!equal(field.name, name)) continue;
                for (arguments[0..index]) |previous| {
                    if (previous[0] == offset and (previous[1] == .exclusive or param.mode == .exclusive))
                        return error.UnsupportedRecord;
                }
                arguments[index] = .{ offset, param.mode };
                break;
            } else return error.UnsupportedRecord;
        }
        try calls.append(allocator, .{ .fields = arguments, .name = imported.name, .target = imported.target });
    }

    var record_tree = tree.*;
    const record_decls = try allocator.dupe(ast.Decl, decls[start..]);
    record_decls[record_decls.len - 1].kind.fn_decl.body.stmts = body.stmts[0..boundary];
    record_tree.module.decls = record_decls;
    const record_text = try @import("source_record.zig").encode(allocator, &record_tree, checked);
    const record = std.json.parseFromSliceLeaky(std.json.Value, allocator, record_text, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => unreachable,
    };

    return std.json.Stringify.valueAlloc(allocator, .{ .calls = calls.items, .imports = imports.items, .record = record }, .{});
}

fn readImport(allocator: std.mem.Allocator, source: []const u8, decl: ast.Decl) Error!Import {
    if (decl.attrs.len != 1 or !decl.is_pub or decl.kind != .fn_decl) return error.UnsupportedRecord;
    const function = decl.kind.fn_decl;
    if (function.has_body or function.params.len == 0) return error.UnsupportedRecord;
    const ret = function.ret orelse return error.UnsupportedRecord;
    if (ret.* != .tuple or ret.tuple.elems.len != 0) return error.UnsupportedRecord;
    const payload = decl.attrs[0].payload;
    if (payload != .args or payload.args.len != 3 or payload.args[0].* != .ident or
        !equal(payload.args[0].ident.slice(source), "rust")) return error.UnsupportedRecord;
    const target: Target = .{
        .package = try rustName(source, payload.args[1]),
        .symbol = try rustName(source, payload.args[2]),
    };
    const parameters = try allocator.alloc(Parameter, function.params.len);
    for (function.params, parameters) |param, *result| {
        const ty = param.ty orelse return error.UnsupportedRecord;
        if (ty.* != .slice or ty.slice.elem.* != .primitive or
            ty.slice.elem.primitive.prim != .unsigned or ty.slice.elem.primitive.prim.unsigned != 8)
            return error.UnsupportedRecord;
        result.* = .{ .mode = if (ty.slice.mutable) .exclusive else .shared, .name = param.name.slice(source) };
    }
    return .{ .name = function.name.slice(source), .parameters = parameters, .target = target };
}

fn rustName(source: []const u8, expr: *const ast.Expr) Error![]const u8 {
    if (expr.* != .string_lit) return error.UnsupportedRecord;
    const quoted = expr.string_lit.slice(source);
    if (quoted.len < 3 or quoted[0] != '"' or quoted[quoted.len - 1] != '"') return error.UnsupportedRecord;
    const name = quoted[1 .. quoted.len - 1];
    for (name) |byte| {
        if (!std.ascii.isAlphanumeric(byte) and byte != '_' and byte != '-') return error.UnsupportedRecord;
    }
    return name;
}

fn findImport(imports: []const Import, name: []const u8) ?Import {
    for (imports) |imported| {
        if (equal(imported.name, name)) return imported;
    }
    return null;
}

fn equal(a: []const u8, b: []const u8) bool {
    return std.mem.eql(u8, a, b);
}

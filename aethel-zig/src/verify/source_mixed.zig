const std = @import("std");
const ast = @import("../frontend/ast.zig");
const sema = @import("../sema/sema.zig");

const Json = std.json.Value;
const Error = std.mem.Allocator.Error || error{UnsupportedRecord};
const done: Json = .{ .string = "done" };

/// The producer uses the existing record MIR. The packed operations retain
/// logical paths and the initializer retains a hole for the producer's byte.
pub fn encode(allocator: std.mem.Allocator, tree: *const ast.Ast, checked: *const sema.CheckedModule) Error![]const u8 {
    const declarations = tree.module.decls;
    if (declarations.len < 4) return error.UnsupportedRecord;
    const entry = declarations[declarations.len - 1].kind;
    if (entry != .fn_decl or !equal(entry.fn_decl.name.slice(tree.source), "main")) return error.UnsupportedRecord;
    var start = declarations.len - 1;
    while (start > 0 and declarations[start - 1].kind == .type_decl) start -= 1;
    if (start < 2 or start + 1 == declarations.len or declarations[start - 1].kind != .fn_decl)
        return error.UnsupportedRecord;
    const producer_name = declarations[start - 1].kind.fn_decl.name.slice(tree.source);
    const stmts = entry.fn_decl.body.stmts;
    if (stmts.len == 0 or stmts[0] != .let_stmt or stmts[0].let_stmt.value.* != .record_lit)
        return error.UnsupportedRecord;
    const context: Context = .{ .allocator = allocator, .tree = tree };
    var incoming: ?ast.Span = null;
    try context.findIncoming(stmts[0].let_stmt.value, producer_name, &incoming);
    const hole = incoming orelse return error.UnsupportedRecord;

    const producer_decls = try allocator.dupe(ast.Decl, declarations[0..start]);
    producer_decls[start - 1].kind.fn_decl.name = entry.fn_decl.name;
    var producer_tree = tree.*;
    producer_tree.module.decls = producer_decls;
    const producer_text = try @import("source_two_records.zig").encode(allocator, &producer_tree, checked);
    const producer = std.json.parseFromSliceLeaky(Json, allocator, producer_text, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedRecord,
    };
    const certificate = try context.obj(.{
        .@"packed" = try context.obj(.{
            .initializerPrefix = try context.tokens(.{ .start = declarations[start].span.start, .end = hole.start }),
            .initializerSuffix = try context.tokens(.{ .start = hole.end, .end = stmts[0].let_stmt.value.getSpan().end }),
            .operations = try context.statements(stmts[1..]),
            .result = try context.result(entry.fn_decl.body.tail orelse return error.UnsupportedRecord),
        }),
        .producer = producer,
        .version = Json{ .integer = 1 },
    });
    return std.json.Stringify.valueAlloc(allocator, certificate, .{});
}

fn equal(a: []const u8, b: []const u8) bool {
    return std.mem.eql(u8, a, b);
}

fn str(value: []const u8) Json {
    return .{ .string = value };
}

const Context = struct {
    allocator: std.mem.Allocator,
    tree: *const ast.Ast,

    fn findIncoming(self: Context, expr: *const ast.Expr, producer: []const u8, found: *?ast.Span) Error!void {
        switch (expr.*) {
            .record_lit => |record| for (record.fields) |field| {
                try self.findIncoming(field.value orelse return error.UnsupportedRecord, producer, found);
            },
            .call => |call| {
                if (call.callee.* == .ident and call.args.len == 0 and
                    equal(call.callee.ident.slice(self.tree.source), producer))
                {
                    if (found.* != null) return error.UnsupportedRecord;
                    found.* = expr.getSpan();
                } else {
                    for (call.args) |arg| try self.findIncoming(arg.value, producer, found);
                }
            },
            else => {},
        }
    }

    fn obj(self: Context, fields: anytype) Error!Json {
        var map: std.json.ObjectMap = .{};
        inline for (@typeInfo(@TypeOf(fields)).@"struct".field_names) |name| {
            try map.put(self.allocator, name, @field(fields, name));
        }
        return .{ .object = map };
    }

    fn tokens(self: Context, span: ast.Span) Error!Json {
        var list: std.array_list.Managed(Json) = .init(self.allocator);
        var end: usize = 0;
        for (self.tree.tokens) |token| {
            if (token.loc.start < span.start) continue;
            if (token.loc.start >= span.end) break;
            switch (token.tag) {
                .doc_comment, .module_doc_comment => continue,
                else => {},
            }
            const word = token.loc.slice(self.tree.source);
            if (list.items.len != 0 and end == token.loc.start) {
                const previous = &list.items[list.items.len - 1];
                if (equal(previous.string, "@") or equal(previous.string, "-")) {
                    const start = end - previous.string.len;
                    previous.* = str(self.tree.source[start..token.loc.end]);
                    end = token.loc.end;
                    continue;
                }
            }
            try list.append(str(word));
            end = token.loc.end;
        }
        return .{ .array = list };
    }

    fn place(self: Context, expr: *const ast.Expr) Error!Json {
        var fields: std.array_list.Managed(Json) = .init(self.allocator);
        var root = expr;
        while (root.* == .field) : (root = root.field.target) {
            try fields.append(str(root.field.name.slice(self.tree.source)));
        }
        if (root.* != .ident) return error.UnsupportedRecord;
        std.mem.reverse(Json, fields.items);
        return self.obj(.{ .fields = Json{ .array = fields }, .root = str(root.ident.slice(self.tree.source)) });
    }

    fn result(self: Context, expr: *const ast.Expr) Error!Json {
        var fields: std.array_list.Managed(Json) = .init(self.allocator);
        var base = expr;
        while (base.* == .field) : (base = base.field.target) {
            try fields.append(str(base.field.name.slice(self.tree.source)));
        }
        if (base.* != .index or base.index.target.* != .cast)
            return self.obj(.{ .payload = Json.null, .place = try self.place(expr) });
        const cast = base.index.target.cast;
        if (cast.ty.* != .named or cast.ty.named.path.len != 1 or base.index.idx.* != .int_lit)
            return error.UnsupportedRecord;
        const index = std.fmt.parseInt(i64, base.index.idx.int_lit.slice(self.tree.source), 10) catch
            return error.UnsupportedRecord;
        std.mem.reverse(Json, fields.items);
        return self.obj(.{
            .payload = try self.obj(.{
                .constructorName = str(cast.ty.named.path[0].slice(self.tree.source)),
                .fields = Json{ .array = fields },
                .index = Json{ .integer = index },
            }),
            .place = try self.place(cast.expr),
        });
    }

    fn block(self: Context, value: ast.Block) Error!Json {
        if (value.tail != null or value.attrs.len != 0) return error.UnsupportedRecord;
        return self.statements(value.stmts);
    }

    fn statements(self: Context, stmts: []const ast.Stmt) Error!Json {
        var rest = done;
        var index = stmts.len;
        while (index != 0) {
            index -= 1;
            const stmt = stmts[index];
            rest = switch (stmt) {
                .assign_stmt => |assign| blk: {
                    if (assign.op != .assign) return error.UnsupportedRecord;
                    break :blk try self.obj(.{ .assign = try self.obj(.{
                        .literal = try self.tokens(assign.value.getSpan()),
                        .rest = rest,
                        .target = try self.place(assign.target),
                    }) });
                },
                .expr_stmt => |statement| switch (statement.expr.*) {
                    .view_expr => |view| try self.obj(.{ .borrow = try self.obj(.{
                        .inside = try self.block(view.body),
                        .mode = str(@tagName(view.mode orelse return error.UnsupportedRecord)),
                        .name = str((view.binding orelse return error.UnsupportedRecord).slice(self.tree.source)),
                        .rest = rest,
                        .target = try self.place(view.target),
                    }) }),
                    .fork_expr => |group| try self.fork(group, rest),
                    else => return error.UnsupportedRecord,
                },
                else => return error.UnsupportedRecord,
            };
        }
        return rest;
    }

    fn fork(self: Context, value: anytype, rest: Json) Error!Json {
        if (!value.explicit_join or value.is_parallel) return error.UnsupportedRecord;
        var tasks: std.array_list.Managed(Json) = .init(self.allocator);
        for (value.branches) |task| {
            if (task.tail != null or task.attrs.len != 0) return error.UnsupportedRecord;
            if (task.stmts.len == 0 and task.span.start == value.span.start) continue;
            if (task.stmts.len != 1) return error.UnsupportedRecord;
            const stmt = task.stmts[0];
            var pair: std.array_list.Managed(Json) = .init(self.allocator);
            switch (stmt) {
                .assign_stmt => |assign| {
                    if (assign.op != .assign) return error.UnsupportedRecord;
                    try pair.append(try self.place(assign.target));
                    try pair.append(try self.tokens(assign.value.getSpan()));
                },
                .let_stmt => |binding| {
                    if (binding.pattern.* != .wildcard) return error.UnsupportedRecord;
                    try pair.append(try self.place(binding.value));
                    try pair.append(.null);
                },
                else => return error.UnsupportedRecord,
            }
            try tasks.append(.{ .array = pair });
        }
        return self.obj(.{ .fork = try self.obj(.{ .rest = rest, .tasks = Json{ .array = tasks } }) });
    }
};

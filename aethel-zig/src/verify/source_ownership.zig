const std = @import("std");
const ast = @import("../frontend/ast.zig");
const sema = @import("../sema/sema.zig");

const Json = std.json.Value;
const Error = std.mem.Allocator.Error || error{UnsupportedRecord};
const Values = std.array_list.Managed(Json);

const Shape = union(enum) {
    byte: usize,
    record: []const Field,
    collection: struct { owner: usize, elements: []const Shape },
    variant: struct { name: []const u8, arguments: []const Shape },
    closure: *const Shape,
};

const Field = struct { name: []const u8, shape: Shape };
const View = struct { name: []const u8, id: usize };
const Location = union(enum) { owner: usize, view: usize };

pub fn targets(tree: *const ast.Ast) bool {
    for (tree.tokens) |token| {
        const word = token.loc.slice(tree.source);
        if (equal(word, "fn")) break;
        if (equal(word, "Collection")) return true;
    }
    return false;
}

pub fn encode(allocator: std.mem.Allocator, tree: *const ast.Ast, _: *const sema.CheckedModule) Error![]const u8 {
    var context = Context{
        .allocator = allocator,
        .tree = tree,
        .programs = .init(allocator),
        .transfers = .init(allocator),
    };
    const entry = tree.module.decls[tree.module.decls.len - 1].kind;
    if (entry != .fn_decl or !equal(context.text(entry.fn_decl.name), "main")) return error.UnsupportedRecord;
    try context.statements(entry.fn_decl.body.stmts);
    const result = entry.fn_decl.body.tail orelse return error.UnsupportedRecord;
    if (result.* == .int_lit) {
        const value = try context.byte(result);
        try context.emit(&.{try context.allocByte(0, value)}, .null);
        try context.bind("$result", .{ .byte = 0 });
        try context.access(.{ .owner = 0 }, null);
    } else {
        try context.access(try context.location(result), null);
    }
    const cleanup = context.bindings.items.len;
    while (context.bindings.items.len != 0) {
        try context.drop(context.bindings.items[context.bindings.items.len - 1].name, false);
    }
    var tokens: Values = .init(allocator);
    for (tree.tokens) |token| {
        if (token.loc.start == token.loc.end) continue;
        switch (token.tag) {
            .doc_comment, .module_doc_comment => continue,
            else => {},
        }
        try tokens.append(str(token.loc.slice(tree.source)));
    }
    var module: std.json.ObjectMap = .{};
    try module.put(allocator, "cleanup", num(cleanup));
    try module.put(allocator, "fragment", str("ownership"));
    try module.put(allocator, "programs", .{ .array = context.programs });
    try module.put(allocator, "source", .{ .array = tokens });
    try module.put(allocator, "transfers", .{ .array = context.transfers });
    try module.put(allocator, "version", num(1));
    return std.json.Stringify.valueAlloc(allocator, Json{ .object = module }, .{});
}

fn str(value: []const u8) Json {
    return .{ .string = value };
}

fn num(value: usize) Json {
    return .{ .integer = @intCast(value) };
}

fn equal(a: []const u8, b: []const u8) bool {
    return std.mem.eql(u8, a, b);
}

const Context = struct {
    allocator: std.mem.Allocator,
    tree: *const ast.Ast,
    programs: Values,
    transfers: Values,
    bindings: std.ArrayList(Field) = .empty,
    views: std.ArrayList(View) = .empty,

    fn text(self: *const Context, span: ast.Span) []const u8 {
        return span.slice(self.tree.source);
    }

    fn array(self: *const Context, values: []const Json) Error!Json {
        var list: Values = .init(self.allocator);
        try list.appendSlice(values);
        return .{ .array = list };
    }

    fn emit(self: *Context, code: []const Json, transfer: Json) Error!void {
        try self.programs.append(try self.array(code));
        try self.transfers.append(transfer);
    }

    fn byte(self: *const Context, expr: *const ast.Expr) Error!u8 {
        if (expr.* != .int_lit) return error.UnsupportedRecord;
        return std.fmt.parseInt(u8, self.text(expr.int_lit), 10) catch error.UnsupportedRecord;
    }

    fn allocationKey(self: *const Context, start: usize) Error!usize {
        var count: usize = 0;
        for (self.tree.tokens) |token| {
            if (token.loc.start < start or token.loc.start == token.loc.end) continue;
            switch (token.tag) {
                .doc_comment, .module_doc_comment => continue,
                else => count += 1,
            }
        }
        if (count == 0) return error.UnsupportedRecord;
        return count;
    }

    fn allocByte(self: *const Context, owner: usize, value: u8) Error!Json {
        return self.array(&.{ str("alloc"), num(owner), try self.array(&.{num(value)}) });
    }

    fn initialize(self: *const Context, expr: *const ast.Expr, code: *Values) Error!Shape {
        switch (expr.*) {
            .int_lit => {
                const owner = try self.allocationKey(expr.int_lit.start);
                try code.append(try self.allocByte(owner, try self.byte(expr)));
                return .{ .byte = owner };
            },
            .record_lit => |record| {
                const fields = try self.allocator.alloc(Field, record.fields.len);
                for (record.fields, fields) |field, *out| {
                    out.* = .{
                        .name = self.text(field.name),
                        .shape = try self.initialize(field.value orelse return error.UnsupportedRecord, code),
                    };
                }
                return .{ .record = fields };
            },
            .list => |list| {
                const owner = try self.allocationKey(list.span.start);
                try code.append(try self.array(&.{ str("alloc"), num(owner), try self.array(&.{}) }));
                const elements = try self.allocator.alloc(Shape, list.elems.len);
                for (list.elems, elements) |value, *out| out.* = try self.initialize(value, code);
                return .{ .collection = .{ .owner = owner, .elements = elements } };
            },
            .call => |call| {
                if (call.callee.* != .upper_ident) return error.UnsupportedRecord;
                const arguments = try self.allocator.alloc(Shape, call.args.len);
                for (call.args, arguments) |arg, *out| out.* = try self.initialize(arg.value, code);
                return .{ .variant = .{ .name = self.text(call.callee.upper_ident), .arguments = arguments } };
            },
            .upper_ident => |name| return .{ .variant = .{ .name = self.text(name), .arguments = &.{} } },
            else => return error.UnsupportedRecord,
        }
    }

    fn destroy(self: *const Context, shape: Shape, code: *Values) Error!void {
        switch (shape) {
            .byte => |key| try code.append(try self.array(&.{ str("destroy"), num(key) })),
            .record => |fields| for (fields) |field| try self.destroy(field.shape, code),
            .collection => |collection| {
                try code.append(try self.array(&.{ str("destroy"), num(collection.owner) }));
                for (collection.elements) |item| try self.destroy(item, code);
            },
            .variant => |variant| for (variant.arguments) |item| try self.destroy(item, code),
            .closure => |shape_ptr| try self.destroy(shape_ptr.*, code),
        }
    }

    fn bindingIndex(self: *const Context, name: []const u8) ?usize {
        for (self.bindings.items, 0..) |binding, index| {
            if (equal(name, binding.name)) return index;
        }
        return null;
    }

    fn bind(self: *Context, name: []const u8, shape: Shape) Error!void {
        if (self.bindingIndex(name) != null) return error.UnsupportedRecord;
        try self.bindings.append(self.allocator, .{ .name = name, .shape = shape });
    }

    fn take(self: *Context, name: []const u8) Error!Shape {
        return self.bindings.orderedRemove(self.bindingIndex(name) orelse return error.UnsupportedRecord).shape;
    }

    fn drop(self: *Context, name: []const u8, explicit: bool) Error!void {
        var code: Values = .init(self.allocator);
        try self.destroy(try self.take(name), &code);
        if (explicit) {
            try self.emit(code.items, .null);
        } else {
            try self.programs.append(.{ .array = code });
        }
    }

    fn shapeAt(self: *const Context, expr: *const ast.Expr) Error!Shape {
        switch (expr.*) {
            .ident => |name| return self.bindings.items[self.bindingIndex(self.text(name)) orelse return error.UnsupportedRecord].shape,
            .field => |field| {
                const shape = try self.shapeAt(field.target);
                if (shape != .record) return error.UnsupportedRecord;
                for (shape.record) |member| {
                    if (equal(member.name, self.text(field.name))) return member.shape;
                }
                return error.UnsupportedRecord;
            },
            .index => |index| {
                if (index.idx.* != .int_lit) return error.UnsupportedRecord;
                const at = std.fmt.parseInt(usize, self.text(index.idx.int_lit), 10) catch return error.UnsupportedRecord;
                if (index.target.* == .cast) {
                    const cast = index.target.cast;
                    const shape = try self.shapeAt(cast.expr);
                    if (shape != .variant or cast.ty.* != .named or cast.ty.named.path.len != 1 or
                        !equal(shape.variant.name, self.text(cast.ty.named.path[0])) or at >= shape.variant.arguments.len)
                        return error.UnsupportedRecord;
                    return shape.variant.arguments[at];
                }
                const shape = try self.shapeAt(index.target);
                if (shape != .collection or at >= shape.collection.elements.len) return error.UnsupportedRecord;
                return shape.collection.elements[at];
            },
            else => return error.UnsupportedRecord,
        }
    }

    fn location(self: *const Context, expr: *const ast.Expr) Error!Location {
        if (expr.* == .ident) {
            for (self.views.items) |view| {
                if (equal(view.name, self.text(expr.ident))) return .{ .view = view.id };
            }
        }
        const shape = try self.shapeAt(expr);
        if (shape != .byte) return error.UnsupportedRecord;
        return .{ .owner = shape.byte };
    }

    fn alias(self: *const Context, id: Json, owner: usize) Error!Json {
        return self.array(&.{ str("alias"), id, num(owner), num(0), str("exclusive") });
    }

    fn access(self: *Context, target: Location, value: ?u8) Error!void {
        switch (target) {
            .view => |view| {
                const step = if (value) |v| try self.array(&.{ str("writeView"), num(view), num(v) }) else try self.array(&.{ str("readView"), num(view) });
                try self.emit(&.{step}, .null);
            },
            .owner => |owner| {
                const id = num(self.transfers.items.len);
                const step = if (value) |v| try self.array(&.{ str("write"), id, num(v) }) else try self.array(&.{ str("read"), id });
                try self.emit(&.{ try self.alias(id, owner), step, try self.array(&.{ str("forget"), id }) }, .null);
            },
        }
    }

    fn movedName(self: *const Context, value: *const ast.Expr) Error![]const u8 {
        if (value.* != .unary or value.unary.op != .move_op or value.unary.operand.* != .ident)
            return error.UnsupportedRecord;
        return self.text(value.unary.operand.ident);
    }

    fn bindExpression(self: *Context, name: []const u8, value: *const ast.Expr) Error!void {
        if (value.* == .unary) {
            const from = try self.movedName(value);
            try self.bind(name, try self.take(from));
            return self.emit(&.{}, try self.array(&.{ str("move"), str(from), str(name) }));
        }
        if (value.* == .lambda) {
            const lambda = value.lambda;
            if (lambda.params.len != 0 or lambda.body.stmts.len != 0) return error.UnsupportedRecord;
            const from = try self.movedName(lambda.body.tail orelse return error.UnsupportedRecord);
            const shape = try self.allocator.create(Shape);
            shape.* = try self.take(from);
            try self.bind(name, .{ .closure = shape });
            return self.emit(&.{}, try self.array(&.{ str("capture"), str(from), str(name) }));
        }
        if (value.* == .call and value.call.callee.* == .ident) {
            const call = value.call;
            const callee = self.text(call.callee.ident);
            if (call.args.len == 0) {
                const shape = try self.take(callee);
                if (shape != .closure) return error.UnsupportedRecord;
                try self.bind(name, shape.closure.*);
                return self.emit(&.{}, try self.array(&.{ str("invoke"), str(callee), str(name) }));
            }
            if (call.args.len != 1) return error.UnsupportedRecord;
            const from = try self.movedName(call.args[0].value);
            try self.bind(name, try self.take(from));
            return self.emit(&.{}, try self.array(&.{ str("call"), str(callee), str(from), str(name) }));
        }
        var code: Values = .init(self.allocator);
        try self.bind(name, try self.initialize(value, &code));
        return self.emit(code.items, .null);
    }

    fn mentions(self: *const Context, span: ast.Span, name: []const u8) bool {
        for (self.tree.tokens) |token| {
            if (token.loc.start < span.start) continue;
            if (token.loc.start >= span.end) break;
            if (token.tag == .ident and equal(token.loc.slice(self.tree.source), name)) return true;
        }
        return false;
    }

    fn scoped(self: *Context, expr: *const ast.Expr) Error!void {
        const scope = expr.view_expr;
        const name = self.text(scope.binding orelse return error.UnsupportedRecord);
        const mode = scope.mode orelse return error.UnsupportedRecord;
        const target = try self.location(scope.target);
        if (target != .owner or scope.body.tail != null) return error.UnsupportedRecord;
        const id = self.transfers.items.len;
        try self.emit(&.{
            try self.alias(num(id), target.owner),
            try self.array(&.{ str("reserve"), num(id), num(id), str(@tagName(mode)) }),
            try self.array(&.{ str("forget"), num(id) }),
        }, .null);
        try self.views.append(self.allocator, .{ .name = name, .id = id });
        var split: usize = 0;
        for (scope.body.stmts, 0..) |stmt, at| {
            if (self.mentions(stmt.getSpan(), name)) split = at + 1;
        }
        try self.statements(scope.body.stmts[0..split]);
        _ = self.views.pop();
        try self.emit(&.{try self.array(&.{ str("release"), num(id) })}, .null);
        try self.statements(scope.body.stmts[split..]);
    }

    fn statements(self: *Context, stmts: []const ast.Stmt) Error!void {
        for (stmts) |stmt| switch (stmt) {
            .let_stmt => |binding| switch (binding.pattern.*) {
                .ident => |name| try self.bindExpression(self.text(name.name), binding.value),
                .wildcard => try self.access(try self.location(binding.value), null),
                else => return error.UnsupportedRecord,
            },
            .assign_stmt => |assign| {
                if (assign.op != .assign) return error.UnsupportedRecord;
                if (assign.value.* == .int_lit) {
                    try self.access(try self.location(assign.target), try self.byte(assign.value));
                } else {
                    if (assign.target.* != .ident) return error.UnsupportedRecord;
                    const name = self.text(assign.target.ident);
                    var code: Values = .init(self.allocator);
                    const new = try self.initialize(assign.value, &code);
                    try self.destroy(try self.take(name), &code);
                    try self.bind(name, new);
                    try self.emit(code.items, .null);
                }
            },
            .expr_stmt => |statement| {
                const expr = statement.expr;
                if (expr.* == .view_expr) {
                    try self.scoped(expr);
                } else if (expr.* == .call and expr.call.callee.* == .ident and
                    equal(self.text(expr.call.callee.ident), "drop") and expr.call.args.len == 1 and
                    expr.call.args[0].value.* == .ident)
                {
                    try self.drop(self.text(expr.call.args[0].value.ident), true);
                } else return error.UnsupportedRecord;
            },
            else => return error.UnsupportedRecord,
        };
    }
};

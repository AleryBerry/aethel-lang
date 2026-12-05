const std = @import("std");
const ast = @import("../frontend/ast.zig");
const sema = @import("../sema/sema.zig");

const Json = std.json.Value;
const Error = std.mem.Allocator.Error || error{UnsupportedRecord};
const done: Json = .{ .string = "done" };

pub fn encode(allocator: std.mem.Allocator, tree: *const ast.Ast, checked: *const sema.CheckedModule) Error![]const u8 {
    if (tree.hasErrors() or checked.hasErrors()) return error.UnsupportedRecord;
    const decls = tree.module.decls;
    if (decls.len != 2 and decls.len != 3) return error.UnsupportedRecord;
    const vector = decls.len == 3;
    const record = decls[decls.len - 2];
    const entry = decls[decls.len - 1];
    if (record.kind != .type_decl or entry.kind != .fn_decl or record.is_pub or entry.is_pub or entry.attrs.len != 0)
        return error.UnsupportedRecord;
    const declaration = record.kind.type_decl;
    const function = entry.kind.fn_decl;
    if (declaration.body != .record or declaration.is_opaque or declaration.type_params.len != 0 or
        declaration.constraints.len != 0 or declaration.laws.len != 0 or
        function.params.len != 0 or function.decreases != null or function.constraints.len != 0 or
        !function.has_body or function.body.attrs.len != 0 or function.body.stmts.len == 0 or
        !eql(function.name.slice(tree.source), "main") or !isByte(function.ret orelse return error.UnsupportedRecord))
        return error.UnsupportedRecord;
    const first = function.body.stmts[0];
    if (first != .let_stmt or !first.let_stmt.mutable or first.let_stmt.attrs.len != 0 or first.let_stmt.pattern.* != .ident)
        return error.UnsupportedRecord;
    const binding = first.let_stmt;
    const record_name = declaration.name.slice(tree.source);

    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const lower: Lower = .{
        .allocator = arena.allocator(),
        .source = tree.source,
        .record = record_name,
        .fields = declaration.body.record,
    };
    if (vector) {
        const import = decls[0];
        if (record.attrs.len != 0 or import.kind != .import_decl or import.is_pub) return error.UnsupportedRecord;
        const path = import.kind.import_decl;
        if (path.path.len != 2 or !lower.matches(path.path[0], "std") or !lower.matches(path.path[1], "vec") or
            path.alias != null or path.members.len != 0) return error.UnsupportedRecord;
    }
    const attrs = decls[0].attrs;
    if (attrs.len != 1 or attrs[0].payload != .layout or !lower.matches(attrs[0].name, "layout"))
        return error.UnsupportedRecord;

    const binding_ty = binding.ty orelse return error.UnsupportedRecord;
    if (binding_ty.* != .named or binding_ty.named.path.len != 1 or binding_ty.named.args.len != 1 or
        !lower.matches(binding_ty.named.path[0], if (vector) "Vec" else "Collection")) return error.UnsupportedRecord;
    const element = binding_ty.named.args[0];
    if (element.* != .named or element.named.path.len != 1 or element.named.args.len != 0 or
        !lower.matches(element.named.path[0], record_name)) return error.UnsupportedRecord;

    var fields: std.array_list.Managed(Json) = .init(lower.allocator);
    for (lower.fields) |field| {
        if (field.mutable or field.is_pub or field.attrs.len != 0 or !isByte(field.ty)) return error.UnsupportedRecord;
        try fields.append(lower.name(field.name));
    }

    const module = try lower.object(.{
        .body = try lower.statements(function.body.stmts[1..]),
        .fields = Json{ .array = fields },
        .initial = try lower.initial(binding.value, vector),
        .layout = try lower.layout(attrs[0].payload.layout),
        .record = Json{ .string = record_name },
        .result = try lower.place(function.body.tail orelse return error.UnsupportedRecord),
        .root = lower.name(binding.pattern.ident.name),
        .version = number(18),
    });
    return std.json.Stringify.valueAlloc(allocator, module, .{});
}

fn eql(left: []const u8, right: []const u8) bool {
    return std.mem.eql(u8, left, right);
}

fn isByte(ty: *const ast.TypeExpr) bool {
    return ty.* == .primitive and ty.primitive.prim == .unsigned and ty.primitive.prim.unsigned == 8;
}

fn number(value: u8) Json {
    return .{ .integer = value };
}

const Summand = struct {
    operand: *const ast.Expr,
    scale: ?u8 = null,
};

const Lower = struct {
    allocator: std.mem.Allocator,
    source: []const u8,
    record: []const u8,
    fields: []const ast.RecordField,

    fn object(self: Lower, values: anytype) Error!Json {
        var map: std.json.ObjectMap = .{};
        inline for (@typeInfo(@TypeOf(values)).@"struct".field_names) |key| {
            try map.put(self.allocator, key, @field(values, key));
        }
        return .{ .object = map };
    }

    fn name(self: Lower, span: ast.Span) Json {
        return .{ .string = span.slice(self.source) };
    }

    fn matches(self: Lower, span: ast.Span, spelling: []const u8) bool {
        return eql(span.slice(self.source), spelling);
    }

    fn decimal(self: Lower, expr: *const ast.Expr) Error![]const u8 {
        if (expr.* != .int_lit) return error.UnsupportedRecord;
        const digits = expr.int_lit.slice(self.source);
        if (digits.len == 0 or (digits.len > 1 and digits[0] == '0')) return error.UnsupportedRecord;
        for (digits) |digit| {
            if (!std.ascii.isDigit(digit)) return error.UnsupportedRecord;
        }
        return digits;
    }

    fn byte(self: Lower, expr: *const ast.Expr) Error!u8 {
        return std.fmt.parseInt(u8, try self.decimal(expr), 10) catch error.UnsupportedRecord;
    }

    fn layout(self: Lower, spec: ast.LayoutSpec) Error!Json {
        return switch (spec) {
            .aos => .{ .string = "aos" },
            .soa => .{ .string = "soa" },
            .aosoa => |width| blk: {
                const digits = try self.decimal(width orelse return error.UnsupportedRecord);
                if (eql(digits, "0")) return error.UnsupportedRecord;
                break :blk self.object(.{ .aosoa = try self.object(.{ .tileWidth = Json{ .number_string = digits } }) });
            },
            else => error.UnsupportedRecord,
        };
    }

    fn row(self: Lower, expr: *const ast.Expr) Error!Json {
        if (expr.* != .record_lit or expr.record_lit.path.len != 1 or
            !self.matches(expr.record_lit.path[0], self.record) or expr.record_lit.fields.len != self.fields.len)
            return error.UnsupportedRecord;
        var values: std.array_list.Managed(Json) = .init(self.allocator);
        for (expr.record_lit.fields, self.fields) |value, field| {
            if (!self.matches(value.name, field.name.slice(self.source))) return error.UnsupportedRecord;
            try values.append(number(try self.byte(value.value orelse return error.UnsupportedRecord)));
        }
        return .{ .array = values };
    }

    fn vecCall(self: Lower, expr: *const ast.Expr, method: []const u8, count: usize) Error![]const ast.CallArg {
        if (expr.* != .call or expr.call.args.len != count or expr.call.callee.* != .field)
            return error.UnsupportedRecord;
        const callee = expr.call.callee.field;
        if (callee.target.* != .ident or !self.matches(callee.target.ident, "vec") or !self.matches(callee.name, method))
            return error.UnsupportedRecord;
        for (expr.call.args) |arg| {
            if (arg.label != null) return error.UnsupportedRecord;
        }
        return expr.call.args;
    }

    fn initial(self: Lower, expr: *const ast.Expr, vector: bool) Error!Json {
        if (vector) {
            const args = try self.vecCall(expr, "with_capacity", 1);
            return self.object(.{ .vector = try self.object(.{ .capacity = number(try self.byte(args[0].value)) }) });
        }
        if (expr.* != .list) return error.UnsupportedRecord;
        var rows: std.array_list.Managed(Json) = .init(self.allocator);
        for (expr.list.elems) |element| try rows.append(try self.row(element));
        return self.object(.{ .fixed = try self.object(.{ .rows = Json{ .array = rows } }) });
    }

    fn operand(self: Lower, expr: *const ast.Expr, index: bool) Error!Json {
        if (expr.* == .int_lit)
            return self.object(.{ .literal = try self.object(.{ .value = number(try self.byte(expr)) }) });
        if (index and expr.* != .ident) return error.UnsupportedRecord;
        const target = if (index) self.name(expr.ident) else try self.place(expr);
        return self.object(.{ .place = try self.object(.{ .target = target }) });
    }

    fn place(self: Lower, expr: *const ast.Expr) Error!Json {
        switch (expr.*) {
            .ident => |ident| return self.object(.{ .binding = try self.object(.{ .name = self.name(ident) }) }),
            .field => |field| {
                if (field.target.* != .index or field.target.index.target.* != .ident) return error.UnsupportedRecord;
                const cell = field.target.index;
                return self.object(.{ .cell = try self.object(.{
                    .field = self.name(field.name),
                    .index = try self.operand(cell.idx, true),
                    .root = self.name(cell.target.ident),
                }) });
            },
            .index => |slice| {
                if (slice.target.* != .ident or slice.idx.* != .binary or slice.idx.binary.op != .range)
                    return error.UnsupportedRecord;
                return self.object(.{ .slice = try self.object(.{
                    .first = try self.endpoint(slice.idx.binary.left),
                    .root = self.name(slice.target.ident),
                    .stop = try self.endpoint(slice.idx.binary.right),
                }) });
            },
            else => return error.UnsupportedRecord,
        }
    }

    fn collectSummands(self: Lower, expr: *const ast.Expr, terms: *std.ArrayList(Summand)) Error!void {
        if (expr.* == .binary and expr.binary.op == .add) {
            try self.collectSummands(expr.binary.left, terms);
            try self.collectSummands(expr.binary.right, terms);
            return;
        }
        if (expr.* == .binary and expr.binary.op == .mul) {
            return terms.append(self.allocator, .{
                .operand = expr.binary.left,
                .scale = try self.byte(expr.binary.right),
            });
        }
        return terms.append(self.allocator, .{ .operand = expr });
    }

    fn summand(self: Lower, term: Summand) Error!Json {
        return self.object(.{
            .operand = try self.operand(term.operand, true),
            .scale = if (term.scale) |scale| number(scale) else Json.null,
        });
    }

    fn endpoint(self: Lower, expr: *const ast.Expr) Error!Json {
        var terms: std.ArrayList(Summand) = .empty;
        try self.collectSummands(expr, &terms);
        const first = terms.items[0];
        const rest = terms.items[1..];
        if (first.scale == null and (rest.len == 0 or
            (rest.len == 1 and rest[0].scale == null and rest[0].operand.* == .int_lit)))
        {
            return self.object(.{
                .base = try self.operand(first.operand, true),
                .offset = if (rest.len == 0) Json.null else number(try self.byte(rest[0].operand)),
            });
        }
        var tail: std.array_list.Managed(Json) = .init(self.allocator);
        for (rest) |term| try tail.append(try self.summand(term));
        return self.object(.{ .first = try self.summand(first), .rest = Json{ .array = tail } });
    }

    fn block(self: Lower, body: ast.Block) Error!Json {
        if (body.attrs.len != 0 or body.tail != null) return error.UnsupportedRecord;
        return self.statements(body.stmts);
    }

    fn statements(self: Lower, stmts: []const ast.Stmt) Error!Json {
        var next = done;
        var it = std.mem.reverseIterator(stmts);
        while (it.next()) |stmt| {
            next = switch (stmt) {
                .let_stmt => |binding| blk: {
                    if (binding.mutable or binding.attrs.len != 0 or binding.pattern.* != .ident or binding.ty != null)
                        return error.UnsupportedRecord;
                    break :blk try self.object(.{ .letByte = try self.object(.{
                        .name = self.name(binding.pattern.ident.name),
                        .next = next,
                        .value = try self.operand(binding.value, false),
                    }) });
                },
                .assign_stmt => |assign| blk: {
                    if (assign.op != .assign) return error.UnsupportedRecord;
                    break :blk try self.object(.{ .assign = try self.object(.{
                        .next = next,
                        .place = try self.place(assign.target),
                        .value = try self.operand(assign.value, false),
                    }) });
                },
                .expr_stmt => |stmt_expr| blk: {
                    if (stmt_expr.attrs.len != 0 or !stmt_expr.has_semi) return error.UnsupportedRecord;
                    break :blk try self.expressionStatement(stmt_expr.expr, next);
                },
                else => return error.UnsupportedRecord,
            };
        }
        return next;
    }

    fn expressionStatement(self: Lower, expr: *const ast.Expr, next: Json) Error!Json {
        switch (expr.*) {
            .if_expr => |branch| {
                if (branch.cond.* != .binary) return error.UnsupportedRecord;
                const condition = branch.cond.binary;
                const other = branch.else_branch orelse return error.UnsupportedRecord;
                if (other.* != .block) return error.UnsupportedRecord;
                const comparison = switch (condition.op) {
                    .eq => "equal",
                    .ne => "unequal",
                    .lt => "less",
                    .le => "lessEqual",
                    .gt => "greater",
                    .ge => "greaterEqual",
                    else => return error.UnsupportedRecord,
                };
                return self.object(.{ .branch = try self.object(.{
                    .comparison = Json{ .string = comparison },
                    .left = try self.operand(condition.left, true),
                    .next = next,
                    .no = try self.block(other.block),
                    .right = try self.operand(condition.right, true),
                    .yes = try self.block(branch.then_block),
                }) });
            },
            .view_expr => |view| return self.object(.{ .view = try self.object(.{
                .body = try self.block(view.body),
                .mode = Json{ .string = @tagName(view.mode orelse return error.UnsupportedRecord) },
                .name = self.name(view.binding orelse return error.UnsupportedRecord),
                .next = next,
                .place = try self.place(view.target),
            }) }),
            .call => |call| {
                if (call.callee.* == .lambda) {
                    const lambda = call.callee.lambda;
                    if (call.args.len != 0 or lambda.params.len != 0 or lambda.ret != null or lambda.is_once)
                        return error.UnsupportedRecord;
                    return self.object(.{ .callback = try self.object(.{ .body = try self.block(lambda.body), .next = next }) });
                }
                const args = try self.vecCall(expr, "push", 2);
                if (args[0].value.* != .ident) return error.UnsupportedRecord;
                return self.object(.{ .push = try self.object(.{
                    .next = next,
                    .root = self.name(args[0].value.ident),
                    .row = try self.row(args[1].value),
                }) });
            },
            else => return error.UnsupportedRecord,
        }
    }
};

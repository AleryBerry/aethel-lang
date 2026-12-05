const std = @import("std");
const ast = @import("../frontend/ast.zig");
const sema = @import("../sema/sema.zig");

const Json = std.json.Value;
const Error = std.mem.Allocator.Error || error{UnsupportedRecord};
const done: Json = .{ .string = "done" };

const Slot = struct {
    name: []const u8,
    owner: usize,
    first: usize,
};

const Binding = struct {
    name: []const u8,
    slot: Slot,
    paths: ?[]const ast.FieldPath = null,
};

const Returned = struct {
    owner: usize,
    offset: usize,
    handle: usize,
};

const Choice = union(enum) {
    field: Returned,
    branch: struct {
        comparison: []const u8,
        guard: usize,
        right: Json,
        yes: *const Choice,
        no: *const Choice,
    },
};

const Call = struct {
    name: []const u8,
    formals: Json,
    actuals: Json,
    body: Json,
    mode: ?[]const u8,
    choice: ?Choice,
    nested: bool,
};

pub fn encode(allocator: std.mem.Allocator, tree: *const ast.Ast, _: *const sema.CheckedModule) Error![]const u8 {
    if (tree.hasErrors() or tree.module.decls.len < 3) return error.UnsupportedRecord;
    const decls = tree.module.decls;
    const declaration = decls[0];
    const entry = decls[decls.len - 1];
    if (declaration.attrs.len != 0 or declaration.kind != .type_decl or
        entry.attrs.len != 0 or entry.kind != .fn_decl) return error.UnsupportedRecord;
    const record = declaration.kind.type_decl;
    const main = entry.kind.fn_decl;
    if (record.body != .record or main.params.len != 0 or main.body.attrs.len != 0 or
        !equal(main.name.slice(tree.source), "main")) return error.UnsupportedRecord;

    var scratch = std.heap.ArenaAllocator.init(allocator);
    defer scratch.deinit();
    const temporary = scratch.allocator();
    var context: Context = .{
        .allocator = temporary,
        .source = tree.source,
        .record_name = record.name.slice(tree.source),
        .fields = record.body.record,
        .helpers = decls[1 .. decls.len - 1],
    };
    for (context.fields) |field| {
        if (!isByte(field.ty) or field.attrs.len != 0) return error.UnsupportedRecord;
    }

    var records: std.array_list.Managed(Json) = .init(temporary);
    var bindings: std.ArrayList(Binding) = .empty;
    for (main.body.stmts) |statement| {
        if (statement != .let_stmt or statement.let_stmt.value.* != .record_lit) break;
        const binding = statement.let_stmt;
        const literal = binding.value.record_lit;
        if (binding.pattern.* != .ident or binding.ty != null or binding.attrs.len != 0 or
            literal.path.len != 1 or !equal(context.spelling(literal.path[0]), context.record_name) or
            literal.fields.len != context.fields.len) return error.UnsupportedRecord;
        const name = context.spelling(binding.pattern.ident.name);
        for (bindings.items) |previous| {
            if (equal(previous.name, name)) return error.UnsupportedRecord;
        }
        var values: std.array_list.Managed(Json) = .init(temporary);
        for (literal.fields, context.fields) |init, field| {
            const field_name = context.spelling(field.name);
            if (!equal(field_name, context.spelling(init.name))) return error.UnsupportedRecord;
            try values.append(try context.pair(str(field_name), num(try context.byte(init.value orelse return error.UnsupportedRecord))));
        }
        const owner = bindings.items.len;
        try bindings.append(temporary, .{
            .name = name,
            .slot = .{ .name = name, .owner = owner, .first = owner * context.fields.len },
        });
        try records.append(try context.pair(str(name), .{ .array = values }));
    }
    context.bindings = bindings.items;
    const statements = main.body.stmts[bindings.items.len..];
    if (bindings.items.len == 0 or statements.len == 0 or !viewBinding(statements[0])) return error.UnsupportedRecord;
    const binding = statements[0].let_stmt;
    const call = try context.call(binding.value);
    const choice = call.choice orelse return error.UnsupportedRecord;
    if (bindings.items.len == 1 and !call.nested) return error.UnsupportedRecord;
    const name = context.spelling(binding.pattern.ident.name);
    const tail = statements[1..];
    const split = context.loanEnd(tail, name);
    const loan_context = try context.withView(name);
    const result = try context.field(main.body.tail orelse return error.UnsupportedRecord);
    const module = try context.object(.{
        .actuals = call.actuals,
        .callerLoan = try loan_context.statements(tail[0..split]),
        .callerTail = try context.statements(tail[split..]),
        .choice = try context.choiceJson(choice, call.mode.?, call.nested),
        .formals = call.formals,
        .helper = str(call.name),
        .helperBody = call.body,
        .records = Json{ .array = records },
        .result = num(result.handle),
        .version = num(1),
    });
    return std.json.Stringify.valueAlloc(allocator, module, .{});
}

fn num(value: usize) Json {
    return .{ .integer = @intCast(value) };
}

fn str(value: []const u8) Json {
    return .{ .string = value };
}

fn equal(left: []const u8, right: []const u8) bool {
    return std.mem.eql(u8, left, right);
}

fn isByte(ty: *const ast.TypeExpr) bool {
    return ty.* == .primitive and ty.primitive.prim == .unsigned and ty.primitive.prim.unsigned == 8;
}

fn viewBinding(stmt: ast.Stmt) bool {
    return stmt == .let_stmt and stmt.let_stmt.pattern.* == .ident and stmt.let_stmt.value.* == .call;
}

const Context = struct {
    allocator: std.mem.Allocator,
    source: []const u8,
    record_name: []const u8,
    fields: []const ast.RecordField,
    helpers: []const ast.Decl,
    bindings: []const Binding = &.{},
    views: []const []const u8 = &.{},

    fn spelling(self: Context, span: ast.Span) []const u8 {
        return span.slice(self.source);
    }

    fn object(self: Context, values: anytype) Error!Json {
        var map: std.json.ObjectMap = .{};
        inline for (@typeInfo(@TypeOf(values)).@"struct".field_names) |name| {
            try map.put(self.allocator, name, @field(values, name));
        }
        return .{ .object = map };
    }

    fn pair(self: Context, left: Json, right: Json) Error!Json {
        var values: std.array_list.Managed(Json) = .init(self.allocator);
        try values.appendSlice(&.{ left, right });
        return .{ .array = values };
    }

    fn byte(self: Context, expr: *const ast.Expr) Error!u8 {
        if (expr.* != .int_lit) return error.UnsupportedRecord;
        return std.fmt.parseInt(u8, self.spelling(expr.int_lit), 10) catch error.UnsupportedRecord;
    }

    fn find(self: Context, name: []const u8) Error!Binding {
        for (self.bindings) |binding| {
            if (equal(name, binding.name)) return binding;
        }
        return error.UnsupportedRecord;
    }

    fn permits(self: Context, binding: Binding, field_name: []const u8) bool {
        const paths = binding.paths orelse return true;
        for (paths) |path| {
            if (path.len == 1 and equal(self.spelling(path[0]), field_name)) return true;
        }
        return false;
    }

    fn field(self: Context, expr: *const ast.Expr) Error!Returned {
        if (expr.* != .field or expr.field.target.* != .ident) return error.UnsupportedRecord;
        const binding = try self.find(self.spelling(expr.field.target.ident));
        const name = self.spelling(expr.field.name);
        if (!self.permits(binding, name)) return error.UnsupportedRecord;
        for (self.fields, 0..) |declared, offset| {
            if (equal(name, self.spelling(declared.name)))
                return .{ .owner = binding.slot.owner, .offset = offset, .handle = binding.slot.first + offset };
        }
        return error.UnsupportedRecord;
    }

    fn handle(self: Context, id: usize) Error!Json {
        return self.object(.{ .handle = try self.object(.{ .id = num(id) }) });
    }

    fn view(self: Context, expr: *const ast.Expr) Error!usize {
        if (expr.* != .ident) return error.UnsupportedRecord;
        for (self.views, 0..) |name, id| {
            if (equal(name, self.spelling(expr.ident))) return id;
        }
        return error.UnsupportedRecord;
    }

    fn place(self: Context, expr: *const ast.Expr) Error!Json {
        if (expr.* == .ident)
            return self.object(.{ .view = try self.object(.{ .id = num(try self.view(expr)) }) });
        return self.handle((try self.field(expr)).handle);
    }

    fn operand(self: Context, expr: *const ast.Expr, return_operand: bool) Error!Json {
        if (expr.* == .int_lit)
            return self.object(.{ .literal = try self.object(.{ .value = num(try self.byte(expr)) }) });
        const target = if (return_operand) num((try self.field(expr)).handle) else try self.place(expr);
        return self.object(.{ .place = try self.object(.{ .target = target }) });
    }

    fn compare(expr: *const ast.Expr) Error![]const u8 {
        if (expr.* != .binary) return error.UnsupportedRecord;
        return switch (expr.binary.op) {
            .eq => "equal",
            .ne => "unequal",
            .lt => "less",
            .le => "lessEqual",
            .gt => "greater",
            .ge => "greaterEqual",
            else => error.UnsupportedRecord,
        };
    }

    fn call(self: Context, expr: *const ast.Expr) Error!Call {
        const invocation = expr.call;
        if (invocation.callee.* != .ident) return error.UnsupportedRecord;
        const name = self.spelling(invocation.callee.ident);
        for (self.helpers, 0..) |decl, index| {
            if (decl.attrs.len != 0 or decl.kind != .fn_decl) return error.UnsupportedRecord;
            const helper = decl.kind.fn_decl;
            if (!equal(self.spelling(helper.name), name)) continue;
            if (helper.decreases != null or helper.params.len != invocation.args.len or
                helper.params.len == 0 or helper.body.attrs.len != 0) return error.UnsupportedRecord;
            const bindings = try self.allocator.alloc(Binding, helper.params.len);
            var formals: std.array_list.Managed(Json) = .init(self.allocator);
            var actuals: std.array_list.Managed(Json) = .init(self.allocator);
            for (helper.params, invocation.args, bindings, 0..) |param, arg, *binding, at| {
                const ty = param.ty orelse return error.UnsupportedRecord;
                if (param.label != null or arg.label != null or arg.value.* != .ident or ty.* != .path_borrow)
                    return error.UnsupportedRecord;
                const actual = self.spelling(arg.value.ident);
                const caller = try self.find(actual);
                const formal = self.spelling(param.name);
                for (bindings[0..at]) |previous| {
                    if (equal(previous.slot.name, caller.slot.name) or equal(previous.name, formal))
                        return error.UnsupportedRecord;
                }
                const paths = ty.path_borrow.borrow.paths;
                var encoded: std.array_list.Managed(Json) = .init(self.allocator);
                for (paths) |path| {
                    if (path.len != 1 or !self.permits(caller, self.spelling(path[0]))) return error.UnsupportedRecord;
                    try encoded.append(str(self.spelling(path[0])));
                }
                binding.* = .{ .name = formal, .slot = caller.slot, .paths = paths };
                try formals.append(try self.pair(str(formal), .{ .array = encoded }));
                try actuals.append(str(actual));
            }
            var inner = self;
            inner.bindings = bindings;
            inner.helpers = self.helpers[0..index];
            inner.views = &.{};
            var statements_to_lower = helper.body.stmts;
            var choice: ?Choice = null;
            var nested = false;
            const mode = if (helper.ret) |ret| try self.viewMode(ret) else null;
            if (mode != null) {
                if (helper.body.tail) |tail| {
                    choice = .{ .field = try inner.field(tail) };
                } else {
                    if (statements_to_lower.len == 0) return error.UnsupportedRecord;
                    const last = statements_to_lower[statements_to_lower.len - 1];
                    if (last != .return_stmt) return error.UnsupportedRecord;
                    choice = try inner.returnChoice(last.return_stmt.value orelse return error.UnsupportedRecord);
                    if (choice.? != .branch) return error.UnsupportedRecord;
                    nested = choice.?.branch.yes.* == .branch or choice.?.branch.no.* == .branch;
                    statements_to_lower = statements_to_lower[0 .. statements_to_lower.len - 1];
                }
            } else if (helper.body.tail != null) return error.UnsupportedRecord;
            return .{
                .name = name,
                .formals = .{ .array = formals },
                .actuals = .{ .array = actuals },
                .body = try inner.statements(statements_to_lower),
                .mode = mode,
                .choice = choice,
                .nested = nested,
            };
        }
        return error.UnsupportedRecord;
    }

    fn viewMode(self: Context, ty: *const ast.TypeExpr) Error![]const u8 {
        if (ty.* != .named or ty.named.path.len != 1 or ty.named.args.len != 2 or
            !equal(self.spelling(ty.named.path[0]), "View") or !isByte(ty.named.args[0]))
            return error.UnsupportedRecord;
        const mode = ty.named.args[1];
        if (mode.* != .named or mode.named.path.len != 1) return error.UnsupportedRecord;
        const name = self.spelling(mode.named.path[0]);
        if (equal(name, "Shared")) return "shared";
        if (equal(name, "Exclusive")) return "exclusive";
        return error.UnsupportedRecord;
    }

    fn returnChoice(self: Context, expr: *const ast.Expr) Error!Choice {
        if (expr.* != .if_expr) return .{ .field = try self.field(expr) };
        const branch = expr.if_expr;
        const other = branch.else_branch orelse return error.UnsupportedRecord;
        if (other.* != .block or other.block.stmts.len != 0 or branch.then_block.stmts.len != 0)
            return error.UnsupportedRecord;
        const yes = try self.allocator.create(Choice);
        const no = try self.allocator.create(Choice);
        yes.* = try self.returnChoice(branch.then_block.tail orelse return error.UnsupportedRecord);
        no.* = try self.returnChoice(other.block.tail orelse return error.UnsupportedRecord);
        const comparison = try compare(branch.cond);
        return .{ .branch = .{
            .comparison = comparison,
            .guard = (try self.field(branch.cond.binary.left)).handle,
            .right = try self.operand(branch.cond.binary.right, true),
            .yes = yes,
            .no = no,
        } };
    }

    fn returned(self: Context, value: Returned) Error!Json {
        return self.object(.{ .handle = num(value.handle), .offset = num(value.offset), .owner = num(value.owner) });
    }

    fn choiceJson(self: Context, choice: Choice, mode: []const u8, nested: bool) Error!Json {
        return switch (choice) {
            .field => |value| self.object(.{ .field = try self.object(.{ .field = try self.returned(value), .mode = str(mode) }) }),
            .branch => |branch| if (nested)
                self.object(.{ .nested = try self.object(.{
                    .comparison = str(branch.comparison),
                    .guard = num(branch.guard),
                    .no = try self.choiceJson(branch.no.*, mode, true),
                    .right = branch.right,
                    .yes = try self.choiceJson(branch.yes.*, mode, true),
                }) })
            else
                self.object(.{ .branch = try self.object(.{
                    .comparison = str(branch.comparison),
                    .guard = num(branch.guard),
                    .mode = str(mode),
                    .no = try self.returned(branch.no.field),
                    .right = branch.right,
                    .yes = try self.returned(branch.yes.field),
                }) }),
        };
    }

    fn withView(self: Context, name: []const u8) Error!Context {
        var inner = self;
        const views = try self.allocator.alloc([]const u8, self.views.len + 1);
        @memcpy(views[0..self.views.len], self.views);
        views[self.views.len] = name;
        inner.views = views;
        return inner;
    }

    fn scope(self: Context, mode: []const u8, id: usize, active: Json, after: Json, next: Json) Error!Json {
        return self.object(.{ .scope = try self.object(.{
            .after = after,
            .body = active,
            .handle = num(id),
            .mode = str(mode),
            .next = next,
            .view = num(self.views.len),
        }) });
    }

    fn scopedChoice(self: Context, choice: Choice, mode: []const u8, active: Json, next: Json) Error!Json {
        return switch (choice) {
            .field => |value| self.scope(mode, value.handle, active, done, next),
            .branch => |branch| blk: {
                const entry = branch.right.object.entries.get(0);
                const operand_value = if (equal(entry.key, "place"))
                    try self.object(.{ .place = try self.object(.{
                        .target = try self.handle(@intCast(entry.value.object.get("target").?.integer)),
                    }) })
                else
                    branch.right;
                break :blk self.branchOperation(
                    branch.comparison,
                    try self.handle(branch.guard),
                    operand_value,
                    try self.scopedChoice(branch.yes.*, mode, active, done),
                    try self.scopedChoice(branch.no.*, mode, active, done),
                    next,
                );
            },
        };
    }

    fn branchOperation(self: Context, comparison: []const u8, guard: Json, right: Json, yes: Json, no: Json, next: Json) Error!Json {
        return self.object(.{ .branch = try self.object(.{
            .comparison = str(comparison),
            .guard = guard,
            .next = next,
            .no = no,
            .right = right,
            .yes = yes,
        }) });
    }

    fn callOperation(self: Context, called: Call, next: Json) Error!Json {
        return self.object(.{ .call = try self.object(.{
            .body = called.body,
            .firstView = num(self.views.len),
            .name = str(called.name),
            .next = next,
        }) });
    }

    fn block(self: Context, body: ast.Block) Error!Json {
        if (body.tail != null or body.attrs.len != 0) return error.UnsupportedRecord;
        return self.statements(body.stmts);
    }

    fn loanEnd(self: Context, stmts: []const ast.Stmt, name: []const u8) usize {
        var end = stmts.len;
        for (stmts, 0..) |stmt, at| {
            if (viewBinding(stmt)) {
                if (self.uses(stmts[at + 1 ..], name)) return stmts.len;
                break;
            }
            if (self.statementUses(stmt, name)) end = at + 1;
        }
        return end;
    }

    fn uses(self: Context, stmts: []const ast.Stmt, name: []const u8) bool {
        for (stmts) |stmt| {
            if (self.statementUses(stmt, name)) return true;
        }
        return false;
    }

    fn placeUses(self: Context, expr: *const ast.Expr, name: []const u8) bool {
        return expr.* == .ident and equal(self.spelling(expr.ident), name);
    }

    fn operandsUse(self: Context, expr: *const ast.Expr, name: []const u8) bool {
        return if (expr.* == .binary)
            self.placeUses(expr.binary.left, name) or self.placeUses(expr.binary.right, name)
        else
            self.placeUses(expr, name);
    }

    fn statementUses(self: Context, stmt: ast.Stmt, name: []const u8) bool {
        return switch (stmt) {
            .let_stmt => |binding| self.placeUses(binding.value, name),
            .assign_stmt => |assign| self.placeUses(assign.target, name) or self.operandsUse(assign.value, name),
            .for_stmt => |loop| self.operandsUse(loop.iter, name) or self.uses(loop.body.stmts, name),
            .while_stmt => |loop| self.uses(loop.body.stmts, name),
            .expr_stmt => |item| switch (item.expr.*) {
                .view_expr => |scoped| self.placeUses(scoped.target, name) or self.uses(scoped.body.stmts, name),
                .if_expr => |choice| self.operandsUse(choice.cond, name) or self.uses(choice.then_block.stmts, name) or
                    if (choice.else_branch) |other| other.* == .block and self.uses(other.block.stmts, name) else false,
                .case_expr => |match| blk: {
                    for (match.subjects) |subject| {
                        if (self.placeUses(subject, name)) break :blk true;
                    }
                    for (match.arms) |arm| {
                        if (arm.body.* == .block and self.uses(arm.body.block.stmts, name)) break :blk true;
                    }
                    break :blk false;
                },
                else => false,
            },
            else => false,
        };
    }

    fn statements(self: Context, stmts: []const ast.Stmt) Error!Json {
        var next = done;
        var index = stmts.len;
        for (stmts, 0..) |stmt, at| {
            if (!viewBinding(stmt)) continue;
            const binding = stmt.let_stmt;
            const called = try self.call(binding.value);
            const choice = called.choice orelse return error.UnsupportedRecord;
            const name = self.spelling(binding.pattern.ident.name);
            const tail = stmts[at + 1 ..];
            const split = self.loanEnd(tail, name);
            const inner = try self.withView(name);
            const active = try inner.statements(tail[0..split]);
            const rest = try self.statements(tail[split..]);
            next = try self.callOperation(called, try self.scopedChoice(choice, called.mode.?, active, rest));
            index = at;
            break;
        }
        while (index != 0) {
            index -= 1;
            next = try self.statement(stmts[index], next);
        }
        return next;
    }

    fn caseBranch(self: Context, expr: *const ast.Expr, next: Json) Error!Json {
        const match = expr.case_expr;
        if (match.subjects.len != 1 or match.arms.len != 2) return error.UnsupportedRecord;
        const yes = match.arms[0];
        const no = match.arms[1];
        for (match.arms) |arm| {
            if (arm.guard != null or arm.body.* != .block or arm.alternatives.len != 1 or
                arm.alternatives[0].len != 1) return error.UnsupportedRecord;
        }
        const pattern = yes.alternatives[0][0];
        if (pattern.* != .literal or pattern.literal.negative or no.alternatives[0][0].* != .wildcard)
            return error.UnsupportedRecord;
        const value = std.fmt.parseInt(u8, self.spelling(pattern.literal.span), 10) catch return error.UnsupportedRecord;
        return self.branchOperation("equal", try self.place(match.subjects[0]), try self.object(.{ .literal = try self.object(.{ .value = num(value) }) }), try self.block(yes.body.block), try self.block(no.body.block), next);
    }

    fn statement(self: Context, stmt: ast.Stmt, next: Json) Error!Json {
        switch (stmt) {
            .let_stmt => |binding| {
                if (binding.pattern.* != .wildcard or binding.attrs.len != 0 or binding.ty != null)
                    return error.UnsupportedRecord;
                return self.object(.{ .discard = try self.object(.{ .next = next, .target = try self.place(binding.value) }) });
            },
            .assign_stmt => |assign| {
                if (assign.op != .assign) return error.UnsupportedRecord;
                const target = try self.place(assign.target);
                const rhs = assign.value;
                if (rhs.* == .int_lit)
                    return self.object(.{ .assign = try self.object(.{ .next = next, .target = target, .value = num(try self.byte(rhs)) }) });
                if (rhs.* == .binary and rhs.binary.op == .sub_sat)
                    return self.object(.{ .subtract = try self.object(.{
                        .amount = num(try self.byte(rhs.binary.right)),
                        .next = next,
                        .source = try self.place(rhs.binary.left),
                        .target = target,
                    }) });
                return self.object(.{ .copy = try self.object(.{ .next = next, .source = try self.place(rhs), .target = target }) });
            },
            .for_stmt => |loop| {
                if (loop.pattern.* != .wildcard or loop.decreases != null or loop.iter.* != .binary or
                    loop.iter.binary.op != .range) return error.UnsupportedRecord;
                return self.object(.{ .range = try self.object(.{
                    .body = try self.block(loop.body),
                    .first = try self.operand(loop.iter.binary.left, false),
                    .next = next,
                    .stop = try self.operand(loop.iter.binary.right, false),
                }) });
            },
            .while_stmt => |loop| {
                if (loop.cond.* != .binary or loop.cond.binary.op != .gt or loop.body.stmts.len == 0 or
                    loop.body.tail != null or loop.body.attrs.len != 0) return error.UnsupportedRecord;
                const condition = loop.cond.binary;
                const counter = (try self.field(condition.left)).handle;
                if ((try self.field(loop.decreases orelse return error.UnsupportedRecord)).handle != counter)
                    return error.UnsupportedRecord;
                const first = loop.body.stmts[0];
                if (first != .assign_stmt or first.assign_stmt.op != .assign or
                    first.assign_stmt.value.* != .binary or first.assign_stmt.value.binary.op != .sub_sat)
                    return error.UnsupportedRecord;
                const decrease = first.assign_stmt.value.binary;
                if ((try self.field(first.assign_stmt.target)).handle != counter or
                    (try self.field(decrease.left)).handle != counter) return error.UnsupportedRecord;
                const amount = try self.byte(decrease.right);
                if (amount == 0) return error.UnsupportedRecord;
                return self.object(.{ .countdown = try self.object(.{
                    .amount = num(amount),
                    .body = try self.statements(loop.body.stmts[1..]),
                    .counter = try self.handle(counter),
                    .next = next,
                    .threshold = num(try self.byte(condition.right)),
                }) });
            },
            .expr_stmt => |item| switch (item.expr.*) {
                .view_expr => |scoped| {
                    const name = self.spelling(scoped.binding orelse return error.UnsupportedRecord);
                    const mode = @tagName(scoped.mode orelse return error.UnsupportedRecord);
                    if (scoped.target.* == .ident) {
                        const id = try self.view(scoped.target);
                        var child = self;
                        const names = try self.allocator.dupe([]const u8, self.views);
                        names[id] = name;
                        child.views = names;
                        return self.object(.{ .reborrow = try self.object(.{
                            .body = try child.block(scoped.body),
                            .mode = str(mode),
                            .next = next,
                            .view = num(id),
                        }) });
                    }
                    if (scoped.body.tail != null or scoped.body.attrs.len != 0) return error.UnsupportedRecord;
                    const id = (try self.field(scoped.target)).handle;
                    const inside = scoped.body.stmts;
                    const split = self.loanEnd(inside, name);
                    const inner = try self.withView(name);
                    return self.scope(mode, id, try inner.statements(inside[0..split]), try self.statements(inside[split..]), next);
                },
                .if_expr => |choice| {
                    const comparison = try compare(choice.cond);
                    const no = if (choice.else_branch) |other| blk: {
                        if (other.* != .block) return error.UnsupportedRecord;
                        break :blk try self.block(other.block);
                    } else done;
                    return self.branchOperation(comparison, try self.place(choice.cond.binary.left), try self.operand(choice.cond.binary.right, false), try self.block(choice.then_block), no, next);
                },
                .case_expr => return self.caseBranch(item.expr, next),
                .call => {
                    const called = try self.call(item.expr);
                    const rest = if (called.choice) |choice|
                        try self.scopedChoice(choice, called.mode.?, done, next)
                    else
                        next;
                    return self.callOperation(called, rest);
                },
                else => return error.UnsupportedRecord,
            },
            else => return error.UnsupportedRecord,
        }
    }
};

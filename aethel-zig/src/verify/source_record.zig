const std = @import("std");
const ast = @import("../frontend/ast.zig");
const lexer = @import("../frontend/lexer.zig");
const sema = @import("../sema/sema.zig");

const Json = std.json.Value;
const Error = std.mem.Allocator.Error || error{UnsupportedRecord};
const record_mir_version = 16;
const done: Json = .{ .string = "done" };

pub fn encode(allocator: std.mem.Allocator, tree: *const ast.Ast, checked: *const sema.CheckedModule) Error![]const u8 {
    if (checked.hasErrors()) return error.UnsupportedRecord;
    return encodeCandidate(allocator, tree, checked);
}

pub fn encodeCandidate(allocator: std.mem.Allocator, tree: *const ast.Ast, checked: *const sema.CheckedModule) Error![]const u8 {
    if (tree.hasErrors() or tree.module.decls.len < 2 or checked.records.len != 1) return error.UnsupportedRecord;
    const record = tree.module.decls[0];
    const entry = tree.module.decls[tree.module.decls.len - 1];
    if (record.attrs.len != 0 or entry.attrs.len != 0 or record.kind != .type_decl or entry.kind != .fn_decl)
        return error.UnsupportedRecord;
    const declaration = record.kind.type_decl;
    const function = entry.kind.fn_decl;
    if (declaration.body != .record or function.params.len != 0 or function.body.stmts.len == 0 or
        !std.mem.eql(u8, function.name.slice(tree.source), "main")) return error.UnsupportedRecord;
    const first = function.body.stmts[0];
    if (first != .let_stmt or first.let_stmt.pattern.* != .ident or first.let_stmt.value.* != .record_lit)
        return error.UnsupportedRecord;
    const literal = first.let_stmt.value.record_lit;
    const fields = checked.records[0].fields;
    if (fields.len != literal.fields.len or fields.len != declaration.body.record.len or literal.path.len != 1) return error.UnsupportedRecord;
    const record_name = declaration.name.slice(tree.source);
    if (!std.mem.eql(u8, record_name, literal.path[0].slice(tree.source))) return error.UnsupportedRecord;
    var lower: Lower = .{
        .allocator = allocator,
        .source = tree.source,
        .tokens = tree.tokens,
        .root = first.let_stmt.pattern.ident.name.slice(tree.source),
        .fields = fields,
    };
    var initial: std.array_list.Managed(Json) = .init(allocator);
    for (fields, declaration.body.record) |field, declared| {
        if (declared.ty.* != .primitive or declared.ty.primitive.prim != .unsigned or
            declared.ty.primitive.prim.unsigned != 8 or field.bits != 8 or field.signed or
            !std.mem.eql(u8, field.name, lower.spelling(declared.name))) return error.UnsupportedRecord;
        const name = field.name;
        for (literal.fields) |init| {
            if (std.mem.eql(u8, name, lower.spelling(init.name))) {
                var pair: std.array_list.Managed(Json) = .init(allocator);
                try pair.append(.{ .string = name });
                try pair.append(number(try lower.byte(init.value orelse return error.UnsupportedRecord)));
                try initial.append(.{ .array = pair });
                break;
            }
        } else return error.UnsupportedRecord;
    }
    var functions: std.array_list.Managed(Json) = .init(allocator);
    var scoped: std.array_list.Managed(Json) = .init(allocator);
    var callbacks: std.array_list.Managed(Callback) = .init(allocator);
    var callees: std.array_list.Managed(Callee) = .init(allocator);
    for (tree.module.decls[1 .. tree.module.decls.len - 1]) |decl| {
        if (decl.attrs.len != 0 or decl.kind != .fn_decl) return error.UnsupportedRecord;
        const helper = decl.kind.fn_decl;
        if (helper.params.len != 1 or helper.decreases != null) return error.UnsupportedRecord;
        const parameter = helper.params[0];
        const contract = parameter.ty orelse return error.UnsupportedRecord;
        if (contract.* == .fn_type) {
            const name = lower.spelling(helper.name);
            const param = lower.spelling(parameter.name);
            if (helper.body.tail != null or contract.fn_type.params.len != 0) return error.UnsupportedRecord;
            var invocations: std.array_list.Managed(Json) = .init(allocator);
            for (helper.body.stmts) |stmt| {
                if (stmt != .expr_stmt or stmt.expr_stmt.expr.* != .call) return error.UnsupportedRecord;
                const invocation = stmt.expr_stmt.expr.call;
                if (invocation.args.len != 0 or invocation.callee.* != .ident or
                    !std.mem.eql(u8, param, lower.spelling(invocation.callee.ident))) return error.UnsupportedRecord;
                try invocations.append(.{ .string = param });
            }
            try callbacks.append(.{ .name = name, .parameter = param, .count = invocations.items.len });
            try scoped.append(try lower.object(.{
                .invocations = Json{ .array = invocations },
                .name = Json{ .string = name },
                .parameter = Json{ .string = param },
                .returned = Json.null,
            }));
            continue;
        }
        if (contract.* != .path_borrow) return error.UnsupportedRecord;
        var paths: std.array_list.Managed(Json) = .init(allocator);
        for (contract.path_borrow.borrow.paths) |path| {
            if (path.len != 1) return error.UnsupportedRecord;
            try paths.append(.{ .string = lower.spelling(path[0]) });
        }
        var context = lower;
        context.root = lower.spelling(parameter.name);
        context.callees = callees.items;
        context.callbacks = callbacks.items;
        const view_mode: ?[]const u8 = if (helper.ret) |ret| blk: {
            if (ret.* != .named or ret.named.path.len != 1 or ret.named.args.len != 2 or
                !std.mem.eql(u8, lower.spelling(ret.named.path[0]), "View")) break :blk null;
            const mode = ret.named.args[1];
            if (mode.* != .named or mode.named.path.len != 1) return error.UnsupportedRecord;
            const spelling = lower.spelling(mode.named.path[0]);
            if (std.mem.eql(u8, spelling, "Shared")) break :blk "shared";
            if (std.mem.eql(u8, spelling, "Exclusive")) break :blk "exclusive";
            return error.UnsupportedRecord;
        } else null;
        var helper_statements = helper.body.stmts;
        var conditional: ?ConditionalView = null;
        if (view_mode != null and helper.body.tail == null and helper_statements.len != 0) {
            const last = helper_statements[helper_statements.len - 1];
            if (last == .return_stmt) {
                const expr = last.return_stmt.value orelse return error.UnsupportedRecord;
                if (expr.* != .if_expr) return error.UnsupportedRecord;
                const branch = expr.if_expr;
                const other = branch.else_branch orelse return error.UnsupportedRecord;
                if (other.* != .block or branch.then_block.stmts.len != 0 or other.block.stmts.len != 0)
                    return error.UnsupportedRecord;
                conditional = .{
                    .guard = try context.guard(branch.cond),
                    .yes = try context.offset(branch.then_block.tail orelse return error.UnsupportedRecord),
                    .no = try context.offset(other.block.tail orelse return error.UnsupportedRecord),
                };
                helper_statements = helper_statements[0 .. helper_statements.len - 1];
            }
        }
        const body = try context.statements(helper_statements);
        const result_offset = if (helper.body.tail) |tail| try context.offset(tail) else null;
        const result = if (conditional) |choice|
            try lower.object(.{ .viewIf = try lower.object(.{
                .comparison = choice.guard.comparison,
                .guard = choice.guard.place,
                .mode = Json{ .string = view_mode.? },
                .no = number(choice.no),
                .right = choice.guard.right,
                .yes = number(choice.yes),
            }) })
        else if (result_offset) |slot|
            if (view_mode) |mode|
                try lower.object(.{ .view = try lower.object(.{ .mode = Json{ .string = mode }, .offset = number(slot) }) })
            else
                try lower.object(.{ .byte = try lower.object(.{ .offset = number(slot) }) })
        else
            Json{ .string = "unit" };
        const name = lower.spelling(helper.name);
        try callees.append(.{ .name = name, .body = body, .result = result_offset, .view_mode = view_mode, .conditional = conditional });
        try functions.append(try lower.object(.{
            .body = body,
            .name = Json{ .string = name },
            .paths = Json{ .array = paths },
            .result = result,
        }));
    }
    lower.callees = callees.items;
    lower.callbacks = callbacks.items;
    var moves: std.array_list.Managed(Json) = .init(allocator);
    const statements = function.body.stmts[1..];
    var start: usize = 0;
    for (statements) |stmt| {
        if (stmt != .let_stmt or stmt.let_stmt.value.* != .unary or
            stmt.let_stmt.value.unary.op != .move_op) break;
        const binding = stmt.let_stmt;
        const operand_expr = binding.value.unary.operand;
        if (operand_expr.* != .ident or binding.pattern.* != .ident or
            !std.mem.eql(u8, lower.root, lower.spelling(operand_expr.ident))) return error.UnsupportedRecord;
        const destination = lower.spelling(binding.pattern.ident.name);
        try moves.append(try lower.object(.{
            .fromName = Json{ .string = lower.root },
            .toName = Json{ .string = destination },
        }));
        lower.root = destination;
        start += 1;
    }
    const module = try lower.object(.{
        .body = try lower.statements(statements[start..]),
        .fields = Json{ .array = initial },
        .functions = Json{ .array = functions },
        .moves = Json{ .array = moves },
        .record = Json{ .string = record_name },
        .result = number(try lower.offset(function.body.tail orelse return error.UnsupportedRecord)),
        .scopedHelpers = Json{ .array = scoped },
        .version = number(record_mir_version),
    });
    return std.json.Stringify.valueAlloc(allocator, module, .{});
}

fn number(value: usize) Json {
    return .{ .integer = @intCast(value) };
}

const Callee = struct {
    name: []const u8,
    body: Json,
    result: ?usize,
    view_mode: ?[]const u8,
    conditional: ?ConditionalView,
};

const Guard = struct {
    comparison: Json,
    place: Json,
    right: Json,
};

const ConditionalView = struct {
    guard: Guard,
    yes: usize,
    no: usize,
};

const Callback = struct {
    name: []const u8,
    parameter: []const u8,
    count: usize,
};

const View = struct {
    name: []const u8,
    offset: usize,
};

const Lower = struct {
    allocator: std.mem.Allocator,
    source: []const u8,
    tokens: []const lexer.Token,
    views: []const View = &.{},
    root: []const u8,
    // These are reference byte slots in declaration order.
    fields: []const sema.CheckedField,
    callees: []const Callee = &.{},
    callbacks: []const Callback = &.{},

    fn object(self: Lower, values: anytype) Error!Json {
        var map: std.json.ObjectMap = .{};
        inline for (@typeInfo(@TypeOf(values)).@"struct".field_names) |name| {
            try map.put(self.allocator, name, @field(values, name));
        }
        return .{ .object = map };
    }

    fn spelling(self: Lower, span: ast.Span) []const u8 {
        return span.slice(self.source);
    }

    fn byte(self: Lower, expr: *const ast.Expr) Error!u8 {
        if (expr.* != .int_lit) return error.UnsupportedRecord;
        return std.fmt.parseInt(u8, self.spelling(expr.int_lit), 10) catch error.UnsupportedRecord;
    }

    fn offset(self: Lower, expr: *const ast.Expr) Error!usize {
        if (expr.* != .field or expr.field.target.* != .ident or
            !std.mem.eql(u8, self.root, self.spelling(expr.field.target.ident))) return error.UnsupportedRecord;
        for (self.fields, 0..) |field, index| {
            if (std.mem.eql(u8, field.name, self.spelling(expr.field.name))) return index;
        }
        return error.UnsupportedRecord;
    }

    fn place(self: Lower, expr: *const ast.Expr) Error!Json {
        if (expr.* == .ident) {
            const index = try self.viewIndex(expr);
            return self.object(.{ .view = try self.object(.{
                .index = number(index),
                .offset = number(self.views[index].offset),
            }) });
        }
        return self.object(.{ .field = try self.object(.{ .offset = number(try self.offset(expr)) }) });
    }

    fn viewIndex(self: Lower, expr: *const ast.Expr) Error!usize {
        if (expr.* != .ident) return error.UnsupportedRecord;
        for (self.views, 0..) |view, index| {
            if (std.mem.eql(u8, view.name, self.spelling(expr.ident))) return index;
        }
        return error.UnsupportedRecord;
    }

    fn mentions(self: Lower, span: ast.Span, name: []const u8) bool {
        var previous: ?lexer.Token.Tag = null;
        for (self.tokens) |token| {
            if (token.loc.start < span.start) continue;
            if (token.loc.start >= span.end) break;
            if (token.tag == .ident and previous != .dot and
                std.mem.eql(u8, name, self.source[token.loc.start..token.loc.end])) return true;
            previous = token.tag;
        }
        return false;
    }

    fn viewScope(self: Lower, expr: *const ast.Expr, next: Json) Error!Json {
        const scope = expr.view_expr;
        const name = self.spelling(scope.binding orelse return error.UnsupportedRecord);
        const mode = Json{ .string = @tagName(scope.mode orelse return error.UnsupportedRecord) };
        if (scope.body.tail != null or scope.body.attrs.len != 0) return error.UnsupportedRecord;
        var inner = self;
        if (scope.target.* == .ident) {
            const index = try self.viewIndex(scope.target);
            const views = try self.allocator.dupe(View, self.views);
            views[index].name = name;
            inner.views = views;
            return self.object(.{ .reborrow = try self.object(.{
                .body = try inner.block(scope.body),
                .mode = mode,
                .next = next,
                .parent = number(index),
            }) });
        }
        return self.withView(name, mode, try self.offset(scope.target), scope.body.stmts, next, true);
    }

    fn withView(self: Lower, name: []const u8, mode: Json, offset_value: usize, stmts: []const ast.Stmt, next: Json, explicit: bool) Error!Json {
        var inner = self;
        const views = try self.allocator.alloc(View, self.views.len + 1);
        views[0] = .{ .name = name, .offset = offset_value };
        @memcpy(views[1..], self.views);
        inner.views = views;
        const split = self.loanEnd(stmts, name);
        const suffix = if (split == stmts.len) next else if (!explicit) try self.statements(stmts[split..]) else try self.object(.{
            .sequence = try self.object(.{ .body = try self.statements(stmts[split..]), .next = next }),
        });
        return self.object(.{ .withView = try self.object(.{
            .body = try inner.statements(stmts[0..split]),
            .mode = mode,
            .next = suffix,
            .offset = number(offset_value),
        }) });
    }

    fn loanEnd(self: Lower, stmts: []const ast.Stmt, name: []const u8) usize {
        var end = stmts.len;
        for (stmts, 0..) |stmt, index| {
            if (self.mentions(stmt.getSpan(), name)) end = index + 1;
        }
        return end;
    }

    fn guard(self: Lower, expr: *const ast.Expr) Error!Guard {
        if (expr.* != .binary) return error.UnsupportedRecord;
        const comparison = switch (expr.binary.op) {
            .eq => "equal",
            .ne => "unequal",
            .lt => "less",
            .le => "lessEqual",
            .gt => "greater",
            .ge => "greaterEqual",
            else => return error.UnsupportedRecord,
        };
        return .{
            .comparison = .{ .string = comparison },
            .place = try self.place(expr.binary.left),
            .right = try self.operand(expr.binary.right),
        };
    }

    fn branchOperation(self: Lower, condition: Guard, yes: Json, no: Json, next: Json) Error!Json {
        return self.object(.{ .branch = try self.object(.{
            .comparison = condition.comparison,
            .next = next,
            .no = no,
            .place = condition.place,
            .right = condition.right,
            .yes = yes,
        }) });
    }

    fn conditionalView(self: Lower, choice: ConditionalView, mode: Json, name: []const u8, stmts: []const ast.Stmt, next: Json) Error!Json {
        const split = self.loanEnd(stmts, name);
        const yes = try self.withView(name, mode, choice.yes, stmts[0..split], done, false);
        const no = try self.withView(name, mode, choice.no, stmts[0..split], done, false);
        const continuation = if (split == stmts.len) next else try self.statements(stmts[split..]);
        return self.branchOperation(choice.guard, yes, no, continuation);
    }

    fn operand(self: Lower, expr: *const ast.Expr) Error!Json {
        if (expr.* == .int_lit)
            return self.object(.{ .literal = try self.object(.{ .value = number(try self.byte(expr)) }) });
        return self.object(.{ .place = try self.object(.{ .target = try self.place(expr) }) });
    }

    fn block(self: Lower, body: ast.Block) Error!Json {
        if (body.attrs.len != 0 or body.tail != null) return error.UnsupportedRecord;
        return self.statements(body.stmts);
    }

    fn statements(self: Lower, stmts: []const ast.Stmt) Error!Json {
        var next = done;
        var index = stmts.len;
        for (stmts, 0..) |stmt, at| {
            if (stmt != .let_stmt or stmt.let_stmt.pattern.* != .ident or stmt.let_stmt.value.* != .call) continue;
            const binding = stmt.let_stmt;
            const callee = try self.resolveCall(binding.value);
            const mode = callee.view_mode orelse return error.UnsupportedRecord;
            const name = self.spelling(binding.pattern.ident.name);
            const mode_json = Json{ .string = mode };
            const scope = if (callee.conditional) |choice|
                try self.conditionalView(choice, mode_json, name, stmts[at + 1 ..], done)
            else
                try self.withView(name, mode_json, callee.result orelse return error.UnsupportedRecord, stmts[at + 1 ..], done, false);
            next = try self.callOperation(callee.name, callee.body, scope);
            index = at;
            break;
        }
        while (index > 0) {
            index -= 1;
            next = try self.statement(stmts[index], next);
        }
        return next;
    }

    fn resolveCall(self: Lower, expr: *const ast.Expr) Error!Callee {
        const invocation = expr.call;
        if (invocation.callee.* != .ident or invocation.args.len != 1 or invocation.args[0].label != null)
            return error.UnsupportedRecord;
        const arg = invocation.args[0].value;
        if (arg.* != .ident or !std.mem.eql(u8, self.root, self.spelling(arg.ident)))
            return error.UnsupportedRecord;
        const name = self.spelling(invocation.callee.ident);
        for (self.callees) |callee| {
            if (std.mem.eql(u8, name, callee.name)) return callee;
        }
        return error.UnsupportedRecord;
    }

    fn callOperation(self: Lower, name: []const u8, body: Json, next: Json) Error!Json {
        return self.object(.{ .call = try self.object(.{
            .body = body,
            .name = Json{ .string = name },
            .next = next,
        }) });
    }

    fn call(self: Lower, expr: *const ast.Expr, target: ?Json, next: Json) Error!Json {
        const invocation = expr.call;
        if (target == null and invocation.callee.* == .ident and invocation.args.len == 1 and
            invocation.args[0].label == null and invocation.args[0].value.* == .lambda)
        {
            const name = self.spelling(invocation.callee.ident);
            const lambda = invocation.args[0].value.lambda;
            if (lambda.params.len != 0) return error.UnsupportedRecord;
            for (self.callbacks) |callback| {
                if (!std.mem.eql(u8, name, callback.name)) continue;
                const actual = try self.block(lambda.body);
                var expanded = done;
                if (callback.count == 0) {
                    const zero = try self.object(.{ .literal = try self.object(.{ .value = number(0) }) });
                    expanded = try self.object(.{ .range = try self.object(.{
                        .body = actual,
                        .first = zero,
                        .next = done,
                        .stop = zero,
                    }) });
                } else {
                    for (0..callback.count) |_| expanded = try self.callOperation(callback.parameter, actual, expanded);
                }
                return self.callOperation(name, expanded, next);
            }
            return error.UnsupportedRecord;
        }
        const callee = try self.resolveCall(expr);
        const rest = if (callee.conditional) |choice| blk: {
            if (target != null) return error.UnsupportedRecord;
            break :blk try self.conditionalView(choice, .{ .string = callee.view_mode.? }, "", &.{}, next);
        } else if (callee.result) |slot| blk: {
            if (callee.view_mode) |mode| {
                if (target != null) return error.UnsupportedRecord;
                break :blk try self.withView("", .{ .string = mode }, slot, &.{}, next, false);
            }
            const source = try self.object(.{ .field = try self.object(.{ .offset = number(slot) }) });
            if (target) |destination|
                break :blk try self.object(.{ .copy = try self.object(.{ .next = next, .source = source, .target = destination }) });
            break :blk try self.object(.{ .discard = try self.object(.{ .next = next, .place = source }) });
        } else if (target == null) next else return error.UnsupportedRecord;
        return self.callOperation(callee.name, callee.body, rest);
    }

    fn fork(self: Lower, expr: *const ast.Expr, next: Json) Error!Json {
        const group = expr.fork_expr;
        if (!group.explicit_join or group.is_parallel) return error.UnsupportedRecord;
        var tasks: std.array_list.Managed(Json) = .init(self.allocator);
        for (group.branches) |task| {
            if (task.tail != null or task.attrs.len != 0) return error.UnsupportedRecord;
            // The parser represents the unbraced task list in fork {} as a
            // synthetic block starting at the fork keyword.
            if (task.stmts.len == 0 and task.span.start == group.span.start) continue;
            var accesses: std.array_list.Managed(Json) = .init(self.allocator);
            for (task.stmts) |stmt| {
                const access = switch (stmt) {
                    .let_stmt => |binding| blk: {
                        if (binding.pattern.* != .wildcard or binding.attrs.len != 0 or binding.ty != null)
                            return error.UnsupportedRecord;
                        break :blk try self.object(.{ .read = try self.object(.{
                            .place = number(try self.offset(binding.value)),
                        }) });
                    },
                    .assign_stmt => |assignment| blk: {
                        if (assignment.op != .assign) return error.UnsupportedRecord;
                        break :blk try self.object(.{ .write = try self.object(.{
                            .place = number(try self.offset(assignment.target)),
                            .value = number(try self.byte(assignment.value)),
                        }) });
                    },
                    else => return error.UnsupportedRecord,
                };
                try accesses.append(access);
            }
            try tasks.append(.{ .array = accesses });
        }
        return self.object(.{ .fork = try self.object(.{ .next = next, .tasks = Json{ .array = tasks } }) });
    }

    fn caseBranch(self: Lower, expr: *const ast.Expr, next: Json) Error!Json {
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
        const value = std.fmt.parseInt(u8, self.spelling(pattern.literal.span), 10) catch
            return error.UnsupportedRecord;
        return self.object(.{ .branch = try self.object(.{
            .comparison = Json{ .string = "equal" },
            .next = next,
            .no = try self.block(no.body.block),
            .place = try self.place(match.subjects[0]),
            .right = try self.object(.{ .literal = try self.object(.{ .value = number(value) }) }),
            .yes = try self.block(yes.body.block),
        }) });
    }

    fn statement(self: Lower, stmt: ast.Stmt, next: Json) Error!Json {
        switch (stmt) {
            .let_stmt => |binding| {
                if (binding.pattern.* != .wildcard or binding.attrs.len != 0 or binding.ty != null)
                    return error.UnsupportedRecord;
                return self.object(.{ .discard = try self.object(.{
                    .next = next,
                    .place = try self.place(binding.value),
                }) });
            },
            .for_stmt => |loop| {
                if (loop.pattern.* != .wildcard or loop.decreases != null or
                    loop.iter.* != .binary or loop.iter.binary.op != .range)
                    return error.UnsupportedRecord;
                return self.object(.{ .range = try self.object(.{
                    .body = try self.block(loop.body),
                    .first = try self.operand(loop.iter.binary.left),
                    .next = next,
                    .stop = try self.operand(loop.iter.binary.right),
                }) });
            },
            .while_stmt => |loop| {
                if (loop.cond.* != .binary or loop.cond.binary.op != .gt or loop.body.stmts.len == 0)
                    return error.UnsupportedRecord;
                const condition = loop.cond.binary;
                const counter = try self.offset(condition.left);
                if (try self.offset(loop.decreases orelse return error.UnsupportedRecord) != counter)
                    return error.UnsupportedRecord;
                const first = loop.body.stmts[0];
                if (first != .assign_stmt or first.assign_stmt.op != .assign or
                    first.assign_stmt.value.* != .binary or first.assign_stmt.value.binary.op != .sub_sat)
                    return error.UnsupportedRecord;
                const decrease = first.assign_stmt.value.binary;
                if (try self.offset(first.assign_stmt.target) != counter or try self.offset(decrease.left) != counter)
                    return error.UnsupportedRecord;
                const bound = try self.place(condition.left);
                const guard_read = try self.object(.{ .discard = try self.object(.{ .next = done, .place = bound }) });
                return self.object(.{ .repeatFrom = try self.object(.{
                    .body = try self.object(.{ .sequence = try self.object(.{
                        .body = try self.block(loop.body),
                        .next = guard_read,
                    }) }),
                    .bound = bound,
                    .iterations = try self.object(.{ .countdown = try self.object(.{
                        .amount = number(try self.byte(decrease.right)),
                        .threshold = number(try self.byte(condition.right)),
                    }) }),
                    .next = next,
                }) });
            },
            .assign_stmt => |assign| {
                if (assign.op != .assign) return error.UnsupportedRecord;
                const target = try self.place(assign.target);
                const rhs = assign.value;
                if (rhs.* == .call) return self.call(rhs, target, next);
                if (rhs.* == .int_lit)
                    return self.object(.{ .assign = try self.object(.{ .next = next, .target = target, .value = number(try self.byte(rhs)) }) });
                if (rhs.* == .binary and rhs.binary.op == .sub_sat)
                    return self.object(.{ .subtractFrom = try self.object(.{
                        .amount = number(try self.byte(rhs.binary.right)),
                        .next = next,
                        .source = try self.place(rhs.binary.left),
                        .target = target,
                    }) });
                return self.object(.{ .copy = try self.object(.{ .next = next, .source = try self.place(rhs), .target = target }) });
            },
            .expr_stmt => |expr_stmt| {
                const expr = expr_stmt.expr;
                if (expr.* == .call) return self.call(expr, null, next);
                if (expr.* == .view_expr) return self.viewScope(expr, next);
                if (expr.* == .case_expr) return self.caseBranch(expr, next);
                if (expr.* == .fork_expr) return self.fork(expr, next);
                if (expr.* != .if_expr) return error.UnsupportedRecord;
                const branch = expr.if_expr;
                const no = if (branch.else_branch) |other| blk: {
                    if (other.* != .block) return error.UnsupportedRecord;
                    break :blk try self.block(other.block);
                } else done;
                return self.branchOperation(try self.guard(branch.cond), try self.block(branch.then_block), no, next);
            },
            else => return error.UnsupportedRecord,
        }
    }
};

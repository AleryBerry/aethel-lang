const std = @import("std");
const ast = @import("../frontend/ast.zig");
const sema = @import("../sema/sema.zig");

const Json = std.json.Value;
const Error = std.mem.Allocator.Error || error{UnsupportedRecord};
const unit: Json = .{ .string = "unit" };

const Binding = struct {
    parent: ?*const Binding,
    name: []const u8,
    id: usize,

    fn push(parent: ?*const Binding, name: []const u8) Binding {
        return .{ .parent = parent, .name = name, .id = if (parent) |node| node.id + 1 else 0 };
    }
};

pub fn encode(allocator: std.mem.Allocator, tree: *const ast.Ast, _: *const sema.CheckedModule) Error![]const u8 {
    if (tree.module.decls.len == 0) return error.UnsupportedRecord;
    const context: Lower = .{ .allocator = allocator, .source = tree.source, .declarations = tree.module.decls };
    var recursive = false;
    for (tree.module.decls) |decl| {
        if (decl.kind != .fn_decl or decl.attrs.len != 0) return error.UnsupportedRecord;
        recursive = recursive or decl.kind.fn_decl.decreases != null;
    }
    const last = tree.module.decls.len - 1;
    const main = tree.module.decls[last].kind.fn_decl;
    if (!equal(context.text(main.name), "main") or main.params.len != 0 or main.decreases != null)
        return error.UnsupportedRecord;
    const module = if (recursive) try context.recursiveModule(last) else try context.object(.{
        .expression = try context.moduleBody(0, null),
        .version = nat(15),
    });
    return std.json.Stringify.valueAlloc(allocator, module, .{});
}

fn equal(a: []const u8, b: []const u8) bool {
    return std.mem.eql(u8, a, b);
}

fn nat(value: usize) Json {
    return .{ .integer = @intCast(value) };
}

fn boolean(value: bool) Json {
    return .{ .bool = value };
}

fn string(value: []const u8) Json {
    return .{ .string = value };
}

const Lower = struct {
    allocator: std.mem.Allocator,
    source: []const u8,
    declarations: []const ast.Decl,
    recursive: bool = false,

    fn object(self: Lower, fields: anytype) Error!Json {
        var map: std.json.ObjectMap = .{};
        inline for (@typeInfo(@TypeOf(fields)).@"struct".field_names) |name| {
            try map.put(self.allocator, name, @field(fields, name));
        }
        return .{ .object = map };
    }

    fn array(self: Lower, items: []const Json) Error!Json {
        var values: std.array_list.Managed(Json) = .init(self.allocator);
        try values.appendSlice(items);
        return .{ .array = values };
    }

    fn text(self: Lower, span: ast.Span) []const u8 {
        return span.slice(self.source);
    }

    fn emptyEffect(self: Lower) Error!Json {
        const empty = try self.array(&.{});
        return self.object(.{ .invalidates = empty, .reads = empty, .writes = empty });
    }

    fn intType(self: Lower) Error!Json {
        return self.object(.{ .int = try self.object(.{ .bits = nat(8), .signed = boolean(false) }) });
    }

    fn ty(self: Lower, t: *const ast.TypeExpr) Error!Json {
        return switch (t.*) {
            .primitive => |p| switch (p.prim) {
                .bool => string("bool"),
                .unsigned => |bits| if (bits == 8) self.intType() else error.UnsupportedRecord,
                else => error.UnsupportedRecord,
            },
            .tuple => |tuple| self.types(tuple.elems),
            .fn_type => |function| self.object(.{ .arrow = try self.object(.{
                .cod = try self.ty(function.ret),
                .dom = try self.types(function.params),
                .eff = try self.emptyEffect(),
            }) }),
            .named => |named| blk: {
                if (named.path.len != 1 or !equal(self.text(named.path[0]), "Result") or named.args.len != 2)
                    return error.UnsupportedRecord;
                break :blk self.object(.{ .sum = try self.object(.{
                    .left = try self.ty(named.args[0]),
                    .right = try self.ty(named.args[1]),
                }) });
            },
            else => error.UnsupportedRecord,
        };
    }

    fn types(self: Lower, params: []const *const ast.TypeExpr) Error!Json {
        return switch (params.len) {
            0 => unit,
            1 => self.ty(params[0]),
            else => self.product(try self.ty(params[0]), try self.types(params[1..])),
        };
    }

    fn product(self: Lower, left: Json, right: Json) Error!Json {
        return self.object(.{ .prod = try self.object(.{ .left = left, .right = right }) });
    }

    fn paramTypes(self: Lower, params: []const ast.Param) Error!Json {
        if (params.len == 0) return unit;
        const first = try self.ty(params[0].ty orelse return error.UnsupportedRecord);
        return if (params.len == 1) first else self.product(first, try self.paramTypes(params[1..]));
    }

    fn variable(self: Lower, id: usize) Error!Json {
        return self.object(.{ .@"var" = if (self.recursive) try self.object(.{ .index = nat(id) }) else try self.object(.{ .id = nat(id) }) });
    }

    fn letBind(self: Lower, id: usize, value: Json, body: Json) Error!Json {
        return self.object(.{ .letBind = if (self.recursive)
            try self.object(.{ .body = body, .initial = value })
        else
            try self.object(.{ .body = body, .id = nat(id), .val = value }) });
    }

    fn projection(self: Lower, first: bool, value: Json) Error!Json {
        const operand = try self.object(.{ .p = value });
        return if (first) self.object(.{ .fst = operand }) else self.object(.{ .snd = operand });
    }

    fn lambda(self: Lower, params: []const ast.Param, body: ast.Block, scope: ?*const Binding) Error!Json {
        const parameter = Binding.push(scope, if (params.len == 1) self.text(params[0].name) else "");
        const lowered = if (params.len <= 1) try self.block(body, &parameter) else try self.bindArguments(params, body, &parameter);
        return self.object(.{ .lam = try self.object(.{
            .body = lowered,
            .eff = try self.emptyEffect(),
            .param = nat(parameter.id),
            .paramTy = try self.paramTypes(params),
        }) });
    }

    fn bindArguments(self: Lower, params: []const ast.Param, body: ast.Block, tuple: *const Binding) Error!Json {
        const head = Binding.push(tuple, self.text(params[0].name));
        const value = try self.variable(tuple.id);
        if (params.len == 1) return self.letBind(head.id, value, try self.block(body, &head));
        const tail = Binding.push(&head, "");
        return self.letBind(head.id, try self.projection(true, value), try self.letBind(
            tail.id,
            try self.projection(false, value),
            try self.bindArguments(params[1..], body, &tail),
        ));
    }

    fn moduleBody(self: Lower, index: usize, scope: ?*const Binding) Error!Json {
        const definition = self.declarations[index].kind.fn_decl;
        if (index + 1 == self.declarations.len) return self.block(definition.body, scope);
        const binding = Binding.push(scope, self.text(definition.name));
        return self.letBind(binding.id, try self.lambda(definition.params, definition.body, scope), try self.moduleBody(index + 1, &binding));
    }

    fn recursiveModule(context: Lower, last: usize) Error!Json {
        var self = context;
        self.recursive = true;
        var functions: std.array_list.Managed(Json) = .init(self.allocator);
        for (self.declarations[0..last]) |decl| {
            const definition = decl.kind.fn_decl;
            if (definition.params.len != 1) return error.UnsupportedRecord;
            const parameter = Binding.push(null, self.text(definition.params[0].name));
            const measure = if (definition.decreases) |decrease| blk: {
                if (decrease.* != .ident) return error.UnsupportedRecord;
                break :blk string(self.text(decrease.ident));
            } else Json.null;
            const body = try self.block(definition.body, &parameter);
            try functions.append(try self.array(&.{ string(self.text(definition.name)), try self.array(&.{ measure, body }) }));
        }
        return self.object(.{
            .entry = try self.block(self.declarations[last].kind.fn_decl.body, null),
            .functions = Json{ .array = functions },
            .version = nat(2),
        });
    }

    fn block(self: Lower, body: ast.Block, scope: ?*const Binding) Error!Json {
        if (body.attrs.len != 0) return error.UnsupportedRecord;
        return self.statements(body.stmts, body.tail, scope);
    }

    fn statements(self: Lower, stmts: []const ast.Stmt, tail: ?*const ast.Expr, scope: ?*const Binding) Error!Json {
        if (stmts.len == 0) {
            if (tail) |value| return self.expr(value, scope);
            return if (self.recursive) error.UnsupportedRecord else unit;
        }
        if (stmts[0] != .let_stmt) return error.UnsupportedRecord;
        const let = stmts[0].let_stmt;
        if (let.pattern.* != .ident or let.mutable or let.attrs.len != 0) return error.UnsupportedRecord;
        const binding = Binding.push(scope, self.text(let.pattern.ident.name));
        return self.letBind(binding.id, try self.expr(let.value, scope), try self.statements(stmts[1..], tail, &binding));
    }

    fn pair(self: Lower, first: Json, second: Json) Error!Json {
        return self.object(.{ .pair = try self.object(.{ .fst = first, .snd = second }) });
    }

    fn tupleValues(self: Lower, values: []const *const ast.Expr, scope: ?*const Binding) Error!Json {
        return switch (values.len) {
            0 => unit,
            1 => self.expr(values[0], scope),
            else => self.pair(try self.expr(values[0], scope), try self.tupleValues(values[1..], scope)),
        };
    }

    fn arguments(self: Lower, args: []const ast.CallArg, scope: ?*const Binding) Error!Json {
        if (args.len == 0) return unit;
        if (args[0].label != null) return error.UnsupportedRecord;
        const first = try self.expr(args[0].value, scope);
        return if (args.len == 1) first else self.pair(first, try self.arguments(args[1..], scope));
    }

    fn call(self: Lower, callee: *const ast.Expr, args: []const ast.CallArg, scope: ?*const Binding) Error!Json {
        if (!self.recursive) return self.object(.{ .app = try self.object(.{
            .arg = try self.arguments(args, scope),
            .@"fn" = try self.expr(callee, scope),
        }) });
        if (callee.* != .ident or args.len != 1 or args[0].label != null) return error.UnsupportedRecord;
        const name = self.text(callee.ident);
        for (self.declarations[0 .. self.declarations.len - 1], 0..) |decl, index| {
            if (!equal(name, self.text(decl.kind.fn_decl.name))) continue;
            return self.object(.{ .call = try self.object(.{
                .argument = try self.expr(args[0].value, scope),
                .target = nat(index),
            }) });
        }
        return error.UnsupportedRecord;
    }

    fn resultCase(self: Lower, expression: *const ast.Expr, scope: ?*const Binding) Error!Json {
        const match = expression.case_expr;
        if (match.subjects.len != 1 or match.arms.len != 2) return error.UnsupportedRecord;
        var sides: [2]?Json = .{ null, null };
        const id = Binding.push(scope, "").id;
        for (match.arms) |arm| {
            if (arm.guard != null or arm.alternatives.len != 1 or arm.alternatives[0].len != 1)
                return error.UnsupportedRecord;
            const pattern = arm.alternatives[0][0];
            if (pattern.* != .constructor or pattern.constructor.path.len != 1 or pattern.constructor.args.len != 1)
                return error.UnsupportedRecord;
            const payload = pattern.constructor.args[0].pattern;
            if (payload.* != .ident) return error.UnsupportedRecord;
            const side = self.text(pattern.constructor.path[0]);
            const index: usize = if (equal(side, "Ok")) 0 else if (equal(side, "Err")) 1 else return error.UnsupportedRecord;
            const binding = Binding.push(scope, self.text(payload.ident.name));
            sides[index] = try self.expr(arm.body, &binding);
        }
        return self.object(.{ .matchSum = try self.object(.{
            .binder = nat(id),
            .onLeft = sides[0] orelse return error.UnsupportedRecord,
            .onRight = sides[1] orelse return error.UnsupportedRecord,
            .scrutinee = try self.expr(match.subjects[0], scope),
        }) });
    }

    fn annotated(self: Lower, value: *const ast.Expr, t: *const ast.TypeExpr, scope: ?*const Binding) Error!Json {
        if (t.* != .named or t.named.path.len != 1 or !equal(self.text(t.named.path[0]), "Result") or
            t.named.args.len != 2 or value.* != .call or value.call.args.len != 1 or value.call.callee.* != .upper_ident)
            return error.UnsupportedRecord;
        const side = self.text(value.call.callee.upper_ident);
        if (!equal(side, "Ok") and !equal(side, "Err")) return error.UnsupportedRecord;
        return self.object(.{ .inject = try self.object(.{
            .left = boolean(equal(side, "Ok")),
            .payload = try self.expr(value.call.args[0].value, scope),
            .variants = try self.array(&.{ try self.ty(t.named.args[0]), try self.ty(t.named.args[1]) }),
        }) });
    }

    fn expr(self: Lower, value: *const ast.Expr, scope: ?*const Binding) Error!Json {
        switch (value.*) {
            .int_lit => |span| {
                const byte = std.fmt.parseInt(u8, self.text(span), 10) catch return error.UnsupportedRecord;
                return if (self.recursive)
                    self.object(.{ .byte = try self.object(.{ .value = nat(byte) }) })
                else
                    self.object(.{ .int = try self.object(.{ .bits = nat(8), .signed = boolean(false), .val = nat(byte) }) });
            },
            .bool_lit => |lit| return self.object(.{ .bool = if (self.recursive)
                try self.object(.{ .value = boolean(lit.value) })
            else
                try self.object(.{ .b = boolean(lit.value) }) }),
            .ident => |name| {
                var current = scope;
                while (current) |binding| : (current = binding.parent) {
                    if (equal(binding.name, self.text(name)))
                        return self.variable(if (self.recursive) scope.?.id - binding.id else binding.id);
                }
                return error.UnsupportedRecord;
            },
            .block => |body| return self.block(body, scope),
            .lambda => |lambda_expr| if (!self.recursive) return self.lambda(lambda_expr.params, lambda_expr.body, scope),
            .tuple => |tuple| if (!self.recursive) return self.tupleValues(tuple.elems, scope),
            .field => |field| if (!self.recursive) {
                const part = self.text(field.name);
                if (!equal(part, "0") and !equal(part, "1")) return error.UnsupportedRecord;
                return self.projection(equal(part, "0"), try self.expr(field.target, scope));
            },
            .call => |invocation| return self.call(invocation.callee, invocation.args, scope),
            .if_expr => |branch| {
                const condition = try self.expr(branch.cond, scope);
                const yes = try self.block(branch.then_block, scope);
                const no = try self.expr(branch.else_branch orelse return error.UnsupportedRecord, scope);
                return if (self.recursive) self.object(.{ .branch = try self.object(.{ .condition = condition, .no = no, .yes = yes }) }) else self.object(.{ .matchTag = try self.object(.{ .onElse = no, .onMatch = yes, .scrutinee = condition, .tag = nat(1) }) });
            },
            .binary => |binary| if (self.recursive) {
                const operands = try self.object(.{ .left = try self.expr(binary.left, scope), .right = try self.expr(binary.right, scope) });
                return switch (binary.op) {
                    .eq => self.object(.{ .eq = operands }),
                    .sub_sat => self.object(.{ .subSat = operands }),
                    else => error.UnsupportedRecord,
                };
            },
            .case_expr => if (!self.recursive) return self.resultCase(value, scope),
            .cast => |cast| if (!self.recursive) return self.annotated(cast.expr, cast.ty, scope),
            else => {},
        }
        return error.UnsupportedRecord;
    }
};

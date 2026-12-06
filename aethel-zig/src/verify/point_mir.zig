const std = @import("std");
const ast = @import("../frontend/ast.zig");
const lexer = @import("../frontend/lexer.zig");
const parser = @import("../frontend/parser.zig");
const loader = @import("../frontend/module_loader.zig");
const package = @import("point_package.zig");

const Json = std.json.Value;
const Error = std.mem.Allocator.Error || error{ MissingEntryModule, UnsupportedProofSource };
const Local = struct { name: []const u8, bits: usize };
const Helper = struct {
    name: []const u8,
    bits: usize,
    parameters: []const Local,
    body: *const ast.Expr,
};
const Operand = struct { value: Json, bounds: []const Json = &.{} };

fn str(s: []const u8) Json {
    return .{ .string = s };
}

fn num(n: usize) Json {
    return .{ .integer = @intCast(n) };
}

fn bits(ty: *const ast.TypeExpr) Error!usize {
    if (ty.* != .primitive or ty.primitive.prim != .unsigned) return error.UnsupportedProofSource;
    const width = ty.primitive.prim.unsigned;
    return switch (width) {
        8, 16, 32 => width,
        else => error.UnsupportedProofSource,
    };
}

const Emitter = struct {
    allocator: std.mem.Allocator,
    source: []const u8,
    caller: []const u8,
    helpers: []const Helper = &.{},
    substitutions: ?[]const Operand = null,

    fn text(self: Emitter, span: ast.Span) []const u8 {
        return span.slice(self.source);
    }

    fn array(self: Emitter, items: []const Json) Error!Json {
        var list: std.array_list.Managed(Json) = .init(self.allocator);
        try list.appendSlice(items);
        return .{ .array = list };
    }

    fn node(self: Emitter, tag: []const u8, items: []const Json) Error!Json {
        var list: std.array_list.Managed(Json) = .init(self.allocator);
        try list.append(str(tag));
        try list.appendSlice(items);
        return .{ .array = list };
    }

    fn parameter(self: Emitter, local: Local) Error!Json {
        return self.node("parameter", &.{ str(local.name), num(local.bits) });
    }

    fn find(self: Emitter, locals: []const Local, name: ast.Span) ?usize {
        for (locals, 0..) |local, i| {
            if (std.mem.eql(u8, local.name, self.text(name))) return i;
        }
        return null;
    }

    fn helper(self: Emitter, callee: *const ast.Expr) Error!Helper {
        if (callee.* != .ident) return error.UnsupportedProofSource;
        for (self.helpers) |candidate| {
            if (std.mem.eql(u8, candidate.name, self.text(callee.ident))) return candidate;
        }
        return error.UnsupportedProofSource;
    }

    fn registerHelper(self: Emitter, decl: ast.Decl.Kind) Error!Helper {
        const f = decl.fn_decl;
        const width = try bits(f.ret orelse return error.UnsupportedProofSource);
        if (f.decreases != null) return error.UnsupportedProofSource;
        const params = try self.allocator.alloc(Local, f.params.len);
        for (f.params, params, 0..) |param, *local, i| {
            const param_width = try bits(param.ty orelse return error.UnsupportedProofSource);
            if (param_width != width or self.find(params[0..i], param.name) != null)
                return error.UnsupportedProofSource;
            local.* = .{ .name = self.text(param.name), .bits = param_width };
        }
        const body = if (f.body.stmts.len == 0) f.body.tail else if (f.body.stmts.len == 1 and f.body.tail == null and f.body.stmts[0] == .return_stmt)
            f.body.stmts[0].return_stmt.value
        else
            null;
        const e = body orelse return error.UnsupportedProofSource;
        var helper_emitter = self;
        helper_emitter.helpers = &.{};
        _ = try helper_emitter.operand(params, width, e);
        return .{ .name = self.text(f.name), .bits = width, .parameters = params, .body = e };
    }

    fn infer(self: Emitter, locals: []const Local, e: *const ast.Expr) Error!?usize {
        return switch (e.*) {
            .ident => |name| locals[self.find(locals, name) orelse return error.UnsupportedProofSource].bits,
            .int_lit => null,
            .call => |call| (try self.helper(call.callee)).bits,
            .binary => |bin| (try self.infer(locals, bin.left)) orelse try self.infer(locals, bin.right),
            else => error.UnsupportedProofSource,
        };
    }

    fn operand(self: Emitter, locals: []const Local, width: usize, e: *const ast.Expr) Error!Operand {
        switch (e.*) {
            .ident => |name| {
                const index = self.find(locals, name) orelse return error.UnsupportedProofSource;
                if (locals[index].bits != width) return error.UnsupportedProofSource;
                if (self.substitutions) |values| return values[index];
                return .{ .value = try self.node("local", &.{num(index)}) };
            },
            .int_lit => |span| {
                const n = std.fmt.parseInt(usize, self.text(span), 10) catch return error.UnsupportedProofSource;
                if (n >= @as(u64, 1) << @intCast(width)) return error.UnsupportedProofSource;
                return .{ .value = try self.node("constant", &.{num(n)}) };
            },
            .call => |call| {
                const f = try self.helper(call.callee);
                if (f.bits != width or call.args.len != f.parameters.len)
                    return error.UnsupportedProofSource;
                const actuals = try self.allocator.alloc(Operand, call.args.len);
                for (call.args, actuals) |arg, *actual| {
                    if (arg.label != null or (arg.value.* != .ident and arg.value.* != .int_lit))
                        return error.UnsupportedProofSource;
                    actual.* = try self.operand(locals, width, arg.value);
                }
                var inlined = self;
                inlined.helpers = &.{};
                inlined.substitutions = actuals;
                return inlined.operand(f.parameters, width, f.body);
            },
            .binary => |bin| {
                const tag = switch (bin.op) {
                    .add => "add",
                    .sub_sat => "subSat",
                    else => return error.UnsupportedProofSource,
                };
                const lhs = try self.operand(locals, width, bin.left);
                const rhs = try self.operand(locals, width, bin.right);
                const value = try self.node(tag, &.{ lhs.value, rhs.value });
                var bounds: std.ArrayList(Json) = .empty;
                if (bin.op == .add) {
                    const max = try self.node("constant", &.{num(@as(usize, 1) << @intCast(width))});
                    try bounds.append(self.allocator, try self.node("lt", &.{ value, max }));
                }
                try bounds.appendSlice(self.allocator, lhs.bounds);
                try bounds.appendSlice(self.allocator, rhs.bounds);
                return .{ .value = value, .bounds = try bounds.toOwnedSlice(self.allocator) };
            },
            else => return error.UnsupportedProofSource,
        }
    }

    fn withBounds(self: Emitter, op: Operand, next: Json) Error!Json {
        return if (op.bounds.len == 0) next else self.node("bounds", &.{ try self.array(op.bounds), next });
    }

    fn block(self: Emitter, locals: []const Local, result: usize, statements: []const ast.Stmt, tail: ?*const ast.Expr) Error!Json {
        if (statements.len == 0) {
            const value = try self.operand(locals, result, tail orelse return error.UnsupportedProofSource);
            return self.withBounds(value, try self.node("return", &.{value.value}));
        }
        const rest = statements[1..];
        switch (statements[0]) {
            .return_stmt => |ret| {
                if (rest.len != 0 or tail != null) return error.UnsupportedProofSource;
                return self.block(locals, result, &.{}, ret.value);
            },
            .let_stmt => |let| {
                if (let.mutable or let.pattern.* != .ident) return error.UnsupportedProofSource;
                const name = let.pattern.ident.name;
                if (self.find(locals, name) != null) return error.UnsupportedProofSource;
                const width = if (let.ty) |ty| try bits(ty) else (try self.infer(locals, let.value)) orelse 32;
                const value = try self.operand(locals, width, let.value);
                const next_locals = try self.allocator.alloc(Local, locals.len + 1);
                @memcpy(next_locals[0..locals.len], locals);
                next_locals[locals.len] = .{ .name = self.text(name), .bits = width };
                const next = try self.block(next_locals, result, rest, tail);
                return self.withBounds(value, try self.node("bind", &.{ num(locals.len), value.value, next }));
            },
            .proof_stmt => |proof| {
                const next = try self.block(locals, result, rest, tail);
                switch (proof.body) {
                    .assertion => {
                        const local_nodes = try self.allocator.alloc(Json, locals.len);
                        for (locals, local_nodes) |local, *entry| entry.* = try self.parameter(local);
                        const clause_source = try self.allocator.dupeSentinel(u8, self.text(proof.span), 0);
                        const tokens = try lexer.Lexer.tokenizeAll(self.allocator, clause_source);
                        var clause_tokens: std.ArrayList(Json) = .empty;
                        var inside = false;
                        for (tokens) |token| {
                            if (token.tag == .r_brace) break;
                            if (inside) switch (token.tag) {
                                .doc_comment, .module_doc_comment => {},
                                else => try clause_tokens.append(self.allocator, str(ast.Span.fromLoc(token.loc).slice(clause_source))),
                            };
                            if (token.tag == .l_brace) inside = true;
                        }
                        return self.node("assert", &.{ try self.array(local_nodes), try self.array(clause_tokens.items), next });
                    },
                    .application => |app| {
                        if (app.path.len == 0) return error.UnsupportedProofSource;
                        var qualifier: std.ArrayList(u8) = .empty;
                        for (app.path[0 .. app.path.len - 1], 0..) |part, i| {
                            if (i != 0) try qualifier.append(self.allocator, '.');
                            try qualifier.appendSlice(self.allocator, self.text(part));
                        }
                        const args = try self.allocator.alloc(Json, app.args.len);
                        for (app.args, args) |arg, *entry| {
                            const width = (try self.infer(locals, arg)) orelse 32;
                            const value = try self.operand(locals, width, arg);
                            entry.* = try self.node("argument", &.{value.value});
                        }
                        return self.node("apply", &.{ str(self.caller), if (qualifier.items.len == 0) .null else str(qualifier.items), str(self.text(app.path[app.path.len - 1])), try self.array(args), next });
                    },
                }
            },
            else => return error.UnsupportedProofSource,
        }
    }
};

pub fn encode(allocator: std.mem.Allocator, loaded: *const loader.LoadedProgram) Error![]const u8 {
    const snapshot_bytes = try package.encodeSnapshot(allocator, loaded.slices, loaded.entry_module_id);
    const snapshot = std.json.parseFromSlice(Json, allocator, snapshot_bytes, .{ .allocate = .alloc_always }) catch return error.UnsupportedProofSource;
    const entry = for (loaded.slices) |slice| {
        if (slice.module_id == loaded.entry_module_id) break slice;
    } else return error.MissingEntryModule;
    var tree = try parser.parse(allocator, entry.source);
    defer tree.deinit();
    if (tree.hasErrors()) return error.UnsupportedProofSource;
    var emitter: Emitter = .{ .allocator = allocator, .source = entry.source, .caller = entry.module_key };
    var result: ?[]const u8 = null;
    var helpers: std.ArrayList(Helper) = .empty;
    for (tree.module.decls, 0..) |decl, i| {
        if (decl.kind == .import_decl) continue;
        if (decl.kind != .fn_decl or result != null) return error.UnsupportedProofSource;
        if (i + 1 < tree.module.decls.len) {
            try helpers.append(allocator, try emitter.registerHelper(decl.kind));
            continue;
        }
        emitter.helpers = helpers.items;
        const fn_decl = decl.kind.fn_decl;
        const width = try bits(fn_decl.ret orelse return error.UnsupportedProofSource);
        const locals = try allocator.alloc(Local, fn_decl.params.len);
        const params = try allocator.alloc(Json, locals.len);
        for (fn_decl.params, locals, params) |param, *local, *node| {
            local.* = .{ .name = emitter.text(param.name), .bits = try bits(param.ty orelse return error.UnsupportedProofSource) };
            node.* = try emitter.parameter(local.*);
        }
        result = try std.json.Stringify.valueAlloc(allocator, .{
            .flow = try emitter.block(locals, width, fn_decl.body.stmts, fn_decl.body.tail),
            .format = "aethel-point-mir",
            .function = emitter.text(fn_decl.name),
            .parameters = try emitter.array(params),
            .resultWidth = width,
            .source = snapshot.value,
            .version = @as(usize, 2),
        }, .{});
    }
    return result orelse error.UnsupportedProofSource;
}

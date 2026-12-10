const std = @import("std");
const ast = @import("../frontend/ast.zig");
const lexer = @import("../frontend/lexer.zig");
const parser = @import("../frontend/parser.zig");
const loader = @import("../frontend/module_loader.zig");
const package = @import("point_package.zig");

const Json = std.json.Value;
const Error = std.mem.Allocator.Error || error{ MissingEntryModule, UnsupportedProofSource, CollectionProofSource };
const Local = struct { name: []const u8, bits: usize, slot: usize, entry_slot: usize = 0, mutable: bool, record_type: ?[]const u8 = null };
const RecordType = struct { name: []const u8, fields: []const Local };
const Helper = struct {
    name: []const u8,
    bits: usize,
    parameters: []const Local,
    body: *const ast.Expr,
};
const Operand = struct { value: Json, bounds: []const Json = &.{} };
const Pred = struct { prop: Json, bounds: []const Json = &.{} };
const VerifiedSig = struct {
    name: []const u8,
    param_bits: []const usize,
    result_bits: usize,
    measure: ?Json = null,
};
const CallStep = struct {
    slot: usize,
    callee: []const u8,
    args: []const Json,
    obls: []const Json,
    dec_obl: ?Json,
};
const LiftedOut = struct { op: Operand, next_slot: usize, calls: []const CallStep = &.{} };
const BlockOut = struct { flow: Json, locals: []const Local, next_slot: usize };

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
    sigs: []const VerifiedSig = &.{},
    self_arity: usize = 0,
    records: []const RecordType = &.{},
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

    fn toParameters(self: Emitter, locals: []const Local, next_slot: usize) Error!Json {
        const list = try self.allocator.alloc(Json, next_slot);
        for (0..next_slot) |s| {
            var found: ?Local = null;
            for (locals) |loc| {
                if (loc.slot == s) {
                    found = loc;
                    break;
                }
            }
            if (found) |loc| {
                list[s] = try self.parameter(loc);
            } else {
                var old_loc: ?Local = null;
                for (locals) |loc| {
                    if (loc.entry_slot == s and loc.slot != s) {
                        old_loc = loc;
                        break;
                    }
                }
                if (old_loc) |ol| {
                    const old_name = try std.fmt.allocPrint(self.allocator, "__old_{s}", .{ol.name});
                    list[s] = try self.node("parameter", &.{ str(old_name), num(ol.bits) });
                } else {
                    const tmp_name = try std.fmt.allocPrint(self.allocator, "_tmp_{d}", .{s});
                    list[s] = try self.node("parameter", &.{ str(tmp_name), num(32) });
                }
            }
        }
        return self.array(list);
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
            local.* = .{ .name = self.text(param.name), .bits = param_width, .slot = i, .mutable = false };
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

    fn findSig(self: Emitter, name: []const u8) ?VerifiedSig {
        for (self.sigs) |sig| {
            if (std.mem.eql(u8, sig.name, name)) return sig;
        }
        return null;
    }

    fn substituteCallExpr(self: Emitter, args: []const Json, e: Json) Error!Json {
        const items = e.array.items;
        const tag = items[0].string;
        if (std.mem.eql(u8, tag, "local")) {
            const idx: usize = @intCast(items[1].integer);
            return if (idx < args.len) args[idx] else self.node("constant", &.{num(0)});
        }
        if (std.mem.eql(u8, tag, "constant")) return e;
        if (std.mem.eql(u8, tag, "mulConst")) {
            return self.node("mulConst", &.{ items[1], try self.substituteCallExpr(args, items[2]) });
        }
        return self.node(tag, &.{
            try self.substituteCallExpr(args, items[1]),
            try self.substituteCallExpr(args, items[2]),
        });
    }

    fn wrapCalls(self: Emitter, calls: []const CallStep, next_flow: Json) Error!Json {
        var flow = next_flow;
        var i = calls.len;
        while (i > 0) {
            i -= 1;
            const c = calls[i];
            var call_node = try self.node("call", &.{ num(c.slot), str(c.callee), try self.array(c.args), flow });
            if (c.dec_obl) |dob| {
                call_node = try self.node("bounds", &.{ try self.array(&.{dob}), call_node });
            }
            flow = try self.withBoundsSlice(c.obls, call_node);
        }
        return flow;
    }

    fn operandLifted(self: Emitter, locals: []const Local, width: usize, next_slot: usize, e: *const ast.Expr) Error!LiftedOut {
        if (e.* == .call and e.call.callee.* == .ident) {
            const cname = self.text(e.call.callee.ident);
            if (self.findSig(cname)) |sig| {
                if (e.call.args.len != sig.param_bits.len) return error.UnsupportedProofSource;
                if (sig.result_bits != width) return error.UnsupportedProofSource;
                var cur_slot = next_slot;
                var arg_exprs: std.ArrayList(Json) = .empty;
                var all_calls: std.ArrayList(CallStep) = .empty;
                var arg_obls: std.ArrayList(Json) = .empty;
                for (e.call.args, sig.param_bits) |arg, pbits| {
                    if (arg.label != null) return error.UnsupportedProofSource;
                    const sub = try self.operandLifted(locals, pbits, cur_slot, arg.value);
                    cur_slot = sub.next_slot;
                    try all_calls.appendSlice(self.allocator, sub.calls);
                    try arg_exprs.append(self.allocator, sub.op.value);
                    try arg_obls.appendSlice(self.allocator, sub.op.bounds);
                }
                const call_slot = cur_slot;
                const dec_obl: ?Json = if (sig.measure) |m|
                    try self.node("lt", &.{ try self.substituteCallExpr(arg_exprs.items, m), try self.node("local", &.{num(self.self_arity + 1)}) })
                else
                    null;
                try all_calls.append(self.allocator, .{
                    .slot = call_slot,
                    .callee = cname,
                    .args = try arg_exprs.toOwnedSlice(self.allocator),
                    .obls = try arg_obls.toOwnedSlice(self.allocator),
                    .dec_obl = dec_obl,
                });
                return .{
                    .op = .{ .value = try self.node("local", &.{num(call_slot)}) },
                    .next_slot = call_slot + 1,
                    .calls = try all_calls.toOwnedSlice(self.allocator),
                };
            }
        }
        return .{ .op = try self.operand(locals, width, e), .next_slot = next_slot };
    }

    fn findStr(locals: []const Local, name: []const u8) ?usize {
        for (locals, 0..) |local, i| {
            if (std.mem.eql(u8, local.name, name)) return i;
        }
        return null;
    }

    fn findRecord(self: Emitter, name: []const u8) ?RecordType {
        for (self.records) |rec| {
            if (std.mem.eql(u8, rec.name, name)) return rec;
        }
        return null;
    }

    fn infer(self: Emitter, locals: []const Local, e: *const ast.Expr) Error!?usize {
        return switch (e.*) {
            .ident => |name| locals[self.find(locals, name) orelse return error.UnsupportedProofSource].bits,
            .field => |fld| blk: {
                if (fld.target.* != .ident) return error.UnsupportedProofSource;
                const full = try std.fmt.allocPrint(self.allocator, "{s}.{s}", .{ self.text(fld.target.ident), self.text(fld.name) });
                const idx = findStr(locals, full) orelse return error.UnsupportedProofSource;
                break :blk locals[idx].bits;
            },
            .int_lit => null,
            .call => |call| blk: {
                if (call.callee.* == .ident) {
                    const cname = self.text(call.callee.ident);
                    if (std.mem.eql(u8, cname, "old")) {
                        if (call.args.len != 1) return error.UnsupportedProofSource;
                        break :blk try self.infer(locals, call.args[0].value);
                    }
                    if (std.mem.eql(u8, cname, "min") or std.mem.eql(u8, cname, "max")) {
                        if (call.args.len != 2) return error.UnsupportedProofSource;
                        break :blk (try self.infer(locals, call.args[0].value)) orelse try self.infer(locals, call.args[1].value);
                    }
                    if (self.findSig(cname)) |sig| {
                        break :blk sig.result_bits;
                    }
                }
                break :blk (try self.helper(call.callee)).bits;
            },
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
                return .{ .value = try self.node("local", &.{num(locals[index].slot)}) };
            },
            .field => |fld| {
                if (fld.target.* != .ident) return error.UnsupportedProofSource;
                const full = try std.fmt.allocPrint(self.allocator, "{s}.{s}", .{ self.text(fld.target.ident), self.text(fld.name) });
                const index = findStr(locals, full) orelse return error.UnsupportedProofSource;
                if (locals[index].bits != width) return error.UnsupportedProofSource;
                return .{ .value = try self.node("local", &.{num(locals[index].slot)}) };
            },
            .int_lit => |span| {
                const n = std.fmt.parseInt(usize, self.text(span), 10) catch return error.UnsupportedProofSource;
                if (n >= @as(u64, 1) << @intCast(width)) return error.UnsupportedProofSource;
                return .{ .value = try self.node("constant", &.{num(n)}) };
            },
            .call => |call| {
                if (call.callee.* == .ident) {
                    const cname = self.text(call.callee.ident);
                    if (std.mem.eql(u8, cname, "old")) {
                        if (call.args.len != 1 or call.args[0].label != null) return error.UnsupportedProofSource;
                        const arg = call.args[0].value;
                        const index = switch (arg.*) {
                            .ident => |n| self.find(locals, n) orelse return error.UnsupportedProofSource,
                            .field => |fld| blk: {
                                if (fld.target.* != .ident) return error.UnsupportedProofSource;
                                const full = try std.fmt.allocPrint(self.allocator, "{s}.{s}", .{ self.text(fld.target.ident), self.text(fld.name) });
                                break :blk findStr(locals, full) orelse return error.UnsupportedProofSource;
                            },
                            else => return error.UnsupportedProofSource,
                        };
                        if (locals[index].bits != width) return error.UnsupportedProofSource;
                        return .{ .value = try self.node("local", &.{num(locals[index].entry_slot)}) };
                    }
                    if (std.mem.eql(u8, cname, "min") or std.mem.eql(u8, cname, "max")) {
                        if (call.args.len != 2 or call.args[0].label != null or call.args[1].label != null)
                            return error.UnsupportedProofSource;
                        const lhs = try self.operand(locals, width, call.args[0].value);
                        const rhs = try self.operand(locals, width, call.args[1].value);
                        var bounds: std.ArrayList(Json) = .empty;
                        try bounds.appendSlice(self.allocator, lhs.bounds);
                        try bounds.appendSlice(self.allocator, rhs.bounds);
                        return .{
                            .value = try self.node(cname, &.{ lhs.value, rhs.value }),
                            .bounds = try bounds.toOwnedSlice(self.allocator),
                        };
                    }
                }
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
                const lhs = try self.operand(locals, width, bin.left);
                const rhs = try self.operand(locals, width, bin.right);
                var bounds: std.ArrayList(Json) = .empty;
                const value = switch (bin.op) {
                    .add => blk: {
                        const v = try self.node("add", &.{ lhs.value, rhs.value });
                        const max_val = try self.node("constant", &.{num(@as(usize, 1) << @intCast(width))});
                        try bounds.append(self.allocator, try self.node("lt", &.{ v, max_val }));
                        break :blk v;
                    },
                    .add_sat => blk: {
                        const sum_val = try self.node("add", &.{ lhs.value, rhs.value });
                        const max_val = try self.node("constant", &.{num((@as(usize, 1) << @intCast(width)) - 1)});
                        break :blk try self.node("min", &.{ sum_val, max_val });
                    },
                    .sub => blk: {
                        try bounds.append(self.allocator, try self.node("le", &.{ rhs.value, lhs.value }));
                        break :blk try self.node("subSat", &.{ lhs.value, rhs.value });
                    },
                    .sub_sat => try self.node("subSat", &.{ lhs.value, rhs.value }),
                    else => return error.UnsupportedProofSource,
                };
                try bounds.appendSlice(self.allocator, lhs.bounds);
                try bounds.appendSlice(self.allocator, rhs.bounds);
                return .{ .value = value, .bounds = try bounds.toOwnedSlice(self.allocator) };
            },
            else => return error.UnsupportedProofSource,
        }
    }

    fn predicate(self: Emitter, locals: []const Local, e: *const ast.Expr) Error!Pred {
        switch (e.*) {
            .bool_lit => |b| return .{ .prop = try self.node(if (b.value) "true" else "false", &.{}) },
            .unary => |u| {
                if (u.op != .not) return error.UnsupportedProofSource;
                const inner = try self.predicate(locals, u.operand);
                return .{ .prop = try self.node("not", &.{inner.prop}), .bounds = inner.bounds };
            },
            .binary => |bin| switch (bin.op) {
                .and_op, .or_op => {
                    const l = try self.predicate(locals, bin.left);
                    const r = try self.predicate(locals, bin.right);
                    var bounds: std.ArrayList(Json) = .empty;
                    try bounds.appendSlice(self.allocator, l.bounds);
                    try bounds.appendSlice(self.allocator, r.bounds);
                    const tag = if (bin.op == .and_op) "and" else "or";
                    return .{
                        .prop = try self.node(tag, &.{ l.prop, r.prop }),
                        .bounds = try bounds.toOwnedSlice(self.allocator),
                    };
                },
                .eq, .ne, .lt, .le, .gt, .ge => {
                    const width = (try self.infer(locals, bin.left)) orelse (try self.infer(locals, bin.right)) orelse 32;
                    const l = try self.operand(locals, width, bin.left);
                    const r = try self.operand(locals, width, bin.right);
                    var bounds: std.ArrayList(Json) = .empty;
                    try bounds.appendSlice(self.allocator, l.bounds);
                    try bounds.appendSlice(self.allocator, r.bounds);
                    const p = switch (bin.op) {
                        .eq => try self.node("eq", &.{ l.value, r.value }),
                        .ne => try self.node("ne", &.{ l.value, r.value }),
                        .lt => try self.node("lt", &.{ l.value, r.value }),
                        .le => try self.node("le", &.{ l.value, r.value }),
                        .gt => try self.node("lt", &.{ r.value, l.value }),
                        .ge => try self.node("le", &.{ r.value, l.value }),
                        else => unreachable,
                    };
                    return .{ .prop = p, .bounds = try bounds.toOwnedSlice(self.allocator) };
                },
                else => return error.UnsupportedProofSource,
            },
            else => return error.UnsupportedProofSource,
        }
    }

    fn withBoundsSlice(self: Emitter, bounds: []const Json, next: Json) Error!Json {
        return if (bounds.len == 0) next else self.node("bounds", &.{ try self.array(bounds), next });
    }

    fn withBounds(self: Emitter, op: Operand, next: Json) Error!Json {
        return self.withBoundsSlice(op.bounds, next);
    }

    fn hasCont(flow: Json) bool {
        const arr = flow.array.items;
        const tag = arr[0].string;
        if (std.mem.eql(u8, tag, "cont")) return true;
        if (std.mem.eql(u8, tag, "return") or std.mem.eql(u8, tag, "unreachable")) return false;
        if (std.mem.eql(u8, tag, "bind")) return hasCont(arr[3]);
        if (std.mem.eql(u8, tag, "call")) return hasCont(arr[4]);
        if (std.mem.eql(u8, tag, "bounds")) return hasCont(arr[2]);
        if (std.mem.eql(u8, tag, "assert")) return hasCont(arr[3]);
        if (std.mem.eql(u8, tag, "apply")) return hasCont(arr[5]);
        if (std.mem.eql(u8, tag, "branch")) return hasCont(arr[2]) or hasCont(arr[3]);
        if (std.mem.eql(u8, tag, "ifJoin")) return (hasCont(arr[2]) or hasCont(arr[3])) and hasCont(arr[4]);
        if (std.mem.eql(u8, tag, "while")) return hasCont(arr[6]);
        if (std.mem.eql(u8, tag, "for")) return hasCont(arr[7]);
        return false;
    }

    fn appendCont(self: Emitter, flow: Json, suffix: Json) Error!Json {
        const arr = flow.array.items;
        const tag = arr[0].string;
        if (std.mem.eql(u8, tag, "cont")) return suffix;
        if (std.mem.eql(u8, tag, "return") or std.mem.eql(u8, tag, "unreachable")) return flow;
        if (std.mem.eql(u8, tag, "bind"))
            return self.node("bind", &.{ arr[1], arr[2], try self.appendCont(arr[3], suffix) });
        if (std.mem.eql(u8, tag, "call"))
            return self.node("call", &.{ arr[1], arr[2], arr[3], try self.appendCont(arr[4], suffix) });
        if (std.mem.eql(u8, tag, "bounds"))
            return self.node("bounds", &.{ arr[1], try self.appendCont(arr[2], suffix) });
        if (std.mem.eql(u8, tag, "assert"))
            return self.node("assert", &.{ arr[1], arr[2], try self.appendCont(arr[3], suffix) });
        if (std.mem.eql(u8, tag, "apply"))
            return self.node("apply", &.{ arr[1], arr[2], arr[3], arr[4], try self.appendCont(arr[5], suffix) });
        if (std.mem.eql(u8, tag, "branch"))
            return self.node("branch", &.{ arr[1], try self.appendCont(arr[2], suffix), try self.appendCont(arr[3], suffix) });
        if (std.mem.eql(u8, tag, "ifJoin"))
            return self.node("ifJoin", &.{ arr[1], arr[2], arr[3], try self.appendCont(arr[4], suffix) });
        if (std.mem.eql(u8, tag, "while"))
            return self.node("while", &.{ arr[1], arr[2], arr[3], arr[4], arr[5], try self.appendCont(arr[6], suffix) });
        if (std.mem.eql(u8, tag, "for"))
            return self.node("for", &.{ arr[1], arr[2], arr[3], arr[4], arr[5], arr[6], try self.appendCont(arr[7], suffix) });
        return flow;
    }

    fn mergeMutables(
        self: Emitter,
        base: []const Local,
        yes_locals: []const Local,
        no_locals: []const Local,
        next_slot: usize,
        yes_flow: Json,
        no_flow: Json,
    ) Error!struct { yf: Json, nf: Json, locals: []const Local, next_slot: usize } {
        var yf = yes_flow;
        var nf = no_flow;
        var slot = next_slot;
        const merged = try self.allocator.alloc(Local, base.len);
        for (base, merged) |b, *out| {
            if (!b.mutable) {
                out.* = b;
                continue;
            }
            const y_slot = for (yes_locals) |yl| {
                if (std.mem.eql(u8, yl.name, b.name)) break yl.slot;
            } else b.slot;
            const n_slot = for (no_locals) |nl| {
                if (std.mem.eql(u8, nl.name, b.name)) break nl.slot;
            } else b.slot;
            if (y_slot == b.slot and n_slot == b.slot) {
                out.* = b;
            } else {
                const cont = try self.node("cont", &.{});
                yf = try self.appendCont(yf, try self.node("bind", &.{ num(slot), try self.node("local", &.{num(y_slot)}), cont }));
                nf = try self.appendCont(nf, try self.node("bind", &.{ num(slot), try self.node("local", &.{num(n_slot)}), cont }));
                out.* = .{ .name = b.name, .bits = b.bits, .slot = slot, .mutable = true };
                slot += 1;
            }
        }
        return .{ .yf = yf, .nf = nf, .locals = merged, .next_slot = slot };
    }

    fn ifExpr(
        self: Emitter,
        locals: []const Local,
        next_slot: usize,
        result: usize,
        ie: anytype,
        rest_stmts: []const ast.Stmt,
        rest_tail: ?*const ast.Expr,
    ) Error!BlockOut {
        const cond = try self.predicate(locals, ie.cond);
        const yes_out = try self.block(locals, next_slot, result, ie.then_block.stmts, ie.then_block.tail);
        const has_after = rest_stmts.len != 0 or rest_tail != null;
        var no_out: BlockOut = undefined;
        if (ie.else_branch) |eb| {
            switch (eb.*) {
                .block => |blk| no_out = try self.block(locals, yes_out.next_slot, result, blk.stmts, blk.tail),
                .if_expr => |nested| {
                    no_out = try self.ifExpr(locals, yes_out.next_slot, result, nested, &.{}, null);
                },
                else => return error.UnsupportedProofSource,
            }
        } else {
            if (!has_after) return error.UnsupportedProofSource;
            no_out = .{ .flow = try self.node("cont", &.{}), .locals = locals, .next_slot = yes_out.next_slot };
        }
        if (!has_after) {
            return .{
                .flow = try self.withBoundsSlice(cond.bounds, try self.node("branch", &.{ cond.prop, yes_out.flow, no_out.flow })),
                .locals = locals,
                .next_slot = no_out.next_slot,
            };
        }
        const y_cont = hasCont(yes_out.flow);
        const n_cont = hasCont(no_out.flow);
        if (y_cont and n_cont) {
            const m = try self.mergeMutables(locals, yes_out.locals, no_out.locals, no_out.next_slot, yes_out.flow, no_out.flow);
            const after = try self.block(m.locals, m.next_slot, result, rest_stmts, rest_tail);
            return .{
                .flow = try self.withBoundsSlice(cond.bounds, try self.node("ifJoin", &.{ cond.prop, m.yf, m.nf, after.flow })),
                .locals = after.locals,
                .next_slot = after.next_slot,
            };
        } else if (y_cont) {
            const after = try self.block(yes_out.locals, no_out.next_slot, result, rest_stmts, rest_tail);
            return .{
                .flow = try self.withBoundsSlice(cond.bounds, try self.node("ifJoin", &.{ cond.prop, yes_out.flow, no_out.flow, after.flow })),
                .locals = after.locals,
                .next_slot = after.next_slot,
            };
        } else if (n_cont) {
            const after = try self.block(no_out.locals, no_out.next_slot, result, rest_stmts, rest_tail);
            return .{
                .flow = try self.withBoundsSlice(cond.bounds, try self.node("ifJoin", &.{ cond.prop, yes_out.flow, no_out.flow, after.flow })),
                .locals = after.locals,
                .next_slot = after.next_slot,
            };
        } else {
            return .{
                .flow = try self.withBoundsSlice(cond.bounds, try self.node("branch", &.{ cond.prop, yes_out.flow, no_out.flow })),
                .locals = locals,
                .next_slot = no_out.next_slot,
            };
        }
    }

    fn block(self: Emitter, locals: []const Local, next_slot: usize, result: usize, statements: []const ast.Stmt, tail: ?*const ast.Expr) Error!BlockOut {
        if (statements.len == 0) {
            if (tail) |t| {
                if (t.* == .if_expr) {
                    return self.ifExpr(locals, next_slot, result, t.if_expr, &.{}, null);
                }
                const lifted = try self.operandLifted(locals, result, next_slot, t);
                return .{
                    .flow = try self.wrapCalls(lifted.calls, try self.withBounds(lifted.op, try self.node("return", &.{lifted.op.value}))),
                    .locals = locals,
                    .next_slot = next_slot,
                };
            }
            return .{ .flow = try self.node("cont", &.{}), .locals = locals, .next_slot = next_slot };
        }
        const rest = statements[1..];
        switch (statements[0]) {
            .return_stmt => |ret| {
                if (rest.len != 0 or tail != null) return error.UnsupportedProofSource;
                const lifted = try self.operandLifted(locals, result, next_slot, ret.value orelse return error.UnsupportedProofSource);
                return .{
                    .flow = try self.wrapCalls(lifted.calls, try self.withBounds(lifted.op, try self.node("return", &.{lifted.op.value}))),
                    .locals = locals,
                    .next_slot = next_slot,
                };
            },
            .while_stmt => |ws| {
                const cond = try self.predicate(locals, ws.cond);
                var invs: std.ArrayList(Json) = .empty;
                for (ws.invariants) |inv| {
                    const inv_expr = switch (inv) { .always => |a| a.expr, .expr => |e| e.expr, else => return error.UnsupportedProofSource };
                    const p = try self.predicate(locals, inv_expr);
                    try invs.append(self.allocator, p.prop);
                }
                const dec = ws.decreases orelse return error.UnsupportedProofSource;
                const dec_width = (try self.infer(locals, dec)) orelse 32;
                const meas = try self.operand(locals, dec_width, dec);
                const body_out = try self.block(locals, next_slot, result, ws.body.stmts, ws.body.tail);
                var upds: std.ArrayList(Json) = .empty;
                for (locals) |b| {
                    if (!b.mutable) continue;
                    const post_slot = for (body_out.locals) |pl| {
                        if (std.mem.eql(u8, pl.name, b.name)) break pl.slot;
                    } else b.slot;
                    if (post_slot != b.slot) {
                        try upds.append(self.allocator, try self.array(&.{ num(b.slot), try self.node("local", &.{num(post_slot)}) }));
                    }
                }
                const after = try self.block(locals, body_out.next_slot, result, rest, tail);
                const loop_node = try self.node("while", &.{
                    cond.prop,
                    try self.array(invs.items),
                    meas.value,
                    body_out.flow,
                    try self.array(upds.items),
                    after.flow,
                });
                return .{
                    .flow = try self.withBoundsSlice(cond.bounds, loop_node),
                    .locals = after.locals,
                    .next_slot = after.next_slot,
                };
            },
            .for_stmt => |fs| {
                if (fs.pattern.* != .ident) return error.UnsupportedProofSource;
                if (fs.iter.* != .binary or fs.iter.binary.op != .range) return error.UnsupportedProofSource;
                const idx_name = fs.pattern.ident.name;
                const range_width = (try self.infer(locals, fs.iter.binary.left)) orelse (try self.infer(locals, fs.iter.binary.right)) orelse 32;
                const lo_op = try self.operand(locals, range_width, fs.iter.binary.left);
                const hi_op = try self.operand(locals, range_width, fs.iter.binary.right);
                const idx_slot = next_slot;
                var body_locals_in: std.ArrayList(Local) = .empty;
                try body_locals_in.appendSlice(self.allocator, locals);
                try body_locals_in.append(self.allocator, .{
                    .name = self.text(idx_name),
                    .bits = range_width,
                    .slot = idx_slot,
                    .entry_slot = idx_slot,
                    .mutable = false,
                });
                var invs: std.ArrayList(Json) = .empty;
                for (fs.invariants) |inv| {
                    const inv_expr = switch (inv) { .always => |a| a.expr, .expr => |e| e.expr, else => return error.UnsupportedProofSource };
                    const p = try self.predicate(body_locals_in.items, inv_expr);
                    try invs.append(self.allocator, p.prop);
                }
                const body_out = try self.block(body_locals_in.items, next_slot + 1, result, fs.body.stmts, fs.body.tail);
                var upds: std.ArrayList(Json) = .empty;
                for (locals) |b| {
                    if (!b.mutable) continue;
                    const post_slot = for (body_out.locals) |pl| {
                        if (std.mem.eql(u8, pl.name, b.name)) break pl.slot;
                    } else b.slot;
                    if (post_slot != b.slot) {
                        try upds.append(self.allocator, try self.array(&.{ num(b.slot), try self.node("local", &.{num(post_slot)}) }));
                    }
                }
                const after = try self.block(locals, body_out.next_slot, result, rest, tail);
                var bounds: std.ArrayList(Json) = .empty;
                try bounds.appendSlice(self.allocator, lo_op.bounds);
                try bounds.appendSlice(self.allocator, hi_op.bounds);
                const loop_node = try self.node("for", &.{
                    num(idx_slot),
                    lo_op.value,
                    hi_op.value,
                    try self.array(invs.items),
                    body_out.flow,
                    try self.array(upds.items),
                    after.flow,
                });
                return .{
                    .flow = try self.withBoundsSlice(bounds.items, loop_node),
                    .locals = after.locals,
                    .next_slot = after.next_slot,
                };
            },
            .let_stmt => |let| {
                if (let.pattern.* != .ident) return error.UnsupportedProofSource;
                const name = let.pattern.ident.name;
                if (self.find(locals, name) != null) return error.UnsupportedProofSource;
                if (let.ty == null and let.value.* == .record_lit) {
                    const rl = let.value.record_lit;
                    if (rl.path.len != 1) return error.UnsupportedProofSource;
                    const rec_ty = self.findRecord(self.text(rl.path[0])) orelse return error.UnsupportedProofSource;
                    var cur_locals: std.ArrayList(Local) = .empty;
                    try cur_locals.appendSlice(self.allocator, locals);
                    var cur_slot = next_slot;
                    const Step = struct { slot: usize, val: Operand };
                    var steps: std.ArrayList(Step) = .empty;
                    for (rec_ty.fields) |field| {
                        const field_val = for (rl.fields) |finit| {
                            if (std.mem.eql(u8, self.text(finit.name), field.name)) break finit.value orelse return error.UnsupportedProofSource;
                        } else return error.UnsupportedProofSource;
                        const val = try self.operand(cur_locals.items, field.bits, field_val);
                        const full_name = try std.fmt.allocPrint(self.allocator, "{s}.{s}", .{ self.text(name), field.name });
                        try cur_locals.append(self.allocator, .{
                            .name = full_name,
                            .bits = field.bits,
                            .slot = cur_slot,
                            .entry_slot = cur_slot,
                            .mutable = let.mutable,
                            .record_type = rec_ty.name,
                        });
                        try steps.append(self.allocator, .{ .slot = cur_slot, .val = val });
                        cur_slot += 1;
                    }
                    const after = try self.block(cur_locals.items, cur_slot, result, rest, tail);
                    var flow = after.flow;
                    var i = steps.items.len;
                    while (i > 0) {
                        i -= 1;
                        const st = steps.items[i];
                        flow = try self.withBounds(st.val, try self.node("bind", &.{ num(st.slot), st.val.value, flow }));
                    }
                    return .{ .flow = flow, .locals = after.locals, .next_slot = after.next_slot };
                }
                const width = if (let.ty) |ty| try bits(ty) else (try self.infer(locals, let.value)) orelse 32;
                const lifted = try self.operandLifted(locals, width, next_slot, let.value);
                const slot = lifted.next_slot;
                const next_locals = try self.allocator.alloc(Local, locals.len + 1);
                @memcpy(next_locals[0..locals.len], locals);
                next_locals[locals.len] = .{ .name = self.text(name), .bits = width, .slot = slot, .entry_slot = slot, .mutable = let.mutable };
                const after = try self.block(next_locals, lifted.next_slot + 1, result, rest, tail);
                return .{
                    .flow = try self.wrapCalls(lifted.calls, try self.withBounds(lifted.op, try self.node("bind", &.{ num(slot), lifted.op.value, after.flow }))),
                    .locals = after.locals,
                    .next_slot = after.next_slot,
                };
            },
            .assign_stmt => |asg| {
                if (asg.op != .assign) return error.UnsupportedProofSource;
                const idx = switch (asg.target.*) {
                    .ident => |id| self.find(locals, id) orelse return error.UnsupportedProofSource,
                    .field => |fld| blk: {
                        if (fld.target.* != .ident) return error.UnsupportedProofSource;
                        const full = try std.fmt.allocPrint(self.allocator, "{s}.{s}", .{ self.text(fld.target.ident), self.text(fld.name) });
                        break :blk findStr(locals, full) orelse return error.UnsupportedProofSource;
                    },
                    else => return error.UnsupportedProofSource,
                };
                if (!locals[idx].mutable) return error.UnsupportedProofSource;
                const lifted = try self.operandLifted(locals, locals[idx].bits, next_slot, asg.value);
                const slot = lifted.next_slot;
                const next_locals = try self.allocator.dupe(Local, locals);
                next_locals[idx].slot = slot;
                const after = try self.block(next_locals, lifted.next_slot + 1, result, rest, tail);
                return .{
                    .flow = try self.wrapCalls(lifted.calls, try self.withBounds(lifted.op, try self.node("bind", &.{ num(slot), lifted.op.value, after.flow }))),
                    .locals = after.locals,
                    .next_slot = after.next_slot,
                };
            },
            .expr_stmt => |es| {
                if (es.expr.* == .if_expr) {
                    return self.ifExpr(locals, next_slot, result, es.expr.if_expr, rest, tail);
                }
                return error.UnsupportedProofSource;
            },
            .proof_stmt => |proof| {
                switch (proof.body) {
                    .unreachable_branch => {
                        if (rest.len != 0 or tail != null) return error.UnsupportedProofSource;
                        return .{
                            .flow = try self.node("unreachable", &.{try self.toParameters(locals, next_slot)}),
                            .locals = locals,
                            .next_slot = next_slot,
                        };
                    },
                    .assertion => {
                        const after = try self.block(locals, next_slot, result, rest, tail);
                        const local_nodes = try self.toParameters(locals, next_slot);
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
                        return .{
                            .flow = try self.node("assert", &.{ local_nodes, try self.array(clause_tokens.items), after.flow }),
                            .locals = after.locals,
                            .next_slot = after.next_slot,
                        };
                    },
                    .application => |app| {
                        if (app.path.len == 0) return error.UnsupportedProofSource;
                        const after = try self.block(locals, next_slot, result, rest, tail);
                        var qualifier: std.ArrayList(u8) = .empty;
                        for (app.path[0 .. app.path.len - 1], 0..) |part, i| {
                            if (i != 0) try qualifier.append(self.allocator, '.');
                            try qualifier.appendSlice(self.allocator, self.text(part));
                        }
                        var args_list: std.ArrayList(Json) = .empty;
                        for (app.args) |arg| {
                            if (arg.* == .ident) {
                                const arg_name = self.text(arg.ident);
                                const prefix = try std.fmt.allocPrint(self.allocator, "{s}.", .{arg_name});
                                var rec_name: ?[]const u8 = null;
                                for (locals) |loc| {
                                    if (std.mem.startsWith(u8, loc.name, prefix) and loc.record_type != null) {
                                        rec_name = loc.record_type;
                                        break;
                                    }
                                }
                                if (rec_name) |rn| {
                                    if (self.findRecord(rn)) |rec_ty| {
                                        for (rec_ty.fields) |field| {
                                            const full = try std.fmt.allocPrint(self.allocator, "{s}.{s}", .{ arg_name, field.name });
                                            const fidx = findStr(locals, full) orelse return error.UnsupportedProofSource;
                                            try args_list.append(self.allocator, try self.node("argument", &.{try self.node("local", &.{num(locals[fidx].slot)})}));
                                        }
                                        continue;
                                    }
                                }
                            }
                            const width = (try self.infer(locals, arg)) orelse 32;
                            const value = try self.operand(locals, width, arg);
                            try args_list.append(self.allocator, try self.node("argument", &.{value.value}));
                        }
                        return .{
                            .flow = try self.node("apply", &.{ str(self.caller), if (qualifier.items.len == 0) .null else str(qualifier.items), str(self.text(app.path[app.path.len - 1])), try self.array(args_list.items), after.flow }),
                            .locals = after.locals,
                            .next_slot = after.next_slot,
                        };
                    },
                }
            },
            else => return error.UnsupportedProofSource,
        }
    }
};

fn isCollectionSource(src: []const u8) bool {
    // Collection syntax can occur only in a same-file helper while `main`
    // itself is scalar. Route the whole entry module through the canonical
    // Lean collection MIR frontend in that case as well.
    return std.mem.indexOf(u8, src, "[") != null or
        std.mem.indexOf(u8, src, "swap") != null or
        std.mem.indexOf(u8, src, "perm") != null or
        std.mem.indexOf(u8, src, "forall") != null;
}

pub fn encode(allocator: std.mem.Allocator, loaded: *const loader.LoadedProgram) Error![]const u8 {
    const snapshot_bytes = try package.encodeSnapshot(allocator, loaded.slices, loaded.entry_module_id);
    const snapshot = std.json.parseFromSlice(Json, allocator, snapshot_bytes, .{ .allocate = .alloc_always }) catch return error.UnsupportedProofSource;
    const entry = for (loaded.slices) |slice| {
        if (slice.module_id == loaded.entry_module_id) break slice;
    } else return error.MissingEntryModule;
    if (isCollectionSource(entry.source)) {
        return error.CollectionProofSource;
    }
    var tree = try parser.parse(allocator, entry.source);
    defer tree.deinit();
    if (tree.hasErrors()) return error.UnsupportedProofSource;
    var emitter: Emitter = .{ .allocator = allocator, .source = entry.source, .caller = entry.module_key };
    var records: std.ArrayList(RecordType) = .empty;
    for (loaded.slices) |slice| {
        var stree = try parser.parse(allocator, slice.source);
        defer stree.deinit();
        if (stree.hasErrors()) continue;
        for (stree.module.decls) |sdecl| {
            if (sdecl.kind == .type_decl and sdecl.kind.type_decl.body == .record) {
                const td = sdecl.kind.type_decl;
                const rec_fields = td.body.record;
                const fields = try allocator.alloc(Local, rec_fields.len);
                for (rec_fields, fields, 0..) |f, *dst, fi| {
                    dst.* = .{ .name = f.name.slice(slice.source), .bits = try bits(f.ty), .slot = fi, .entry_slot = fi, .mutable = false };
                }
                try records.append(allocator, .{ .name = td.name.slice(slice.source), .fields = fields });
            }
        }
    }
    emitter.records = records.items;
    var result: ?[]const u8 = null;
    var helpers: std.ArrayList(Helper) = .empty;
    var verified_fns: std.ArrayList(Json) = .empty;
    var sigs: std.ArrayList(VerifiedSig) = .empty;
    for (tree.module.decls, 0..) |decl, i| {
        if (decl.kind == .import_decl or decl.kind == .type_decl or decl.kind == .law_decl) continue;
        if (decl.kind != .fn_decl or result != null) return error.UnsupportedProofSource;
        const fn_decl = decl.kind.fn_decl;
        const width = try bits(fn_decl.ret orelse return error.UnsupportedProofSource);
        var locals_list: std.ArrayList(Local) = .empty;
        var params_list: std.ArrayList(Json) = .empty;
        var param_bits: std.ArrayList(usize) = .empty;
        for (fn_decl.params) |param| {
            const pty = param.ty orelse return error.UnsupportedProofSource;
            if (pty.* == .named and pty.named.path.len == 1) {
                const rec_ty = emitter.findRecord(emitter.text(pty.named.path[0])) orelse return error.UnsupportedProofSource;
                for (rec_ty.fields) |field| {
                    const slot = locals_list.items.len;
                    const full = try std.fmt.allocPrint(allocator, "{s}.{s}", .{ emitter.text(param.name), field.name });
                    const loc: Local = .{ .name = full, .bits = field.bits, .slot = slot, .entry_slot = slot, .mutable = false, .record_type = rec_ty.name };
                    try locals_list.append(allocator, loc);
                    try params_list.append(allocator, try emitter.parameter(loc));
                    try param_bits.append(allocator, field.bits);
                }
            } else {
                const slot = locals_list.items.len;
                const pb = try bits(pty);
                const loc: Local = .{ .name = emitter.text(param.name), .bits = pb, .slot = slot, .entry_slot = slot, .mutable = false };
                try locals_list.append(allocator, loc);
                try params_list.append(allocator, try emitter.parameter(loc));
                try param_bits.append(allocator, pb);
            }
        }
        if (i + 1 < tree.module.decls.len) {
            if (fn_decl.contracts.len == 0 and fn_decl.decreases == null) {
                if (emitter.registerHelper(decl.kind)) |h| {
                    try helpers.append(allocator, h);
                    continue;
                } else |_| {}
            }
            var pre_list: std.ArrayList(Json) = .empty;
            for (locals_list.items, 0..) |loc, pid| {
                const max_val = try emitter.node("constant", &.{num(@as(usize, 1) << @intCast(loc.bits))});
                try pre_list.append(allocator, try emitter.node("lt", &.{ try emitter.node("local", &.{num(pid)}), max_val }));
            }
            var post_list: std.ArrayList(Json) = .empty;
            var post_locals: std.ArrayList(Local) = .empty;
            try post_locals.appendSlice(allocator, locals_list.items);
            try post_locals.append(allocator, .{ .name = "result", .bits = width, .slot = locals_list.items.len, .entry_slot = locals_list.items.len, .mutable = false });
            for (fn_decl.contracts) |clause| {
                switch (clause) {
                    .when => |c| {
                        const p = try emitter.predicate(locals_list.items, c.expr);
                        try pre_list.appendSlice(allocator, p.bounds);
                        try pre_list.append(allocator, p.prop);
                    },
                    .always => |c| {
                        const p = try emitter.predicate(post_locals.items, c.expr);
                        try post_list.appendSlice(allocator, p.bounds);
                        try post_list.append(allocator, p.prop);
                    },
                    .never => |c| {
                        const p = try emitter.predicate(post_locals.items, c.expr);
                        try post_list.appendSlice(allocator, p.bounds);
                        try post_list.append(allocator, try emitter.node("not", &.{p.prop}));
                    },
                    else => return error.UnsupportedProofSource,
                }
            }
            var measure_json: Json = .null;
            var measure_opt: ?Json = null;
            if (fn_decl.decreases) |dec_expr| {
                const mw = (try emitter.infer(locals_list.items, dec_expr)) orelse 32;
                const mop = try emitter.operand(locals_list.items, mw, dec_expr);
                measure_json = mop.value;
                measure_opt = mop.value;
            }
            const sig: VerifiedSig = .{
                .name = emitter.text(fn_decl.name),
                .param_bits = param_bits.items,
                .result_bits = width,
                .measure = measure_opt,
            };
            var body_emitter = emitter;
            body_emitter.helpers = helpers.items;
            body_emitter.self_arity = locals_list.items.len;
            var body_sigs: std.ArrayList(VerifiedSig) = .empty;
            try body_sigs.appendSlice(allocator, sigs.items);
            if (measure_opt != null) try body_sigs.append(allocator, sig);
            body_emitter.sigs = body_sigs.items;
            const start_slot = if (measure_opt != null) locals_list.items.len + 2 else locals_list.items.len;
            const out = try body_emitter.block(locals_list.items, start_slot, width, fn_decl.body.stmts, fn_decl.body.tail);
            if (Emitter.hasCont(out.flow)) return error.UnsupportedProofSource;
            const fn_flow = if (measure_opt) |m|
                try emitter.node("bind", &.{ num(locals_list.items.len + 1), m, out.flow })
            else
                out.flow;
            try verified_fns.append(allocator, try emitter.node("fn", &.{
                str(emitter.text(fn_decl.name)),
                try emitter.array(params_list.items),
                num(width),
                try emitter.array(pre_list.items),
                try emitter.array(post_list.items),
                measure_json,
                fn_flow,
            }));
            try sigs.append(allocator, .{ .name = sig.name, .param_bits = sig.param_bits, .result_bits = sig.result_bits, .measure = null });
            continue;
        }
        emitter.helpers = helpers.items;
        emitter.sigs = sigs.items;
        emitter.self_arity = locals_list.items.len;
        const out = try emitter.block(locals_list.items, locals_list.items.len, width, fn_decl.body.stmts, fn_decl.body.tail);
        if (Emitter.hasCont(out.flow)) return error.UnsupportedProofSource;
        if (verified_fns.items.len == 0) {
            result = try std.json.Stringify.valueAlloc(allocator, .{
                .flow = out.flow,
                .format = "aethel-point-mir",
                .function = emitter.text(fn_decl.name),
                .parameters = try emitter.array(params_list.items),
                .resultWidth = width,
                .source = snapshot.value,
                .version = @as(usize, 2),
            }, .{});
        } else {
            result = try std.json.Stringify.valueAlloc(allocator, .{
                .flow = out.flow,
                .format = "aethel-point-mir",
                .function = emitter.text(fn_decl.name),
                .functions = try emitter.array(verified_fns.items),
                .parameters = try emitter.array(params_list.items),
                .resultWidth = width,
                .source = snapshot.value,
                .version = @as(usize, 2),
            }, .{});
        }
    }
    return result orelse error.UnsupportedProofSource;
}

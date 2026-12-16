const std = @import("std");
const Io = std.Io;
const ast = @import("../frontend/ast.zig");
const int_range = @import("../sema/int_range.zig");
const sema = @import("../sema/sema.zig");
const emitter_mod = @import("emitter.zig");
const Emitter = emitter_mod.Emitter;
const ScopeVar = emitter_mod.ScopeVar;
const isZigKeyword = emitter_mod.isZigKeyword;
const BackingKind = Emitter.BackingKind;
const PackedBoolLeaf = Emitter.PackedBoolLeaf;
const SwitchIntInterval = Emitter.SwitchIntInterval;
const ForkCapture = Emitter.ForkCapture;
const SimdFieldEntry = Emitter.SimdFieldEntry;
const SimdLocalVar = Emitter.SimdLocalVar;
const CollectionPipeline = Emitter.CollectionPipeline;
const SimdFoldSpec = Emitter.SimdFoldSpec;
const RecordFieldUsage = Emitter.RecordFieldUsage;
const isOwnedDynamicTy = Emitter.isOwnedDynamicTy;
const findRecordFieldIdx = Emitter.findRecordFieldIdx;
const recordRecordIdxOfTy = Emitter.recordRecordIdxOfTy;
const isPureEnumADT = Emitter.isPureEnumADT;
const isCompactPackedADT = Emitter.isCompactPackedADT;
const isFieldPacked = Emitter.isFieldPacked;
const recordHasPackedFields = Emitter.recordHasPackedFields;
const recordPackRegion = Emitter.recordPackRegion;
const recordBackingKind = Emitter.recordBackingKind;
const isPointerType = Emitter.isPointerType;
const isVoidTy = Emitter.isVoidTy;

pub fn emitForStmt(self: *Emitter, fs: anytype) Io.Writer.Error!void {
    if (fs.iter.* == .binary and (fs.iter.binary.op == .range or fs.iter.binary.op == .range_eq)) {
        const b = fs.iter.binary;
        const inclusive = b.op == .range_eq;
        const idx_id = self.nextLabel();
        const iter_ty = self.checked.exprType(fs.iter);

        try self.writeIndent();
        try self.w.writeAll("{\n");
        self.indent += 1;

        try self.writeIndent();
        try self.w.print("var __i_{d}", .{idx_id});
        if (iter_ty) |it| {
            if (it.* != .err) {
                try self.w.writeAll(": ");
                try self.emitTy(it);
            }
        } else {
            try self.w.writeAll(": i64");
        }
        try self.w.writeAll(" = ");
        try self.emitIntegerOperand(b.left, iter_ty);
        try self.w.writeAll(";\n");

        try self.writeIndent();
        try self.w.print("const __end_{d}", .{idx_id});
        if (iter_ty) |it| {
            if (it.* != .err) {
                try self.w.writeAll(": ");
                try self.emitTy(it);
            }
        } else {
            try self.w.writeAll(": i64");
        }
        try self.w.writeAll(" = ");
        try self.emitIntegerOperand(b.right, iter_ty);
        try self.w.writeAll(";\n");

        try self.writeIndent();
        if (inclusive) {
            try self.w.print("if (__i_{d} <= __end_{d}) {{\n", .{ idx_id, idx_id });
            self.indent += 1;
            try self.writeIndent();
            try self.w.writeAll("while (true) {\n");
        } else {
            try self.w.print("while (__i_{d} < __end_{d}) : (__i_{d} += 1) {{\n", .{ idx_id, idx_id, idx_id });
        }
        self.indent += 1;

        const fsv_mark = self.pushScopeVars();
        defer self.popScopeVars(fsv_mark);
        if (fs.pattern.* == .ident) {
            const pname = self.sourceOf(fs.pattern.ident.name);
            self.bindScopeVar(pname, iter_ty, false);
            try self.writeIndent();
            try self.w.writeAll("const ");
            try self.emitBoundIdent(pname);
            try self.w.print(" = __i_{d};\n", .{idx_id});
            if (!self.blockMentionsIdent(&fs.body, pname)) {
                try self.writeIndent();
                try self.w.writeAll("_ = ");
                try self.emitBoundIdent(pname);
                try self.w.writeAll(";\n");
            }
        }
        if ((try self.emitStmtsWithRest(fs.body.stmts, fs.body.tail)) == null) {
            if (fs.body.tail) |t| try self.emitTailStmt(t);
        }

        if (inclusive) {
            try self.writeIndent();
            try self.w.print("if (__i_{d} == __end_{d}) break;\n", .{ idx_id, idx_id });
            try self.writeIndent();
            try self.w.print("__i_{d} += 1;\n", .{idx_id});
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
        }
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("}\n");

        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("}\n");
        return;
    }

    // Collection / slice / Vec iteration
    const iter_ty = self.checked.exprType(fs.iter);
    const iter_bk = self.tyBackingKind(iter_ty);
    const iter_is_vec = self.isVecTyOrViewToVec(iter_ty);
    if (iter_bk != null) {
        const flbl = self.nextLabel();
        try self.writeIndent();
        try self.w.print("const __fiter_{d} = ", .{flbl});
        if (iter_is_vec) {
            try self.w.writeByte('(');
            try self.emitExpr(fs.iter);
            try self.w.writeAll(").asView()");
        } else {
            try self.emitExpr(fs.iter);
        }
        try self.w.writeAll(";\n");
        try self.writeIndent();
        try self.w.print("for (0..__fiter_{d}.len) |__fk_{d}| {{\n", .{ flbl, flbl });
        self.indent += 1;
        const fsv_mark = self.pushScopeVars();
        defer self.popScopeVars(fsv_mark);
        switch (fs.pattern.*) {
            .ident => |id| {
                const pn = self.sourceOf(id.name);
                try self.writeIndent();
                try self.w.writeAll("const ");
                try self.emitIdent(pn);
                try self.w.print(" = __fiter_{d}.get(__fk_{d});\n", .{ flbl, flbl });
                const it_inner: ?*const sema.Ty = if (iter_ty) |t| switch (t.*) {
                    .view => |v| v.target,
                    .path_borrow => |pb| pb.base,
                    else => t,
                } else null;
                const el_ty: ?*const sema.Ty = if (it_inner) |t| switch (t.*) {
                    .collection => |c| c.elem_ty,
                    .vec => |v| v.elem_ty,
                    else => null,
                } else null;
                self.bindScopeVar(pn, el_ty, false);
                if (!self.blockMentionsIdent(&fs.body, pn)) {
                    try self.writeIndent();
                    try self.w.writeAll("_ = ");
                    try self.emitIdent(pn);
                    try self.w.writeAll(";\n");
                }
            },
            else => {},
        }
        if ((try self.emitStmtsWithRest(fs.body.stmts, fs.body.tail)) == null) {
            if (fs.body.tail) |t| try self.emitTailStmt(t);
        }
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("}\n");
        return;
    }
    try self.writeIndent();
    try self.w.writeAll("for (");
    if (iter_is_vec) {
        try self.w.writeByte('(');
        try self.emitExpr(fs.iter);
        try self.w.writeAll(").asSlice()");
    } else {
        try self.emitExpr(fs.iter);
    }
    try self.w.writeAll(") |");
    const csv_mark = self.pushScopeVars();
    defer self.popScopeVars(csv_mark);
    switch (fs.pattern.*) {
        .ident => |id| {
            const pn = self.sourceOf(id.name);
            try self.emitIdent(pn);
            try self.w.writeAll("| {\n");
            self.indent += 1;
            const it_inner: ?*const sema.Ty = if (iter_ty) |t| switch (t.*) {
                .view => |v| v.target,
                .path_borrow => |pb| pb.base,
                else => t,
            } else null;
            const el_ty: ?*const sema.Ty = if (it_inner) |t| switch (t.*) {
                .collection => |c| c.elem_ty,
                .vec => |v| v.elem_ty,
                .slice => |s| s.elem,
                else => null,
            } else null;
            self.bindScopeVar(pn, el_ty, false);
            if (!self.blockMentionsIdent(&fs.body, pn)) {
                try self.writeIndent();
                try self.w.writeAll("_ = ");
                try self.emitIdent(pn);
                try self.w.writeAll(";\n");
            }
        },
        else => {
            try self.w.writeAll("_| {\n");
            self.indent += 1;
        },
    }
    if ((try self.emitStmtsWithRest(fs.body.stmts, fs.body.tail)) == null) {
        if (fs.body.tail) |t| try self.emitTailStmt(t);
    }
    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeAll("}\n");
}


pub fn matchPackedBoolLeaf(self: *const Emitter, expr: *const ast.Expr) ?PackedBoolLeaf {
    var is_pos = true;
    var inner = expr;
    if (inner.* == .unary and inner.unary.op == .not) {
        is_pos = false;
        inner = inner.unary.operand;
    }
    if (inner.* != .field or inner.field.target.* != .ident) return null;
    const root_name = self.sourceOf(inner.field.target.ident);
    var target_ty = self.checked.exprType(inner.field.target) orelse return null;
    if (target_ty.* == .view) target_ty = target_ty.view.target;
    const ridx: usize = switch (target_ty.*) {
        .record => |ri| ri,
        .applied => |ap| if (ap.kind == .record) ap.decl_idx else return null,
        else => return null,
    };
    if (ridx >= self.checked.records.len) return null;
    const rec = &self.checked.records[ridx];
    const reg = recordPackRegion(rec) orelse return null;
    const fname = self.sourceOf(inner.field.name);
    for (rec.fields, 0..) |f, fi| {
        if (!std.mem.eql(u8, f.name, fname)) continue;
        if (f.ty.* != .bool or fi >= rec.record_layout.fields.len) return null;
        const fp = rec.record_layout.fields[fi];
        const bit_off = fp.bit_offset orelse return null;
        const rel_bit: usize = (fp.byte_offset - reg.base) * 8 + bit_off;
        return .{
            .root = root_name,
            .byte_idx = rel_bit / 8,
            .bit_in_byte = @intCast(rel_bit % 8),
            .is_pos = is_pos,
        };
    }
    return null;
}


pub fn flattenAndLeaves(expr: *const ast.Expr, out: *[32]*const ast.Expr, count: *usize) bool {
    if (expr.* == .binary and expr.binary.op == .and_op) {
        if (!flattenAndLeaves(expr.binary.left, out, count)) return false;
        return flattenAndLeaves(expr.binary.right, out, count);
    }
    if (count.* >= out.len) return false;
    out[count.*] = expr;
    count.* += 1;
    return true;
}


pub fn tryEmitFusedPackedBoolConj(self: *Emitter, full_expr: *const ast.Expr) Io.Writer.Error!bool {
    var leaves: [32]*const ast.Expr = undefined;
    var count: usize = 0;
    if (!flattenAndLeaves(full_expr, &leaves, &count) or count < 2) return false;

    var matched: [32]?PackedBoolLeaf = undefined;
    var target_root: ?[]const u8 = null;
    var target_byte: usize = 0;

    for (0..count) |i| {
        matched[i] = self.matchPackedBoolLeaf(leaves[i]);
    }
    outer: for (0..count) |i| {
        const mi = matched[i] orelse continue;
        var hits: usize = 1;
        for (i + 1..count) |j| {
            const mj = matched[j] orelse continue;
            if (mj.byte_idx == mi.byte_idx and std.mem.eql(u8, mj.root, mi.root)) {
                hits += 1;
            }
        }
        if (hits >= 2) {
            target_root = mi.root;
            target_byte = mi.byte_idx;
            break :outer;
        }
    }
    const root = target_root orelse return false;

    var mask: u8 = 0;
    var expected: u8 = 0;
    var conflict = false;
    var other_indices: [32]usize = undefined;
    var other_count: usize = 0;

    for (0..count) |i| {
        if (matched[i]) |mi| {
            if (mi.byte_idx == target_byte and std.mem.eql(u8, mi.root, root)) {
                const bit: u8 = @as(u8, 1) << mi.bit_in_byte;
                if ((mask & bit) != 0) {
                    const prev_pos = (expected & bit) != 0;
                    if (prev_pos != mi.is_pos) conflict = true;
                } else {
                    mask |= bit;
                    if (mi.is_pos) expected |= bit;
                }
                continue;
            }
        }
        other_indices[other_count] = i;
        other_count += 1;
    }

    try self.w.writeByte('(');
    var need_and = false;
    if (conflict) {
        try self.w.writeAll("false");
        need_and = true;
    } else {
        try self.w.writeAll("((");
        try self.emitBoundIdent(root);
        try self.w.print(".__aethel_pack[{d}] & 0x{x:0>2}) == 0x{x:0>2})", .{ target_byte, mask, expected });
        need_and = true;
    }
    for (0..other_count) |oi| {
        if (need_and) try self.w.writeAll(" and ");
        try self.emitExpr(leaves[other_indices[oi]]);
        need_and = true;
    }
    try self.w.writeByte(')');
    return true;
}


pub fn isSimdPrimitiveTy(ty: *const sema.Ty) ?sema.Ty {
    return switch (ty.*) {
        .f32 => .f32,
        .f64 => .f64,
        .int => |it| if (it.bits == 8 or it.bits == 16 or it.bits == 32 or it.bits == 64) ty.* else null,
        .int_range => |ir| if (ir.synthesized.bits == 8 or ir.synthesized.bits == 16 or ir.synthesized.bits == 32 or ir.synthesized.bits == 64)
            .{ .int = ir.synthesized }
        else
            null,
        else => null,
    };
}


pub fn eqSimdScalarTy(a: *const sema.Ty, b: *const sema.Ty) bool {
    const pa = isSimdPrimitiveTy(a) orelse return false;
    const pb = isSimdPrimitiveTy(b) orelse return false;
    return switch (pa) {
        .f32 => pb == .f32,
        .f64 => pb == .f64,
        .int => |ia| switch (pb) {
            .int => |ib| ia.signed == ib.signed and ia.bits == ib.bits,
            else => false,
        },
        else => false,
    };
}


pub fn findOrAddSimdField(
    self: *Emitter,
    entries: *std.ArrayList(SimdFieldEntry),
    rec: *const sema.CheckedRecord,
    fname: []const u8,
) ?usize {
    const fidx = findRecordFieldIdx(rec, fname) orelse return null;
    if (isFieldPacked(rec, fidx)) return null;
    const fty = rec.fields[fidx].ty;
    if (isSimdPrimitiveTy(fty) == null) return null;
    for (entries.items, 0..) |e, idx| {
        if (e.fidx == fidx) return idx;
    }
    entries.append(self.alloc, .{
        .fidx = fidx,
        .name = rec.fields[fidx].name,
        .ty = fty,
        .read = false,
        .written = false,
    }) catch return null;
    return entries.items.len - 1;
}


pub fn inferSimdExprScalarTy(
    self: *const Emitter,
    rec: *const sema.CheckedRecord,
    locals: []const SimdLocalVar,
    expr: *const ast.Expr,
) ?*const sema.Ty {
    return switch (expr.*) {
        .field => |fld| blk: {
            if (fld.target.* == .ident and fld.target.ident.slice(self.tree.source).len > 0) {
                const fname = self.sourceOf(fld.name);
                if (findRecordFieldIdx(rec, fname)) |fi| {
                    const fty = rec.fields[fi].ty;
                    if (isSimdPrimitiveTy(fty) != null) break :blk fty;
                }
            }
            break :blk null;
        },
        .ident => |sp| blk: {
            const name = self.sourceOf(sp);
            for (locals) |lv| {
                if (std.mem.eql(u8, lv.name, name)) break :blk lv.ty;
            }
            if (self.checked.exprType(expr)) |ety| {
                if (isSimdPrimitiveTy(ety) != null) break :blk ety;
            }
            if (self.lookupScopeVar(name)) |sv| {
                if (sv.ty != null and isSimdPrimitiveTy(sv.ty.?) != null) break :blk sv.ty.?;
            }
            break :blk null;
        },
        .cast => |c| if (self.checked.exprType(expr)) |ety| (if (isSimdPrimitiveTy(ety) != null) ety else null) else self.inferSimdExprScalarTy(rec, locals, c.expr),
        .unary => |u| self.inferSimdExprScalarTy(rec, locals, u.operand),
        .binary => |b| self.inferSimdExprScalarTy(rec, locals, b.left) orelse self.inferSimdExprScalarTy(rec, locals, b.right),
        .if_expr => |ie| (if (ie.then_block.tail) |t| self.inferSimdExprScalarTy(rec, locals, t) else null) orelse
            (if (ie.else_branch) |eb| (if (eb.* == .block and eb.block.tail != null) self.inferSimdExprScalarTy(rec, locals, eb.block.tail.?) else null) else null),
        else => if (self.checked.exprType(expr)) |ety| (if (isSimdPrimitiveTy(ety) != null) ety else null) else null,
    };
}


pub fn isSimdCmpOp(op: ast.BinaryOp) bool {
    return switch (op) {
        .eq, .ne, .lt, .le, .gt, .ge => true,
        else => false,
    };
}


pub fn isValidSimdExprForTy(
    self: *Emitter,
    rec: *const sema.CheckedRecord,
    elem_param: []const u8,
    locals: []const SimdLocalVar,
    entries: *std.ArrayList(SimdFieldEntry),
    expr: *const ast.Expr,
    target_ty: *const sema.Ty,
) bool {
    switch (expr.*) {
        .int_lit => return target_ty.isInteger() != null,
        .float_lit => return target_ty.* == .f32 or target_ty.* == .f64,
        .ident => |sp| {
            const name = self.sourceOf(sp);
            if (std.mem.eql(u8, name, elem_param)) return false;
            for (locals) |lv| {
                if (std.mem.eql(u8, lv.name, name)) return eqSimdScalarTy(lv.ty, target_ty);
            }
            const ety = self.checked.exprType(expr) orelse blk: {
                const sv = self.lookupScopeVar(name) orelse return false;
                break :blk sv.ty orelse return false;
            };
            return eqSimdScalarTy(ety, target_ty);
        },
        .field => |fld| {
            if (fld.target.* != .ident) return false;
            if (!std.mem.eql(u8, self.sourceOf(fld.target.ident), elem_param)) return false;
            const fname = self.sourceOf(fld.name);
            const idx = self.findOrAddSimdField(entries, rec, fname) orelse return false;
            if (!eqSimdScalarTy(entries.items[idx].ty, target_ty)) return false;
            entries.items[idx].read = true;
            return true;
        },
        .unary => |u| return u.op == .neg and
            self.isValidSimdExprForTy(rec, elem_param, locals, entries, u.operand, target_ty),
        .binary => |b| return switch (b.op) {
            .add, .sub, .mul, .div => self.isValidSimdExprForTy(rec, elem_param, locals, entries, b.left, target_ty) and
                self.isValidSimdExprForTy(rec, elem_param, locals, entries, b.right, target_ty),
            .add_wrap, .sub_wrap, .mul_wrap => target_ty.isInteger() != null and
                self.isValidSimdExprForTy(rec, elem_param, locals, entries, b.left, target_ty) and
                self.isValidSimdExprForTy(rec, elem_param, locals, entries, b.right, target_ty),
            else => false,
        },
        .cast => |c| {
            const tit = target_ty.isInteger() orelse return false;
            const src_ty = self.inferSimdExprScalarTy(rec, locals, c.expr) orelse return false;
            const sit = src_ty.isInteger() orelse return false;
            if (sit.bits > tit.bits or sit.signed != tit.signed) return false;
            return self.isValidSimdExprForTy(rec, elem_param, locals, entries, c.expr, src_ty);
        },
        .if_expr => |ie| {
            const eb = ie.else_branch orelse return false;
            if (eb.* != .block) return false;
            if (ie.then_block.stmts.len != 0 or ie.then_block.tail == null) return false;
            if (eb.block.stmts.len != 0 or eb.block.tail == null) return false;
            if (self.isValidSimdCmpExpr(rec, elem_param, locals, entries, ie.cond) == null) return false;
            return self.isValidSimdExprForTy(rec, elem_param, locals, entries, ie.then_block.tail.?, target_ty) and
                self.isValidSimdExprForTy(rec, elem_param, locals, entries, eb.block.tail.?, target_ty);
        },
        else => return false,
    }
}


pub fn collectSimdLambda(
    self: *Emitter,
    rec: *const sema.CheckedRecord,
    elem_param: []const u8,
    body: *const ast.Block,
) ?[]SimdFieldEntry {
    if (body.tail != null or body.stmts.len == 0) return null;
    var entries: std.ArrayList(SimdFieldEntry) = .empty;
    var locals: std.ArrayList(SimdLocalVar) = .empty;
    var any_field_write = false;

    for (body.stmts) |st| {
        switch (st) {
            .let_stmt => |ls| {
                if (ls.pattern.* != .ident) return null;
                const lname = self.sourceOf(ls.pattern.ident.name);
                const lty = self.checked.letType(ls.span.start) orelse self.checked.exprType(ls.value) orelse return null;
                if (isSimdPrimitiveTy(lty) == null) return null;
                if (!self.isValidSimdExprForTy(rec, elem_param, locals.items, &entries, ls.value, lty)) return null;
                locals.append(self.alloc, .{ .name = lname, .ty = lty }) catch return null;
            },
            .assign_stmt => |asg| {
                switch (asg.op) {
                    .assign, .add_assign, .sub_assign, .mul_assign, .div_assign => {},
                    else => return null,
                }
                if (asg.target.* == .field) {
                    const fld = asg.target.field;
                    if (fld.target.* != .ident) return null;
                    if (!std.mem.eql(u8, self.sourceOf(fld.target.ident), elem_param)) return null;
                    const fname = self.sourceOf(fld.name);
                    const idx = self.findOrAddSimdField(&entries, rec, fname) orelse return null;
                    const lhs_ty = entries.items[idx].ty;
                    if (asg.op != .assign) entries.items[idx].read = true;
                    entries.items[idx].written = true;
                    any_field_write = true;
                    if (!self.isValidSimdExprForTy(rec, elem_param, locals.items, &entries, asg.value, lhs_ty)) return null;
                } else if (asg.target.* == .ident) {
                    const tname = self.sourceOf(asg.target.ident);
                    var l_ty: ?*const sema.Ty = null;
                    for (locals.items) |lv| {
                        if (std.mem.eql(u8, lv.name, tname)) {
                            l_ty = lv.ty;
                            break;
                        }
                    }
                    const lhs_ty = l_ty orelse return null;
                    if (!self.isValidSimdExprForTy(rec, elem_param, locals.items, &entries, asg.value, lhs_ty)) return null;
                } else {
                    return null;
                }
            },
            else => return null,
        }
    }
    if (!any_field_write) return null;
    return entries.toOwnedSlice(self.alloc) catch null;
}


pub fn emitSimdExpr(
    self: *Emitter,
    loop_id: usize,
    tw: usize,
    elem_param: []const u8,
    locals: []const SimdLocalVar,
    expr: *const ast.Expr,
    target_ty: *const sema.Ty,
) Io.Writer.Error!void {
    switch (expr.*) {
        .field => |fld| {
            if (fld.target.* == .ident and std.mem.eql(u8, self.sourceOf(fld.target.ident), elem_param)) {
                try self.w.print("__vec_{d}_", .{loop_id});
                try self.emitIdent(self.sourceOf(fld.name));
                return;
            }
        },
        .ident => |sp| {
            const name = self.sourceOf(sp);
            for (locals) |lv| {
                if (std.mem.eql(u8, lv.name, name)) {
                    try self.w.print("__vloc_{d}_", .{loop_id});
                    try self.emitIdent(name);
                    return;
                }
            }
        },
        .unary => |u| {
            if (u.op == .neg) {
                try self.w.writeAll("(-(");
                try self.emitSimdExpr(loop_id, tw, elem_param, locals, u.operand, target_ty);
                try self.w.writeAll("))");
                return;
            }
        },
        .binary => |b| {
            if (b.op == .div and target_ty.isInteger() != null) {
                try self.w.writeAll("@divTrunc(");
                try self.emitSimdExpr(loop_id, tw, elem_param, locals, b.left, target_ty);
                try self.w.writeAll(", ");
                try self.emitSimdExpr(loop_id, tw, elem_param, locals, b.right, target_ty);
                try self.w.writeByte(')');
                return;
            }
            if (b.op == .add or b.op == .sub or b.op == .mul or b.op == .div) {
                try self.w.writeByte('(');
                try self.emitSimdExpr(loop_id, tw, elem_param, locals, b.left, target_ty);
                try self.w.print(" {s} ", .{b.op.symbol()});
                try self.emitSimdExpr(loop_id, tw, elem_param, locals, b.right, target_ty);
                try self.w.writeByte(')');
                return;
            }
        },
        else => {},
    }
    try self.w.print("@as(@Vector({d}, ", .{tw});
    try self.emitTy(target_ty);
    try self.w.writeAll("), @splat(");
    try self.emitCoercedExpr(expr, target_ty);
    try self.w.writeAll("))");
}


pub fn isDerefIdent_slice(self: *const Emitter, list: []const []const u8, name: []const u8) bool {
    _ = self;
    for (list) |item| if (std.mem.eql(u8, item, name)) return true;
    return false;
}


pub fn flattenCollectionPipeline(self: *const Emitter, expr: *const ast.Expr) CollectionPipeline {
    var cur = expr;
    var fold_arg: ?*const ast.Expr = null;
    var fold_init: ?*const ast.Expr = null;
    var stages: std.ArrayList(*const ast.Expr) = .empty;

    if (cur.* == .binary and cur.binary.op == .pipe and cur.binary.right.* == .call) {
        const c = cur.binary.right.call;
        if (c.callee.* == .ident and std.mem.eql(u8, self.sourceOf(c.callee.ident), "fold") and c.args.len == 2) {
            const l_ty = self.checked.exprType(cur.binary.left);
            if (l_ty != null and (l_ty.?.* == .collection or l_ty.?.* == .vec or l_ty.?.* == .slice or l_ty.?.* == .view or l_ty.?.* == .path_borrow)) {
                fold_init = c.args[0].value;
                fold_arg = c.args[1].value;
                cur = cur.binary.left;
            }
        }
    }

    while (cur.* == .binary and cur.binary.op == .pipe and cur.binary.right.* == .call) {
        const c = cur.binary.right.call;
        if (c.callee.* == .ident and std.mem.eql(u8, self.sourceOf(c.callee.ident), "map_in_place") and
            c.args.len == 1 and c.args[0].value.* == .lambda)
        {
            stages.append(self.alloc, c.args[0].value) catch break;
            cur = cur.binary.left;
        } else {
            break;
        }
    }

    std.mem.reverse(*const ast.Expr, stages.items);
    return .{
        .base = cur,
        .map_stages = stages.toOwnedSlice(self.alloc) catch &.{},
        .fold_arg = fold_arg,
        .fold_init = fold_init,
    };
}


pub fn isIdentNamed(self: *const Emitter, e: *const ast.Expr, name: []const u8) bool {
    return e.* == .ident and std.mem.eql(u8, self.sourceOf(e.ident), name);
}


pub fn detectSimdWrapAddFold(
    self: *Emitter,
    elem_ridx_opt: ?usize,
    pipe: CollectionPipeline,
    fold_res_ty: ?*const sema.Ty,
) ?SimdFoldSpec {
    const ri = elem_ridx_opt orelse return null;
    if (ri >= self.checked.records.len) return null;
    const rec = &self.checked.records[ri];
    if (recordHasPackedFields(rec)) return null;
    const fty = fold_res_ty orelse return null;
    if (fty.isInteger() == null or isSimdPrimitiveTy(fty) == null) return null;
    const fa = pipe.fold_arg orelse return null;
    if (fa.* != .lambda) return null;
    const lam = fa.lambda;
    if (lam.params.len != 2 or lam.body.stmts.len != 0 or lam.body.tail == null) return null;
    const tail = lam.body.tail.?;
    if (tail.* != .binary or tail.binary.op != .add_wrap) return null;
    const acc_p = self.sourceOf(lam.params[0].name);
    const elem_p = self.sourceOf(lam.params[1].name);
    const rhs_expr: *const ast.Expr = if (self.isIdentNamed(tail.binary.left, acc_p))
        tail.binary.right
    else if (self.isIdentNamed(tail.binary.right, acc_p))
        tail.binary.left
    else
        return null;
    var entries: std.ArrayList(SimdFieldEntry) = .empty;
    if (!self.isValidSimdExprForTy(rec, elem_p, &.{}, &entries, rhs_expr, fty)) return null;
    return .{
        .elem_param = elem_p,
        .expr = rhs_expr,
        .acc_ty = fty,
        .fields = entries.toOwnedSlice(self.alloc) catch return null,
    };
}


pub fn mergeSimdFieldEntries(
    self: *Emitter,
    base_opt: ?[]SimdFieldEntry,
    extra: []const SimdFieldEntry,
) ?[]SimdFieldEntry {
    var list: std.ArrayList(SimdFieldEntry) = .empty;
    if (base_opt) |base| list.appendSlice(self.alloc, base) catch return null;
    for (extra) |ex| {
        var found = false;
        for (list.items) |*item| {
            if (item.fidx == ex.fidx) {
                item.read = item.read or ex.read;
                item.written = item.written or ex.written;
                found = true;
                break;
            }
        }
        if (!found) list.append(self.alloc, ex) catch return null;
    }
    return list.toOwnedSlice(self.alloc) catch null;
}


pub fn isValidSimdAssignStmt(
    self: *Emitter,
    rec: *const sema.CheckedRecord,
    elem_param: []const u8,
    locals: []const SimdLocalVar,
    entries: *std.ArrayList(SimdFieldEntry),
    st: ast.Stmt,
    allow_ident_target: bool,
    inside_branch: bool,
) ?bool {
    if (st != .assign_stmt) return null;
    const asg = st.assign_stmt;
    switch (asg.op) {
        .assign, .add_assign, .sub_assign, .mul_assign, .div_assign => {},
        else => return null,
    }
    if (asg.target.* == .field) {
        const fld = asg.target.field;
        if (fld.target.* != .ident) return null;
        if (!std.mem.eql(u8, self.sourceOf(fld.target.ident), elem_param)) return null;
        const fname = self.sourceOf(fld.name);
        const idx = self.findOrAddSimdField(entries, rec, fname) orelse return null;
        const lhs_ty = entries.items[idx].ty;
        if (asg.op != .assign or inside_branch) entries.items[idx].read = true;
        entries.items[idx].written = true;
        if (!self.isValidSimdExprForTy(rec, elem_param, locals, entries, asg.value, lhs_ty)) return null;
        return true;
    } else if (allow_ident_target and asg.target.* == .ident) {
        const tname = self.sourceOf(asg.target.ident);
        var l_ty: ?*const sema.Ty = null;
        for (locals) |lv| {
            if (std.mem.eql(u8, lv.name, tname)) {
                l_ty = lv.ty;
                break;
            }
        }
        const lhs_ty = l_ty orelse return null;
        if (!self.isValidSimdExprForTy(rec, elem_param, locals, entries, asg.value, lhs_ty)) return null;
        return false;
    }
    return null;
}


pub fn isValidSimdIfExpr(
    self: *Emitter,
    rec: *const sema.CheckedRecord,
    elem_param: []const u8,
    locals: []const SimdLocalVar,
    entries: *std.ArrayList(SimdFieldEntry),
    ie: anytype,
) ?bool {
    if (self.isValidSimdCmpExpr(rec, elem_param, locals, entries, ie.cond) == null) return null;
    if (ie.then_block.tail != null or ie.then_block.stmts.len == 0) return null;
    var any_write = false;
    for (ie.then_block.stmts) |tst| {
        const wf = self.isValidSimdAssignStmt(rec, elem_param, locals, entries, tst, false, true) orelse return null;
        if (wf) any_write = true;
    }
    if (ie.else_branch) |eb| {
        if (eb.* != .block or eb.block.tail != null or eb.block.stmts.len == 0) return null;
        for (eb.block.stmts) |est| {
            const wf = self.isValidSimdAssignStmt(rec, elem_param, locals, entries, est, false, true) orelse return null;
            if (wf) any_write = true;
        }
    }
    return any_write;
}


pub fn emitSimdSelectAssign(
    self: *Emitter,
    id: usize,
    stage_idx: usize,
    tw: usize,
    elem_param: []const u8,
    simd_locals: []const SimdLocalVar,
    rec_p: *const sema.CheckedRecord,
    asg: anytype,
    mlbl: usize,
    select_on_true: bool,
) Io.Writer.Error!void {
    const fname = self.sourceOf(asg.target.field.name);
    const fi = findRecordFieldIdx(rec_p, fname).?;
    const fty = rec_p.fields[fi].ty;
    try self.writeIndent();
    try self.w.print("__vec_{d}_", .{id});
    try self.emitIdent(fname);
    try self.w.writeAll(" = @select(");
    try self.emitTy(fty);
    try self.w.print(", __vmask_{d}, ", .{mlbl});
    if (!select_on_true) {
        try self.w.print("__vec_{d}_", .{id});
        try self.emitIdent(fname);
        try self.w.writeAll(", ");
    }
    if (asg.op == .div_assign and fty.isInteger() != null) {
        try self.w.print("@divTrunc(__vec_{d}_", .{id});
        try self.emitIdent(fname);
        try self.w.writeAll(", ");
        try self.emitSimdStageExpr(id, stage_idx, tw, elem_param, simd_locals, asg.value, fty);
        try self.w.writeByte(')');
    } else if (asg.op != .assign) {
        const bin_op: []const u8 = switch (asg.op) {
            .add_assign => "+",
            .sub_assign => "-",
            .mul_assign => "*",
            .div_assign => "/",
            else => "+",
        };
        try self.w.print("(__vec_{d}_", .{id});
        try self.emitIdent(fname);
        try self.w.print(" {s} ", .{bin_op});
        try self.emitSimdStageExpr(id, stage_idx, tw, elem_param, simd_locals, asg.value, fty);
        try self.w.writeByte(')');
    } else {
        try self.emitSimdStageExpr(id, stage_idx, tw, elem_param, simd_locals, asg.value, fty);
    }
    if (select_on_true) {
        try self.w.print(", __vec_{d}_", .{id});
        try self.emitIdent(fname);
    }
    try self.w.writeAll(");\n");
}


pub fn emitSimdIfPredication(
    self: *Emitter,
    id: usize,
    stage_idx: usize,
    tw: usize,
    elem_param: []const u8,
    simd_locals: []const SimdLocalVar,
    rec_p: *const sema.CheckedRecord,
    ie: anytype,
) Io.Writer.Error!void {
    const cmp_ty = self.inferSimdExprScalarTy(rec_p, simd_locals, ie.cond.binary.left) orelse
        self.inferSimdExprScalarTy(rec_p, simd_locals, ie.cond.binary.right).?;
    const mlbl = self.nextLabel();
    try self.writeIndent();
    try self.w.print("const __vmask_{d}: @Vector({d}, bool) = (", .{ mlbl, tw });
    try self.emitSimdStageExpr(id, stage_idx, tw, elem_param, simd_locals, ie.cond.binary.left, cmp_ty);
    try self.w.print(" {s} ", .{ie.cond.binary.op.symbol()});
    try self.emitSimdStageExpr(id, stage_idx, tw, elem_param, simd_locals, ie.cond.binary.right, cmp_ty);
    try self.w.writeAll(");\n");
    for (ie.then_block.stmts) |tst| {
        if (tst != .assign_stmt or tst.assign_stmt.target.* != .field) continue;
        try self.emitSimdSelectAssign(id, stage_idx, tw, elem_param, simd_locals, rec_p, tst.assign_stmt, mlbl, true);
    }
    if (ie.else_branch) |eb| {
        if (eb.* == .block) {
            for (eb.block.stmts) |est| {
                if (est != .assign_stmt or est.assign_stmt.target.* != .field) continue;
                try self.emitSimdSelectAssign(id, stage_idx, tw, elem_param, simd_locals, rec_p, est.assign_stmt, mlbl, false);
            }
        }
    }
}


pub fn collectSimdMultiLambda(
    self: *Emitter,
    rec: *const sema.CheckedRecord,
    stage_lambdas: []const *const ast.Expr,
) ?[]SimdFieldEntry {
    if (stage_lambdas.len == 0) return null;
    var entries: std.ArrayList(SimdFieldEntry) = .empty;
    for (stage_lambdas) |lam_expr| {
        const lam = lam_expr.lambda;
        const elem_param = if (lam.params.len > 0) self.sourceOf(lam.params[0].name) else "__elem";
        if (lam.body.stmts.len == 0 and lam.body.tail == null) return null;
        var locals: std.ArrayList(SimdLocalVar) = .empty;
        var any_write = false;
        for (lam.body.stmts) |st| {
            switch (st) {
                .let_stmt => |ls| {
                    if (ls.pattern.* != .ident) return null;
                    const lname = self.sourceOf(ls.pattern.ident.name);
                    const lty = self.checked.letType(ls.span.start) orelse self.checked.exprType(ls.value) orelse return null;
                    if (isSimdPrimitiveTy(lty) == null) return null;
                    if (!self.isValidSimdExprForTy(rec, elem_param, locals.items, &entries, ls.value, lty)) return null;
                    locals.append(self.alloc, .{ .name = lname, .ty = lty }) catch return null;
                },
                .assign_stmt => {
                    const wf = self.isValidSimdAssignStmt(rec, elem_param, locals.items, &entries, st, true, false) orelse return null;
                    if (wf) any_write = true;
                },
                .expr_stmt => |es| {
                    if (es.expr.* != .if_expr) return null;
                    const wf = self.isValidSimdIfExpr(rec, elem_param, locals.items, &entries, es.expr.if_expr) orelse return null;
                    if (wf) any_write = true;
                },
                else => return null,
            }
        }
        if (lam.body.tail) |tail| {
            if (tail.* != .if_expr) return null;
            const wf = self.isValidSimdIfExpr(rec, elem_param, locals.items, &entries, tail.if_expr) orelse return null;
            if (wf) any_write = true;
        }
        if (!any_write) return null;
    }
    return entries.toOwnedSlice(self.alloc) catch null;
}


pub fn collectBlockFieldUsage(
    self: *const Emitter,
    rec: *const sema.CheckedRecord,
    elem_param: []const u8,
    blk: *const ast.Block,
) RecordFieldUsage {
    const reads = self.alloc.alloc(bool, rec.fields.len) catch return .{ .reads = &.{}, .writes = &.{}, .whole_escaped = true };
    const writes = self.alloc.alloc(bool, rec.fields.len) catch return .{ .reads = &.{}, .writes = &.{}, .whole_escaped = true };
    @memset(reads, false);
    @memset(writes, false);
    var usage = RecordFieldUsage{ .reads = reads, .writes = writes, .whole_escaped = false };
    for (blk.stmts) |*st| {
        self.collectStmtFieldUsage(rec, elem_param, st, &usage);
    }
    if (blk.tail) |t| {
        self.collectExprFieldUsage(rec, elem_param, t, &usage);
    }
    return usage;
}


pub fn collectStmtFieldUsage(
    self: *const Emitter,
    rec: *const sema.CheckedRecord,
    elem_param: []const u8,
    stmt: *const ast.Stmt,
    usage: *RecordFieldUsage,
) void {
    switch (stmt.*) {
        .proof_stmt => {},
        .let_stmt => |ls| self.collectExprFieldUsage(rec, elem_param, ls.value, usage),
        .use_stmt => |us| self.collectExprFieldUsage(rec, elem_param, us.expr, usage),
        .assign_stmt => |asg| {
            if (asg.target.* == .field) {
                const fld = asg.target.field;
                if (fld.target.* == .ident and std.mem.eql(u8, self.sourceOf(fld.target.ident), elem_param)) {
                    if (findRecordFieldIdx(rec, self.sourceOf(fld.name))) |fi| {
                        usage.writes[fi] = true;
                        if (asg.op != .assign) usage.reads[fi] = true;
                    } else {
                        usage.whole_escaped = true;
                    }
                    self.collectExprFieldUsage(rec, elem_param, asg.value, usage);
                    return;
                }
            }
            self.collectExprFieldUsage(rec, elem_param, asg.target, usage);
            self.collectExprFieldUsage(rec, elem_param, asg.value, usage);
        },
        .return_stmt => |rs| if (rs.value) |v| self.collectExprFieldUsage(rec, elem_param, v, usage),
        .while_stmt => |ws| {
            self.collectExprFieldUsage(rec, elem_param, ws.cond, usage);
            for (ws.body.stmts) |*st| self.collectStmtFieldUsage(rec, elem_param, st, usage);
            if (ws.body.tail) |t| self.collectExprFieldUsage(rec, elem_param, t, usage);
        },
        .for_stmt => |fs| {
            self.collectExprFieldUsage(rec, elem_param, fs.iter, usage);
            for (fs.body.stmts) |*st| self.collectStmtFieldUsage(rec, elem_param, st, usage);
            if (fs.body.tail) |t| self.collectExprFieldUsage(rec, elem_param, t, usage);
        },
        .expr_stmt => |es| self.collectExprFieldUsage(rec, elem_param, es.expr, usage),
    }
}


pub fn collectExprFieldUsage(
    self: *const Emitter,
    rec: *const sema.CheckedRecord,
    elem_param: []const u8,
    expr: *const ast.Expr,
    usage: *RecordFieldUsage,
) void {
    switch (expr.*) {
        .ident => |sp| {
            if (std.mem.eql(u8, self.sourceOf(sp), elem_param)) {
                usage.whole_escaped = true;
            }
        },
        .field => |fld| {
            if (fld.target.* == .ident and std.mem.eql(u8, self.sourceOf(fld.target.ident), elem_param)) {
                if (findRecordFieldIdx(rec, self.sourceOf(fld.name))) |fi| {
                    usage.reads[fi] = true;
                } else {
                    usage.whole_escaped = true;
                }
                return;
            }
            self.collectExprFieldUsage(rec, elem_param, fld.target, usage);
        },
        .unary => |u| self.collectExprFieldUsage(rec, elem_param, u.operand, usage),
        .binary => |b| {
            self.collectExprFieldUsage(rec, elem_param, b.left, usage);
            self.collectExprFieldUsage(rec, elem_param, b.right, usage);
        },
        .cast => |c| self.collectExprFieldUsage(rec, elem_param, c.expr, usage),
        .call => |c| {
            self.collectExprFieldUsage(rec, elem_param, c.callee, usage);
            for (c.args) |a| self.collectExprFieldUsage(rec, elem_param, a.value, usage);
        },
        .index => |ix| {
            self.collectExprFieldUsage(rec, elem_param, ix.target, usage);
            self.collectExprFieldUsage(rec, elem_param, ix.idx, usage);
        },
        .try_op => |t| self.collectExprFieldUsage(rec, elem_param, t.operand, usage),
        .record_lit => |rl| {
            for (rl.fields) |rf| {
                if (rf.value) |v| {
                    self.collectExprFieldUsage(rec, elem_param, v, usage);
                } else if (std.mem.eql(u8, self.sourceOf(rf.name), elem_param)) {
                    usage.whole_escaped = true;
                }
            }
        },
        .tuple => |tp| for (tp.elems) |el| self.collectExprFieldUsage(rec, elem_param, el, usage),
        .list => |ls| for (ls.elems) |el| self.collectExprFieldUsage(rec, elem_param, el, usage),
        .block => |*blk| {
            for (blk.stmts) |*st| self.collectStmtFieldUsage(rec, elem_param, st, usage);
            if (blk.tail) |t| self.collectExprFieldUsage(rec, elem_param, t, usage);
        },
        .if_expr => |ie| {
            self.collectExprFieldUsage(rec, elem_param, ie.cond, usage);
            for (ie.then_block.stmts) |*st| self.collectStmtFieldUsage(rec, elem_param, st, usage);
            if (ie.then_block.tail) |t| self.collectExprFieldUsage(rec, elem_param, t, usage);
            if (ie.else_branch) |eb| self.collectExprFieldUsage(rec, elem_param, eb, usage);
        },
        .case_expr => |ce| {
            for (ce.subjects) |s| self.collectExprFieldUsage(rec, elem_param, s, usage);
            for (ce.arms) |arm| {
                if (arm.guard) |g| self.collectExprFieldUsage(rec, elem_param, g, usage);
                self.collectExprFieldUsage(rec, elem_param, arm.body, usage);
            }
        },
        .lambda => |lam| {
            for (lam.params) |p| {
                if (std.mem.eql(u8, self.sourceOf(p.name), elem_param)) return;
            }
            for (lam.body.stmts) |*st| self.collectStmtFieldUsage(rec, elem_param, st, usage);
            if (lam.body.tail) |t| self.collectExprFieldUsage(rec, elem_param, t, usage);
        },
        .view_expr => |vw| {
            self.collectExprFieldUsage(rec, elem_param, vw.target, usage);
            for (vw.body.stmts) |*st| self.collectStmtFieldUsage(rec, elem_param, st, usage);
            if (vw.body.tail) |t| self.collectExprFieldUsage(rec, elem_param, t, usage);
        },
        .fork_expr => |fk| for (fk.branches) |*br| {
            for (br.stmts) |*st| self.collectStmtFieldUsage(rec, elem_param, st, usage);
            if (br.tail) |t| self.collectExprFieldUsage(rec, elem_param, t, usage);
        },
        .using_expr => |ue| self.collectExprFieldUsage(rec, elem_param, ue.target, usage),
        .todo_expr => |td| if (td.message) |m| self.collectExprFieldUsage(rec, elem_param, m, usage),
        .panic_expr => |pn| if (pn.message) |m| self.collectExprFieldUsage(rec, elem_param, m, usage),
        else => {},
    }
}


pub fn emitSelectiveCollectionStage(
    self: *Emitter,
    id: usize,
    elem_ridx_opt: ?usize,
    elem_ptr_ty: ?*const sema.Ty,
    is_phys_soa: bool,
    is_phys_aosoa: bool,
    aosoa_tw: usize,
    lam_expr: *const ast.Expr,
    idx_expr: []const u8,
) Io.Writer.Error!void {
    const lam = lam_expr.lambda;
    const elem_param = if (lam.params.len > 0) self.sourceOf(lam.params[0].name) else "__elem";
    try self.writeIndent();
    try self.w.writeAll("{\n");
    self.indent += 1;
    const sv = self.pushScopeVars();
    defer self.popScopeVars(sv);
    self.bindScopeVar(elem_param, elem_ptr_ty, true);

    const rec_opt: ?*const sema.CheckedRecord = if (elem_ridx_opt) |ri|
        (if (ri < self.checked.records.len) &self.checked.records[ri] else null)
    else
        null;
    var use_selective = false;
    var usage: RecordFieldUsage = .{ .reads = &.{}, .writes = &.{}, .whole_escaped = true };
    if ((is_phys_soa or is_phys_aosoa) and rec_opt != null and !recordHasPackedFields(rec_opt.?)) {
        usage = self.collectBlockFieldUsage(rec_opt.?, elem_param, &lam.body);
        if (!usage.whole_escaped) {
            use_selective = true;
        }
    }

    if (use_selective) {
        const rec = rec_opt.?;
        const slbl = self.nextLabel();
        if (is_phys_aosoa) {
            try self.writeIndent();
            try self.w.print("const __si_{d}: usize = __col_{d}.base_elem + ({s});\n", .{ slbl, id, idx_expr });
            try self.writeIndent();
            try self.w.print("const __st_{d} = &__col_{d}.tiles[__si_{d} / {d}];\n", .{ slbl, id, slbl, aosoa_tw });
            try self.writeIndent();
            try self.w.print("const __sl_{d}: usize = __si_{d} % {d};\n", .{ slbl, slbl, aosoa_tw });
        }
        try self.writeIndent();
        try self.w.print("var __el_{d}: ", .{id});
        try self.emitIdent(rec.name);
        try self.w.writeAll(" = undefined;\n");
        for (rec.fields, 0..) |f, fi| {
            if (!usage.reads[fi]) continue;
            try self.writeIndent();
            try self.w.print("__el_{d}.", .{id});
            try self.emitIdent(f.name);
            if (is_phys_aosoa) {
                try self.w.print(" = __st_{d}.", .{slbl});
                try self.emitIdent(f.name);
                try self.w.print("[__sl_{d}];\n", .{slbl});
            } else {
                try self.w.print(" = __col_{d}.", .{id});
                try self.emitIdent(f.name);
                try self.w.print("[{s}];\n", .{idx_expr});
            }
        }
        try self.writeIndent();
        try self.w.writeAll("const ");
        try self.emitIdent(elem_param);
        try self.w.print(" = &__el_{d};\n", .{id});
        if (!self.blockMentionsIdent(&lam.body, elem_param)) {
            try self.writeIndent();
            try self.w.writeAll("_ = ");
            try self.emitIdent(elem_param);
            try self.w.writeAll(";\n");
        }
        if ((try self.emitStmtsWithRest(lam.body.stmts, lam.body.tail)) == null) {
            if (lam.body.tail) |t| try self.emitTailStmt(t);
        }
        for (rec.fields, 0..) |f, fi| {
            if (!usage.writes[fi]) continue;
            try self.writeIndent();
            if (is_phys_aosoa) {
                try self.w.print("__st_{d}.", .{slbl});
                try self.emitIdent(f.name);
                try self.w.print("[__sl_{d}] = __el_{d}.", .{ slbl, id });
            } else {
                try self.w.print("__col_{d}.", .{id});
                try self.emitIdent(f.name);
                try self.w.print("[{s}] = __el_{d}.", .{ idx_expr, id });
            }
            try self.emitIdent(f.name);
            try self.w.writeAll(";\n");
        }
    } else {
        if (is_phys_soa or is_phys_aosoa) {
            try self.writeIndent();
            try self.w.print("var __el_{d} = __col_{d}.get({s});\n", .{ id, id, idx_expr });
            try self.writeIndent();
            try self.w.writeAll("const ");
            try self.emitIdent(elem_param);
            try self.w.print(" = &__el_{d};\n", .{id});
        } else {
            try self.writeIndent();
            try self.w.writeAll("const ");
            try self.emitIdent(elem_param);
            try self.w.print(" = &__col_{d}[{s}];\n", .{ id, idx_expr });
        }
        if (!self.blockMentionsIdent(&lam.body, elem_param)) {
            try self.writeIndent();
            try self.w.writeAll("_ = ");
            try self.emitIdent(elem_param);
            try self.w.writeAll(";\n");
        }
        if ((try self.emitStmtsWithRest(lam.body.stmts, lam.body.tail)) == null) {
            if (lam.body.tail) |t| try self.emitTailStmt(t);
        }
        if (is_phys_soa or is_phys_aosoa) {
            try self.writeIndent();
            try self.w.print("__col_{d}.set({s}, __el_{d});\n", .{ id, idx_expr, id });
        }
    }
    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeAll("}\n");
}


pub fn emitCollectionFoldStep(
    self: *Emitter,
    id: usize,
    pipe: CollectionPipeline,
    elem_ridx_opt: ?usize,
    is_phys_soa: bool,
    is_phys_aosoa: bool,
    aosoa_tw: usize,
    idx_expr: []const u8,
) Io.Writer.Error!void {
    const rec_opt: ?*const sema.CheckedRecord = if (elem_ridx_opt) |ri|
        (if (ri < self.checked.records.len) &self.checked.records[ri] else null)
    else
        null;
    if ((is_phys_soa or is_phys_aosoa) and rec_opt != null and !recordHasPackedFields(rec_opt.?) and
        pipe.fold_arg.?.* == .lambda and pipe.fold_arg.?.lambda.params.len == 2)
    {
        const rec = rec_opt.?;
        const lam = pipe.fold_arg.?.lambda;
        const elem_param = self.sourceOf(lam.params[1].name);
        const usage = self.collectBlockFieldUsage(rec, elem_param, &lam.body);
        if (!usage.whole_escaped) {
            const flbl = self.nextLabel();
            try self.writeIndent();
            try self.w.writeAll("{\n");
            self.indent += 1;
            if (is_phys_aosoa) {
                try self.writeIndent();
                try self.w.print("const __fi_{d}: usize = __col_{d}.base_elem + ({s});\n", .{ flbl, id, idx_expr });
                try self.writeIndent();
                try self.w.print("const __ft_{d} = &__col_{d}.tiles[__fi_{d} / {d}];\n", .{ flbl, id, flbl, aosoa_tw });
                try self.writeIndent();
                try self.w.print("const __fl_{d}: usize = __fi_{d} % {d};\n", .{ flbl, flbl, aosoa_tw });
            }
            try self.writeIndent();
            try self.w.print("var __fel_{d}: ", .{flbl});
            try self.emitIdent(rec.name);
            try self.w.writeAll(" = undefined;\n");
            for (rec.fields, 0..) |f, fi| {
                if (!usage.reads[fi]) continue;
                try self.writeIndent();
                try self.w.print("__fel_{d}.", .{flbl});
                try self.emitIdent(f.name);
                if (is_phys_aosoa) {
                    try self.w.print(" = __ft_{d}.", .{flbl});
                    try self.emitIdent(f.name);
                    try self.w.print("[__fl_{d}];\n", .{flbl});
                } else {
                    try self.w.print(" = __col_{d}.", .{id});
                    try self.emitIdent(f.name);
                    try self.w.print("[{s}];\n", .{idx_expr});
                }
            }
            try self.writeIndent();
            try self.w.print("__acc_{d} = aethelCall(", .{id});
            try self.emitExpr(pipe.fold_arg.?);
            try self.w.print(", .{{ __acc_{d}, __fel_{d} }});\n", .{ id, flbl });
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
            return;
        }
    }
    try self.writeIndent();
    try self.w.print("__acc_{d} = aethelCall(", .{id});
    try self.emitExpr(pipe.fold_arg.?);
    if (is_phys_soa or is_phys_aosoa) {
        try self.w.print(", .{{ __acc_{d}, __col_{d}.get({s}) }});\n", .{ id, id, idx_expr });
    } else {
        try self.w.print(", .{{ __acc_{d}, __col_{d}[{s}] }});\n", .{ id, id, idx_expr });
    }
}


pub fn emitCollectionPipeline(
    self: *Emitter,
    full_expr: ?*const ast.Expr,
    pipe: CollectionPipeline,
    need_value: bool,
) Io.Writer.Error!void {
    const recv_ty = self.checked.exprType(pipe.base);
    var tile_width: ?usize = null;
    var elem_ridx_opt: ?usize = null;
    if (recv_ty) |rt| {
        const ridx_opt: ?usize = switch (rt.*) {
            .collection => |c| c.elem_record,
            .vec => |v| v.elem_record,
            .slice => |s| if (s.elem.* == .record) s.elem.record else null,
            .view => |v| switch (v.target.*) {
                .collection => |c| c.elem_record,
                .vec => |vc| vc.elem_record,
                .slice => |s| if (s.elem.* == .record) s.elem.record else null,
                .record => |ri| ri,
                else => null,
            },
            .path_borrow => |pb| switch (pb.base.*) {
                .collection => |c| c.elem_record,
                .vec => |vc| vc.elem_record,
                .slice => |s| if (s.elem.* == .record) s.elem.record else null,
                .record => |ri| ri,
                else => null,
            },
            else => null,
        };
        elem_ridx_opt = ridx_opt;
        if (ridx_opt) |ridx| {
            if (ridx < self.checked.records.len) {
                if (self.checked.records[ridx].collection_layout) |cl| {
                    switch (cl) {
                        .aosoa => |w| tile_width = w,
                        .soa => {
                            if (pipe.map_stages.len > 0 and
                                self.collectSimdMultiLambda(&self.checked.records[ridx], pipe.map_stages) != null)
                            {
                                tile_width = 8;
                            }
                        },
                        else => {},
                    }
                }
            }
        }
    }
    const elem_ptr_ty: ?*const sema.Ty = if (elem_ridx_opt) |ri| blk: {
        const rec_ty = self.alloc.create(sema.Ty) catch break :blk null;
        rec_ty.* = .{ .record = ri };
        const ptr_ty = self.alloc.create(sema.Ty) catch break :blk null;
        ptr_ty.* = .{ .view = .{ .mode = .exclusive, .target = rec_ty, .target_record = ri } };
        break :blk ptr_ty;
    } else null;

    const id = self.nextLabel();
    const is_fold = pipe.fold_arg != null;
    const returns_val = is_fold or need_value;
    const fold_res_ty: ?*const sema.Ty = if (is_fold and full_expr != null) self.checked.exprType(full_expr.?) else null;
    const simd_fold_opt: ?SimdFoldSpec = if (is_fold and elem_ridx_opt != null)
        self.detectSimdWrapAddFold(elem_ridx_opt, pipe, fold_res_ty)
    else
        null;
    if (tile_width == null and simd_fold_opt != null and elem_ridx_opt != null) {
        if (self.checked.records[elem_ridx_opt.?].collection_layout) |cl| {
            if (cl == .soa) tile_width = 8;
        }
    }

    if (returns_val) {
        try self.w.print("blk_{d}: {{\n", .{id});
    } else {
        try self.w.writeAll("{\n");
    }
    self.indent += 1;

    if (pipe.map_stages.len >= 2 or is_fold) {
        try self.writeIndent();
        try self.w.print("// Categorical fusion: {d} map_in_place stage(s){s} fused into 1 pass\n", .{
            pipe.map_stages.len,
            if (is_fold) " + fold deforestation" else "",
        });
    }

    const elem_bk: ?BackingKind = if (elem_ridx_opt) |ri|
        (if (ri < self.checked.records.len) recordBackingKind(&self.checked.records[ri]) else null)
    else
        null;
    const is_phys_soa = elem_bk != null and elem_bk.? == .soa;
    const is_phys_aosoa = elem_bk != null and elem_bk.? == .aosoa;
    const is_vec_base = self.isVecTyOrViewToVec(recv_ty);
    const returns_vec_raw = is_vec_base and !is_fold and need_value;

    try self.writeIndent();
    if (returns_vec_raw) {
        try self.w.print("var __raw_{d} = ", .{id});
        try self.emitCoercedExpr(pipe.base, recv_ty.?);
        try self.w.writeAll(";\n");
        try self.writeIndent();
        try self.w.print("const __col_{d} = __raw_{d}.", .{ id, id });
        if (is_phys_soa or is_phys_aosoa) {
            try self.w.writeAll(if (pipe.map_stages.len > 0) "mutView()" else "asView()");
        } else {
            try self.w.writeAll(if (pipe.map_stages.len > 0) "mutSlice()" else "asSlice()");
        }
        try self.w.writeAll(";\n");
    } else if (is_vec_base) {
        try self.w.print("const __col_{d} = (", .{id});
        try self.emitExpr(pipe.base);
        try self.w.writeAll(").");
        if (is_phys_soa or is_phys_aosoa) {
            try self.w.writeAll(if (pipe.map_stages.len > 0) "mutView()" else "asView()");
        } else {
            try self.w.writeAll(if (pipe.map_stages.len > 0) "mutSlice()" else "asSlice()");
        }
        try self.w.writeAll(";\n");
    } else {
        try self.w.print("const __col_{d} = ", .{id});
        try self.emitExpr(pipe.base);
        try self.w.writeAll(";\n");
    }

    if (is_fold) {
        try self.writeIndent();
        try self.w.print("var __acc_{d}", .{id});
        if (fold_res_ty != null and fold_res_ty.?.* != .err) {
            try self.w.writeAll(": ");
            try self.emitTy(fold_res_ty.?);
        }
        try self.w.writeAll(" = ");
        if (fold_res_ty != null and fold_res_ty.?.* != .err) {
            try self.emitCoercedExpr(pipe.fold_init.?, fold_res_ty.?);
        } else {
            try self.emitExpr(pipe.fold_init.?);
        }
        try self.w.writeAll(";\n");
    }

    if (tile_width) |tw| {
        const raw_simd_fields: ?[]SimdFieldEntry = if (tw >= 2 and elem_ridx_opt != null and pipe.map_stages.len > 0)
            self.collectSimdMultiLambda(&self.checked.records[elem_ridx_opt.?], pipe.map_stages)
        else
            null;
        const active_fold_simd: ?SimdFoldSpec = if (tw >= 2 and simd_fold_opt != null and (pipe.map_stages.len == 0 or raw_simd_fields != null))
            simd_fold_opt
        else
            null;
        const simd_fields_opt: ?[]SimdFieldEntry = if (pipe.map_stages.len == 0)
            (if (active_fold_simd) |sf| self.mergeSimdFieldEntries(null, sf.fields) else null)
        else if (raw_simd_fields != null and active_fold_simd != null)
            self.mergeSimdFieldEntries(raw_simd_fields, active_fold_simd.?.fields)
        else
            raw_simd_fields;

        if (active_fold_simd) |af| {
            try self.writeIndent();
            try self.w.print("var __vacc_{d}: @Vector({d}, ", .{ id, tw });
            try self.emitTy(af.acc_ty);
            try self.w.writeAll(") = @splat(0);\n");
        }

        if (pipe.map_stages.len <= 1 and simd_fields_opt != null) {
            try self.writeIndent();
            if (is_phys_aosoa) {
                try self.w.print("// @layout(aosoa({d})): L1-cache tiled 64B-aligned @Vector({d}, T) SIMD pass\n", .{ tw, tw });
            } else {
                try self.w.print("// @layout(soa): @Vector({d}, T) SIMD pass over contiguous columns\n", .{tw});
            }
        } else if (pipe.map_stages.len >= 1) {
            try self.writeIndent();
            if (is_phys_aosoa) {
                try self.w.print("// @layout(aosoa({d})): L1-cache tiled loop (tile_width = {d})\n", .{ tw, tw });
            } else {
                try self.w.print("// @layout(soa): @Vector({d}, T) fused SIMD loop\n", .{tw});
            }
        }

        try self.writeIndent();
        try self.w.print("var __tile_{d}: usize = 0;\n", .{id});
        if (is_phys_aosoa) {
            try self.writeIndent();
            try self.w.print("if (__col_{d}.base_elem % {d} == 0) {{\n", .{ id, tw });
            self.indent += 1;
        }
        try self.writeIndent();
        try self.w.print("while (__tile_{d} + {d} <= __col_{d}.len) : (__tile_{d} += {d}) {{\n", .{ id, tw, id, id, tw });
        self.indent += 1;

        if (simd_fields_opt) |simd_fields| {
            for (simd_fields) |sf| {
                try self.writeIndent();
                try self.w.writeAll(if (sf.written) "var " else "const ");
                try self.w.print("__vec_{d}_", .{id});
                try self.emitIdent(sf.name);
                try self.w.print(": @Vector({d}, ", .{tw});
                try self.emitTy(sf.ty);
                if (sf.read) {
                    if (is_phys_aosoa) {
                        try self.w.print(") = __col_{d}.tiles[(__col_{d}.base_elem + __tile_{d}) / {d}].", .{ id, id, id, tw });
                        try self.emitIdent(sf.name);
                        try self.w.writeAll(";\n");
                    } else if (is_phys_soa) {
                        try self.w.print(") = __col_{d}.", .{id});
                        try self.emitIdent(sf.name);
                        try self.w.print("[__tile_{d}..][0..{d}].*;\n", .{ id, tw });
                    } else {
                        const ld_lbl = self.nextLabel();
                        try self.w.print(") = blk_{d}: {{\n", .{ld_lbl});
                        self.indent += 1;
                        try self.writeIndent();
                        try self.w.print("var __buf_{d}: [{d}]", .{ ld_lbl, tw });
                        try self.emitTy(sf.ty);
                        try self.w.writeAll(" align(64) = undefined;\n");
                        try self.writeIndent();
                        try self.w.print("inline for (0..{d}) |__li| __buf_{d}[__li] = __col_{d}[__tile_{d} + __li].", .{ tw, ld_lbl, id, id });
                        try self.emitIdent(sf.name);
                        try self.w.writeAll(";\n");
                        try self.writeIndent();
                        try self.w.print("break :blk_{d} __buf_{d};\n", .{ ld_lbl, ld_lbl });
                        self.indent -= 1;
                        try self.writeIndent();
                        try self.w.writeAll("};\n");
                    }
                } else {
                    try self.w.writeAll(") = undefined;\n");
                }
            }

            for (pipe.map_stages, 0..) |lam_expr, stage_idx| {
                const lam = lam_expr.lambda;
                const elem_param = if (lam.params.len > 0) self.sourceOf(lam.params[0].name) else "__elem";
                var simd_locals: std.ArrayList(SimdLocalVar) = .empty;
                for (lam.body.stmts, 0..) |st, si| {
                    switch (st) {
                        .let_stmt => |ls| {
                            const lname = self.sourceOf(ls.pattern.ident.name);
                            const lty = self.checked.letType(ls.span.start) orelse self.checked.exprType(ls.value).?;
                            const is_mut_loc = ls.mutable or ls.pattern.ident.mutable;
                            try self.writeIndent();
                            try self.w.writeAll(if (is_mut_loc) "var " else "const ");
                            try self.w.print("__vloc_{d}_{d}_", .{ id, stage_idx });
                            try self.emitIdent(lname);
                            try self.w.print(": @Vector({d}, ", .{tw});
                            try self.emitTy(lty);
                            try self.w.writeAll(") = ");
                            try self.emitSimdStageExpr(id, stage_idx, tw, elem_param, simd_locals.items, ls.value, lty);
                            try self.w.writeAll(";\n");
                            if (is_mut_loc and !self.stmtsMutateOrBorrowIdent(lam.body.stmts[si + 1 ..], null, lname)) {
                                try self.writeIndent();
                                try self.w.print("_ = &__vloc_{d}_{d}_", .{ id, stage_idx });
                                try self.emitIdent(lname);
                                try self.w.writeAll(";\n");
                            } else if (!is_mut_loc and !self.stmtsMentionIdent(lam.body.stmts[si + 1 ..], null, lname)) {
                                try self.writeIndent();
                                try self.w.print("_ = __vloc_{d}_{d}_", .{ id, stage_idx });
                                try self.emitIdent(lname);
                                try self.w.writeAll(";\n");
                            }
                            simd_locals.append(self.alloc, .{ .name = lname, .ty = lty }) catch {};
                        },
                        .assign_stmt => |asg| {
                            var lhs_ty: *const sema.Ty = undefined;
                            try self.writeIndent();
                            if (asg.target.* == .field) {
                                const fname = self.sourceOf(asg.target.field.name);
                                const fi = findRecordFieldIdx(&self.checked.records[elem_ridx_opt.?], fname).?;
                                lhs_ty = self.checked.records[elem_ridx_opt.?].fields[fi].ty;
                                if (asg.op == .div_assign and lhs_ty.isInteger() != null) {
                                    try self.w.print("__vec_{d}_", .{id});
                                    try self.emitIdent(fname);
                                    try self.w.print(" = @divTrunc(__vec_{d}_", .{id});
                                    try self.emitIdent(fname);
                                    try self.w.writeAll(", ");
                                    try self.emitSimdStageExpr(id, stage_idx, tw, elem_param, simd_locals.items, asg.value, lhs_ty);
                                    try self.w.writeAll(");\n");
                                    continue;
                                }
                                try self.w.print("__vec_{d}_", .{id});
                                try self.emitIdent(fname);
                            } else {
                                const lname = self.sourceOf(asg.target.ident);
                                for (simd_locals.items) |lv| {
                                    if (std.mem.eql(u8, lv.name, lname)) {
                                        lhs_ty = lv.ty;
                                        break;
                                    }
                                }
                                if (asg.op == .div_assign and lhs_ty.isInteger() != null) {
                                    try self.w.print("__vloc_{d}_{d}_", .{ id, stage_idx });
                                    try self.emitIdent(lname);
                                    try self.w.print(" = @divTrunc(__vloc_{d}_{d}_", .{ id, stage_idx });
                                    try self.emitIdent(lname);
                                    try self.w.writeAll(", ");
                                    try self.emitSimdStageExpr(id, stage_idx, tw, elem_param, simd_locals.items, asg.value, lhs_ty);
                                    try self.w.writeAll(");\n");
                                    continue;
                                }
                                try self.w.print("__vloc_{d}_{d}_", .{ id, stage_idx });
                                try self.emitIdent(lname);
                            }
                            try self.w.print(" {s} ", .{asg.op.symbol()});
                            try self.emitSimdStageExpr(id, stage_idx, tw, elem_param, simd_locals.items, asg.value, lhs_ty);
                            try self.w.writeAll(";\n");
                        },
                        .expr_stmt => |es| {
                            if (es.expr.* == .if_expr) {
                                try self.emitSimdIfPredication(id, stage_idx, tw, elem_param, simd_locals.items, &self.checked.records[elem_ridx_opt.?], es.expr.if_expr);
                            }
                        },
                        else => {},
                    }
                }
                if (lam.body.tail) |tail| {
                    if (tail.* == .if_expr) {
                        try self.emitSimdIfPredication(id, stage_idx, tw, elem_param, simd_locals.items, &self.checked.records[elem_ridx_opt.?], tail.if_expr);
                    }
                }
            }

            if (is_phys_aosoa) {
                for (simd_fields) |sf| {
                    if (!sf.written) continue;
                    try self.writeIndent();
                    try self.w.print("__col_{d}.tiles[(__col_{d}.base_elem + __tile_{d}) / {d}].", .{ id, id, id, tw });
                    try self.emitIdent(sf.name);
                    try self.w.print(" = @as([{d}]", .{tw});
                    try self.emitTy(sf.ty);
                    try self.w.print(", __vec_{d}_", .{id});
                    try self.emitIdent(sf.name);
                    try self.w.writeAll(");\n");
                }
                if (active_fold_simd) |af| {
                    try self.writeIndent();
                    try self.w.print("__vacc_{d} +%= ", .{id});
                    try self.emitSimdStageExpr(id, 0, tw, af.elem_param, &.{}, af.expr, af.acc_ty);
                    try self.w.writeAll(";\n");
                } else if (is_fold) {
                    try self.writeIndent();
                    try self.w.print("inline for (0..{d}) |__li| {{\n", .{tw});
                    self.indent += 1;
                    const fold_idx_s = std.fmt.allocPrint(self.alloc, "__tile_{d} + __li", .{id}) catch unreachable;
                    try self.emitCollectionFoldStep(id, pipe, elem_ridx_opt, is_phys_soa, is_phys_aosoa, tw, fold_idx_s);
                    self.indent -= 1;
                    try self.writeIndent();
                    try self.w.writeAll("}\n");
                }
            } else if (is_phys_soa) {
                for (simd_fields) |sf| {
                    if (!sf.written) continue;
                    try self.writeIndent();
                    try self.w.print("__col_{d}.", .{id});
                    try self.emitIdent(sf.name);
                    try self.w.print("[__tile_{d}..][0..{d}].* = @as([{d}]", .{ id, tw, tw });
                    try self.emitTy(sf.ty);
                    try self.w.print(", __vec_{d}_", .{id});
                    try self.emitIdent(sf.name);
                    try self.w.writeAll(");\n");
                }
                if (active_fold_simd) |af| {
                    try self.writeIndent();
                    try self.w.print("__vacc_{d} +%= ", .{id});
                    try self.emitSimdStageExpr(id, 0, tw, af.elem_param, &.{}, af.expr, af.acc_ty);
                    try self.w.writeAll(";\n");
                } else if (is_fold) {
                    try self.writeIndent();
                    try self.w.print("inline for (0..{d}) |__li| {{\n", .{tw});
                    self.indent += 1;
                    const fold_idx_s = std.fmt.allocPrint(self.alloc, "__tile_{d} + __li", .{id}) catch unreachable;
                    try self.emitCollectionFoldStep(id, pipe, elem_ridx_opt, is_phys_soa, is_phys_aosoa, tw, fold_idx_s);
                    self.indent -= 1;
                    try self.writeIndent();
                    try self.w.writeAll("}\n");
                }
            } else {
                if (pipe.map_stages.len > 0) {
                    try self.writeIndent();
                    try self.w.print("inline for (0..{d}) |__li| {{\n", .{tw});
                    self.indent += 1;
                    for (simd_fields) |sf| {
                        if (!sf.written) continue;
                        try self.writeIndent();
                        try self.w.print("__col_{d}[__tile_{d} + __li].", .{ id, id });
                        try self.emitIdent(sf.name);
                        try self.w.print(" = __vec_{d}_", .{id});
                        try self.emitIdent(sf.name);
                        try self.w.writeAll("[__li];\n");
                    }
                    if (is_fold and active_fold_simd == null) {
                        const fold_idx_s = std.fmt.allocPrint(self.alloc, "__tile_{d} + __li", .{id}) catch unreachable;
                        try self.emitCollectionFoldStep(id, pipe, elem_ridx_opt, is_phys_soa, is_phys_aosoa, tw, fold_idx_s);
                    }
                    self.indent -= 1;
                    try self.writeIndent();
                    try self.w.writeAll("}\n");
                }
                if (active_fold_simd) |af| {
                    try self.writeIndent();
                    try self.w.print("__vacc_{d} +%= ", .{id});
                    try self.emitSimdStageExpr(id, 0, tw, af.elem_param, &.{}, af.expr, af.acc_ty);
                    try self.w.writeAll(";\n");
                }
            }
        } else {
            try self.writeIndent();
            try self.w.print("var __lane_{d}: usize = 0;\n", .{id});
            try self.writeIndent();
            try self.w.print("while (__lane_{d} < {d}) : (__lane_{d} += 1) {{\n", .{ id, tw, id });
            self.indent += 1;
            const lane_idx_s = std.fmt.allocPrint(self.alloc, "__tile_{d} + __lane_{d}", .{ id, id }) catch unreachable;
            for (pipe.map_stages) |lam_expr| {
                try self.emitSelectiveCollectionStage(id, elem_ridx_opt, elem_ptr_ty, is_phys_soa, is_phys_aosoa, tw, lam_expr, lane_idx_s);
            }
            if (is_fold) {
                try self.emitCollectionFoldStep(id, pipe, elem_ridx_opt, is_phys_soa, is_phys_aosoa, tw, lane_idx_s);
            }
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
        }

        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("}\n");
        if (is_phys_aosoa) {
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
        }
        if (active_fold_simd != null) {
            try self.writeIndent();
            try self.w.print("__acc_{d} +%= @reduce(.Add, __vacc_{d});\n", .{ id, id });
        }
        try self.writeIndent();
        try self.w.print("while (__tile_{d} < __col_{d}.len) : (__tile_{d} += 1) {{\n", .{ id, id, id });
        self.indent += 1;
        const tail_idx_s = std.fmt.allocPrint(self.alloc, "__tile_{d}", .{id}) catch unreachable;
        for (pipe.map_stages) |lam_expr| {
            try self.emitSelectiveCollectionStage(id, elem_ridx_opt, elem_ptr_ty, is_phys_soa, is_phys_aosoa, tw, lam_expr, tail_idx_s);
        }
        if (is_fold) {
            try self.emitCollectionFoldStep(id, pipe, elem_ridx_opt, is_phys_soa, is_phys_aosoa, tw, tail_idx_s);
        }
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("}\n");
    } else {
        try self.writeIndent();
        try self.w.print("var __idx_{d}: usize = 0;\n", .{id});
        try self.writeIndent();
        try self.w.print("while (__idx_{d} < __col_{d}.len) : (__idx_{d} += 1) {{\n", .{ id, id, id });
        self.indent += 1;
        const scalar_idx_s = std.fmt.allocPrint(self.alloc, "__idx_{d}", .{id}) catch unreachable;
        for (pipe.map_stages) |lam_expr| {
            try self.emitSelectiveCollectionStage(id, elem_ridx_opt, elem_ptr_ty, is_phys_soa, is_phys_aosoa, 0, lam_expr, scalar_idx_s);
        }
        if (is_fold) {
            try self.emitCollectionFoldStep(id, pipe, elem_ridx_opt, is_phys_soa, is_phys_aosoa, 0, scalar_idx_s);
        }
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("}\n");
    }

    if (is_fold) {
        try self.writeIndent();
        try self.w.print("break :blk_{d} __acc_{d};\n", .{ id, id });
    } else if (returns_vec_raw) {
        try self.writeIndent();
        try self.w.print("break :blk_{d} __raw_{d};\n", .{ id, id });
    } else if (returns_val) {
        try self.writeIndent();
        try self.w.print("break :blk_{d} __col_{d};\n", .{ id, id });
    }
    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeByte('}');
}


pub fn emitSimdStageExpr(
    self: *Emitter,
    loop_id: usize,
    stage_idx: usize,
    tw: usize,
    elem_param: []const u8,
    locals: []const SimdLocalVar,
    expr: *const ast.Expr,
    target_ty: *const sema.Ty,
) Io.Writer.Error!void {
    switch (expr.*) {
        .field => |fld| {
            if (fld.target.* == .ident and std.mem.eql(u8, self.sourceOf(fld.target.ident), elem_param)) {
                try self.w.print("__vec_{d}_", .{loop_id});
                try self.emitIdent(self.sourceOf(fld.name));
                return;
            }
        },
        .ident => |sp| {
            const name = self.sourceOf(sp);
            for (locals) |lv| {
                if (std.mem.eql(u8, lv.name, name)) {
                    try self.w.print("__vloc_{d}_{d}_", .{ loop_id, stage_idx });
                    try self.emitIdent(name);
                    return;
                }
            }
        },
        .unary => |u| {
            if (u.op == .neg) {
                try self.w.writeAll("(-(");
                try self.emitSimdStageExpr(loop_id, stage_idx, tw, elem_param, locals, u.operand, target_ty);
                try self.w.writeAll("))");
                return;
            }
        },
        .binary => |b| {
            if (b.op == .div and target_ty.isInteger() != null) {
                try self.w.writeAll("@divTrunc(");
                try self.emitSimdStageExpr(loop_id, stage_idx, tw, elem_param, locals, b.left, target_ty);
                try self.w.writeAll(", ");
                try self.emitSimdStageExpr(loop_id, stage_idx, tw, elem_param, locals, b.right, target_ty);
                try self.w.writeByte(')');
                return;
            }
            if (b.op == .add or b.op == .sub or b.op == .mul or b.op == .div or
                b.op == .add_wrap or b.op == .sub_wrap or b.op == .mul_wrap)
            {
                try self.w.writeByte('(');
                try self.emitSimdStageExpr(loop_id, stage_idx, tw, elem_param, locals, b.left, target_ty);
                try self.w.print(" {s} ", .{b.op.symbol()});
                try self.emitSimdStageExpr(loop_id, stage_idx, tw, elem_param, locals, b.right, target_ty);
                try self.w.writeByte(')');
                return;
            }
        },
        .cast => |c| {
            const src_ty = self.checked.exprType(c.expr) orelse blk: {
                if (c.expr.* == .field and c.expr.field.target.* == .ident) {
                    const ridx_c = self.findCheckedRecordIndex(self.sourceOf(c.expr.field.target.ident));
                    _ = ridx_c;
                }
                break :blk target_ty;
            };
            try self.w.print("@as(@Vector({d}, ", .{tw});
            try self.emitTy(target_ty);
            try self.w.writeAll("), @intCast(");
            try self.emitSimdStageExpr(loop_id, stage_idx, tw, elem_param, locals, c.expr, src_ty);
            try self.w.writeAll("))");
            return;
        },
        .if_expr => |ie| {
            const cmp_ty = self.checked.exprType(ie.cond.binary.left) orelse
                self.checked.exprType(ie.cond.binary.right) orelse target_ty;
            try self.w.writeAll("@select(");
            try self.emitTy(target_ty);
            try self.w.writeAll(", (");
            try self.emitSimdStageExpr(loop_id, stage_idx, tw, elem_param, locals, ie.cond.binary.left, cmp_ty);
            try self.w.print(" {s} ", .{ie.cond.binary.op.symbol()});
            try self.emitSimdStageExpr(loop_id, stage_idx, tw, elem_param, locals, ie.cond.binary.right, cmp_ty);
            try self.w.writeAll("), ");
            try self.emitSimdStageExpr(loop_id, stage_idx, tw, elem_param, locals, ie.then_block.tail.?, target_ty);
            try self.w.writeAll(", ");
            try self.emitSimdStageExpr(loop_id, stage_idx, tw, elem_param, locals, ie.else_branch.?.block.tail.?, target_ty);
            try self.w.writeByte(')');
            return;
        },
        else => {},
    }
    try self.w.print("@as(@Vector({d}, ", .{tw});
    try self.emitTy(target_ty);
    try self.w.writeAll("), @splat(");
    try self.emitCoercedExpr(expr, target_ty);
    try self.w.writeAll("))");
}


pub fn emitOptionResultCombinator(
    self: *Emitter,
    call_expr: ?*const ast.Expr,
    cname: []const u8,
    recv_expr: *const ast.Expr,
    recv_ty: *const sema.Ty,
    arg_val: *const ast.Expr,
) Io.Writer.Error!void {
    const res_ty: ?*const sema.Ty = if (call_expr) |ce| self.checked.exprType(ce) else null;
    const lbl = self.nextLabel();
    if (recv_ty.* == .option) {
        const inner_ty = recv_ty.option;
        if (std.mem.eql(u8, cname, "unwrap_or")) {
            try self.w.writeByte('(');
            try @import("expr.zig").emitOptionValue(self, recv_expr);
            try self.w.writeAll(" orelse ");
            try self.emitCoercedExpr(arg_val, inner_ty);
            try self.w.writeByte(')');
            return;
        }
        if (std.mem.eql(u8, cname, "map")) {
            const out_inner: ?*const sema.Ty = if (res_ty != null and res_ty.?.* == .option) res_ty.?.option else null;
            try self.w.print("blk_{d}: {{\n", .{lbl});
            self.indent += 1;
            try self.writeIndent();
            try self.w.writeAll("if (");
            try @import("expr.zig").emitOptionValue(self, recv_expr);
            try self.w.print(") |__val_{d}| {{\n", .{lbl});
            self.indent += 1;
            try self.writeIndent();
            try self.w.print("break :blk_{d} ", .{lbl});
            if (@import("types.zig").isOptionalIdentity(res_ty)) {
                try self.emitTy(res_ty.?);
                try self.w.writeAll(".some(");
            } else {
                try self.w.writeAll("@as(?");
                if (out_inner != null and out_inner.?.* != .err) {
                    try self.emitTy(out_inner.?);
                } else {
                    try self.w.print("@TypeOf(aethelCall(", .{});
                    try self.emitExpr(arg_val);
                    try self.w.print(", .{{ __val_{d} }}))", .{lbl});
                }
                try self.w.writeAll(", ");
            }
            try self.w.writeAll("aethelCall(");
            try self.emitExpr(arg_val);
            try self.w.print(", .{{ __val_{d} }}));\n", .{lbl});
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("} else {\n");
            self.indent += 1;
            try self.writeIndent();
            try self.w.print("break :blk_{d} ", .{lbl});
            try @import("expr.zig").emitNone(self, res_ty);
            try self.w.writeAll(";\n");
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeByte('}');
            return;
        }
        if (std.mem.eql(u8, cname, "and_then")) {
            try self.w.print("blk_{d}: {{\n", .{lbl});
            self.indent += 1;
            try self.writeIndent();
            try self.w.writeAll("if (");
            try @import("expr.zig").emitOptionValue(self, recv_expr);
            try self.w.print(") |__val_{d}| {{\n", .{lbl});
            self.indent += 1;
            try self.writeIndent();
            try self.w.print("break :blk_{d} aethelCall(", .{lbl});
            try self.emitExpr(arg_val);
            try self.w.print(", .{{ __val_{d} }});\n", .{lbl});
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("} else {\n");
            self.indent += 1;
            try self.writeIndent();
            try self.w.print("break :blk_{d} ", .{lbl});
            try @import("expr.zig").emitNone(self, res_ty);
            try self.w.writeAll(";\n");
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeByte('}');
            return;
        }
        if (std.mem.eql(u8, cname, "ok_or")) {
            const err_ty: ?*const sema.Ty = if (res_ty != null and res_ty.?.* == .result) res_ty.?.result.err else self.checked.exprType(arg_val);
            try self.w.print("blk_{d}: {{\n", .{lbl});
            self.indent += 1;
            try self.writeIndent();
            try self.w.writeAll("if (");
            try @import("expr.zig").emitOptionValue(self, recv_expr);
            try self.w.print(") |__val_{d}| {{\n", .{lbl});
            self.indent += 1;
            try self.writeIndent();
            try self.w.print("break :blk_{d} ", .{lbl});
            if (res_ty != null and res_ty.?.* == .result) try self.emitTy(res_ty.?);
            try self.w.print("{{ .Ok = __val_{d} }};\n", .{lbl});
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("} else {\n");
            self.indent += 1;
            try self.writeIndent();
            try self.w.print("break :blk_{d} ", .{lbl});
            if (res_ty != null and res_ty.?.* == .result) try self.emitTy(res_ty.?);
            try self.w.writeAll("{ .Err = ");
            if (err_ty != null and err_ty.?.* != .err) {
                try self.emitCoercedExpr(arg_val, err_ty.?);
            } else {
                try self.emitExpr(arg_val);
            }
            try self.w.writeAll(" };\n");
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeByte('}');
            return;
        }
    }
    if (recv_ty.* == .result) {
        const ok_ty = recv_ty.result.ok;
        if (std.mem.eql(u8, cname, "unwrap_or")) {
            try self.w.print("blk_{d}: {{\n", .{lbl});
            self.indent += 1;
            try self.writeIndent();
            try self.w.writeAll("switch (");
            try self.emitExpr(recv_expr);
            try self.w.writeAll(") {\n");
            self.indent += 1;
            try self.writeIndent();
            try self.w.print(".Ok => |__val_{d}| break :blk_{d} __val_{d},\n", .{ lbl, lbl, lbl });
            try self.writeIndent();
            try self.w.print(".Err => break :blk_{d} ", .{lbl});
            try self.emitCoercedExpr(arg_val, ok_ty);
            try self.w.writeAll(",\n");
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeByte('}');
            return;
        }
        if (std.mem.eql(u8, cname, "map")) {
            try self.w.print("blk_{d}: {{\n", .{lbl});
            self.indent += 1;
            try self.writeIndent();
            try self.w.writeAll("switch (");
            try self.emitExpr(recv_expr);
            try self.w.writeAll(") {\n");
            self.indent += 1;
            try self.writeIndent();
            try self.w.print(".Ok => |__val_{d}| break :blk_{d} ", .{ lbl, lbl });
            if (res_ty != null and res_ty.?.* == .result) try self.emitTy(res_ty.?);
            try self.w.writeAll("{ .Ok = aethelCall(");
            try self.emitExpr(arg_val);
            try self.w.print(", .{{ __val_{d} }}) }},\n", .{lbl});
            try self.writeIndent();
            try self.w.print(".Err => |__err_{d}| break :blk_{d} ", .{ lbl, lbl });
            if (res_ty != null and res_ty.?.* == .result) try self.emitTy(res_ty.?);
            try self.w.print("{{ .Err = __err_{d} }},\n", .{lbl});
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeByte('}');
            return;
        }
        if (std.mem.eql(u8, cname, "and_then")) {
            try self.w.print("blk_{d}: {{\n", .{lbl});
            self.indent += 1;
            try self.writeIndent();
            try self.w.writeAll("switch (");
            try self.emitExpr(recv_expr);
            try self.w.writeAll(") {\n");
            self.indent += 1;
            try self.writeIndent();
            try self.w.print(".Ok => |__val_{d}| break :blk_{d} aethelCall(", .{ lbl, lbl });
            try self.emitExpr(arg_val);
            try self.w.print(", .{{ __val_{d} }}),\n", .{lbl});
            try self.writeIndent();
            try self.w.print(".Err => |__err_{d}| break :blk_{d} ", .{ lbl, lbl });
            if (res_ty != null and res_ty.?.* == .result) try self.emitTy(res_ty.?);
            try self.w.print("{{ .Err = __err_{d} }},\n", .{lbl});
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeByte('}');
            return;
        }
    }
}


pub fn emitFusedMapUnwrapOr(
    self: *Emitter,
    full_expr: *const ast.Expr,
    base_expr: *const ast.Expr,
    base_ty: *const sema.Ty,
    map_fn: *const ast.Expr,
    default_expr: *const ast.Expr,
) Io.Writer.Error!void {
    const lbl = self.nextLabel();
    const out_ty = self.checked.exprType(full_expr);
    try self.w.print("blk_{d}: {{\n", .{lbl});
    self.indent += 1;
    try self.writeIndent();
    if (base_ty.* == .option) {
        try self.w.writeAll("// Categorical fusion: Option.map |> unwrap_or\n");
        try self.writeIndent();
        try self.w.writeAll("if (");
        try @import("expr.zig").emitOptionValue(self, base_expr);
        try self.w.print(") |__val_{d}| {{\n", .{lbl});
        self.indent += 1;
        try self.writeIndent();
        try self.w.print("break :blk_{d} aethelCall(", .{lbl});
        try self.emitExpr(map_fn);
        try self.w.print(", .{{ __val_{d} }});\n", .{lbl});
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("} else {\n");
        self.indent += 1;
        try self.writeIndent();
        try self.w.print("break :blk_{d} ", .{lbl});
        if (out_ty != null and out_ty.?.* != .err) {
            try self.emitCoercedExpr(default_expr, out_ty.?);
        } else {
            try self.emitExpr(default_expr);
        }
        try self.w.writeAll(";\n");
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("}\n");
    } else {
        try self.w.writeAll("// Categorical fusion: Result.map |> unwrap_or\n");
        try self.writeIndent();
        try self.w.writeAll("switch (");
        try self.emitExpr(base_expr);
        try self.w.writeAll(") {\n");
        self.indent += 1;
        try self.writeIndent();
        try self.w.print(".Ok => |__val_{d}| break :blk_{d} aethelCall(", .{ lbl, lbl });
        try self.emitExpr(map_fn);
        try self.w.print(", .{{ __val_{d} }}),\n", .{lbl});
        try self.writeIndent();
        try self.w.print(".Err => break :blk_{d} ", .{lbl});
        if (out_ty != null and out_ty.?.* != .err) {
            try self.emitCoercedExpr(default_expr, out_ty.?);
        } else {
            try self.emitExpr(default_expr);
        }
        try self.w.writeAll(",\n");
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("}\n");
    }
    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeByte('}');
}

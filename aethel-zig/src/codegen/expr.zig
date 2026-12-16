const isOptionalIdentity = @import("types.zig").isOptionalIdentity;

pub fn emitNone(self: *Emitter, ty: ?*const sema.Ty) Io.Writer.Error!void {
    if (isOptionalIdentity(ty)) {
        try self.emitTy(ty.?);
        try self.w.writeAll(".none()");
    } else {
        try self.w.writeAll("null");
    }
}

pub fn emitOptionValue(self: *Emitter, expr: *const ast.Expr) Io.Writer.Error!void {
    const packed_id = isOptionalIdentity(self.checked.exprType(expr));
    if (packed_id) try self.w.writeByte('(');
    try self.emitExpr(expr);
    if (packed_id) try self.w.writeAll(").get()");
}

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
const isSimdCmpOp = Emitter.isSimdCmpOp;

pub fn isVoidTy(ty: *const sema.Ty) bool {
    return switch (ty.*) {
        .unit, .err => true,
        .tuple => |elems| elems.len == 0,
        else => false,
    };
}


pub fn isVoidExpr(self: *const Emitter, expr: *const ast.Expr) bool {
    if (self.checked.exprType(expr)) |ty| {
        if (isVoidTy(ty)) return true;
        return false;
    }
    return switch (expr.*) {
        .fork_expr => true,
        .block => |b| if (b.tail) |t| self.isVoidExpr(t) else true,
        else => false,
    };
}

/// Emits statements in order. If a `use ... <-` statement is reached, the remaining
/// statements and the tail are its desugared continuation: a void result is emitted
/// here as a discard, otherwise nothing is emitted and the statement is returned so
/// the caller can emit the value where the block tail would go.

pub fn emitStmtsWithRest(self: *Emitter, stmts: []const ast.Stmt, tail: ?*const ast.Expr) Io.Writer.Error!?*const ast.Stmt {
    for (stmts, 0..) |*st, idx| {
        if (st.* == .use_stmt) {
            if (self.useResultIsVoid(st)) {
                try self.writeIndent();
                try self.w.writeAll("_ = ");
                try self.emitUseValueExpr(st);
                try self.w.writeAll(";\n");
            }
            return st;
        }
        try self.emitStmt(st, stmts[idx + 1 ..], tail);
    }
    return null;
}


pub fn useResultIsVoid(self: *Emitter, stmt: *const ast.Stmt) bool {
    const ty = self.checked.use_result_types.get(stmt) orelse return true;
    return isVoidTy(ty);
}


pub fn emitUseValueExpr(self: *Emitter, stmt: *const ast.Stmt) Io.Writer.Error!void {
    if (self.checked.use_desugared_calls.get(stmt)) |call_expr| {
        try self.emitExpr(call_expr);
        return;
    }
    const us = stmt.use_stmt;
    const tres = self.checked.use_bind_resolutions.get(stmt).?;
    const lam = self.checked.use_bind_lambdas.get(stmt).?;
    try self.emitWitnessExpr(tres.kind.trait_method.witness);
    try self.w.writeByte('.');
    try self.emitIdent(tres.kind.trait_method.method_name);
    try self.w.writeByte('(');
    var emitted_any = false;
    for (tres.type_args) |ta| {
        if (emitted_any) try self.w.writeAll(", ");
        emitted_any = true;
        try self.emitTy(ta);
    }
    if (emitted_any) try self.w.writeAll(", ");
    try self.emitExpr(us.expr);
    try self.w.writeAll(", ");
    try self.emitLambdaExpr(lam, &lam.lambda);
    try self.w.writeByte(')');
}


pub fn emitStmt(
    self: *Emitter,
    stmt: *const ast.Stmt,
    rest_stmts: []const ast.Stmt,
    rest_tail: ?*const ast.Expr,
) Io.Writer.Error!void {
    switch (stmt.*) {
        .proof_stmt => return error.WriteFailed,
        .let_stmt => |ls| {
            const lty = self.checked.letType(ls.span.start);
            switch (ls.pattern.*) {
                .ident => |id| {
                    const vname = self.sourceOf(id.name);
                    const is_mut = ls.mutable or id.mutable;
                    if (ls.value.* == .list and lty != null and
                        (lty.?.* == .collection or (lty.?.* == .slice and lty.?.slice.mutable)))
                    {
                        const arr_id = self.nextLabel();
                        const elem_ty = if (lty.?.* == .collection) lty.?.collection.elem_ty else lty.?.slice.elem;
                        if (self.tyBackingKind(lty.?)) |bk| {
                            const rec = &self.checked.records[bk.ridx];
                            const n_elems = ls.value.list.elems.len;
                            try self.writeIndent();
                            try self.w.print("const __init_{d} = [_]", .{arr_id});
                            try self.emitTy(elem_ty);
                            try self.w.writeAll("{ ");
                            for (ls.value.list.elems, 0..) |el, ei| {
                                if (ei > 0) try self.w.writeAll(", ");
                                try self.emitCoercedExpr(el, elem_ty);
                            }
                            try self.w.writeAll(" };\n");
                            switch (bk.kind) {
                                .soa => {
                                    for (rec.fields) |f| {
                                        try self.writeIndent();
                                        if (n_elems == 0) {
                                            try self.w.print("var __col_{d}_{s} = [0]", .{ arr_id, f.name });
                                            try self.emitTy(f.ty);
                                            try self.w.writeAll("{};\n");
                                        } else {
                                            try self.w.print("var __col_{d}_{s}: [{d}]", .{ arr_id, f.name, n_elems });
                                            try self.emitTy(f.ty);
                                            try self.w.print(" align(64) = blk_{d}_{s}: {{\n", .{ arr_id, f.name });
                                            try self.writeIndent();
                                            try self.w.print("    var __ca: [{d}]", .{n_elems});
                                            try self.emitTy(f.ty);
                                            try self.w.writeAll(" align(64) = undefined;\n");
                                            try self.writeIndent();
                                            try self.w.print("    for (0..{d}) |__k| __ca[__k] = __init_{d}[__k].", .{ n_elems, arr_id });
                                            try self.emitIdent(f.name);
                                            try self.w.writeAll(";\n");
                                            try self.writeIndent();
                                            try self.w.print("    break :blk_{d}_{s} __ca;\n", .{ arr_id, f.name });
                                            try self.writeIndent();
                                            try self.w.writeAll("};\n");
                                        }
                                    }
                                    try self.writeIndent();
                                    try self.w.writeAll("const ");
                                    try self.emitIdent(vname);
                                    try self.w.writeAll(": ");
                                    try self.emitTy(lty.?);
                                    try self.w.print(" = .{{ .len = {d}", .{n_elems});
                                    for (rec.fields) |f| {
                                        try self.w.writeAll(", .");
                                        try self.emitIdent(f.name);
                                        try self.w.print(" = __col_{d}_{s}[0..]", .{ arr_id, f.name });
                                    }
                                    try self.w.writeAll(" };\n");
                                },
                                .aosoa => |w| {
                                    const n_tiles = @max(@as(usize, 1), (n_elems + w - 1) / w);
                                    try self.writeIndent();
                                    try self.w.print("var __tiles_{d}: [{d}]__AethelTile_{d}_{s} align(64) = blk_{d}: {{\n", .{ arr_id, n_tiles, w, rec.name, arr_id });
                                    try self.writeIndent();
                                    try self.w.print("    var __ts: [{d}]__AethelTile_{d}_{s} align(64) = undefined;\n", .{ n_tiles, w, rec.name });
                                    if (n_elems > 0) {
                                        try self.writeIndent();
                                        try self.w.print("    for (0..{d}) |__k| {{\n", .{n_elems});
                                        for (rec.fields) |f| {
                                            try self.writeIndent();
                                            try self.w.print("        __ts[__k / {d}].", .{w});
                                            try self.emitIdent(f.name);
                                            try self.w.print("[__k % {d}] = __init_{d}[__k].", .{ w, arr_id });
                                            try self.emitIdent(f.name);
                                            try self.w.writeAll(";\n");
                                        }
                                        try self.writeIndent();
                                        try self.w.writeAll("    }\n");
                                    }
                                    try self.writeIndent();
                                    try self.w.print("    break :blk_{d} __ts;\n", .{arr_id});
                                    try self.writeIndent();
                                    try self.w.writeAll("};\n");
                                    try self.writeIndent();
                                    try self.w.writeAll("const ");
                                    try self.emitIdent(vname);
                                    try self.w.writeAll(": ");
                                    try self.emitTy(lty.?);
                                    try self.w.print(" = .{{ .tiles = __tiles_{d}[0..], .base_elem = 0, .len = {d} }};\n", .{ arr_id, n_elems });
                                },
                                .aos_slice => unreachable,
                            }
                            self.bindScopeVar(vname, lty, false);
                            if (!self.stmtsMentionIdent(rest_stmts, rest_tail, vname)) {
                                try self.writeIndent();
                                try self.w.writeAll("_ = ");
                                try self.emitIdent(vname);
                                try self.w.writeAll(";\n");
                            }
                            return;
                        }
                        const needs_cache_align = blk: {
                            if (lty.?.* == .collection) {
                                if (lty.?.collection.elem_record) |ri| {
                                    if (ri < self.checked.records.len) {
                                        if (self.checked.records[ri].collection_layout) |cl| {
                                            break :blk cl == .aosoa or cl == .soa;
                                        }
                                    }
                                }
                            }
                            break :blk false;
                        };
                        try self.writeIndent();
                        if (needs_cache_align) {
                            try self.w.print("var __arr_{d} align(64) = [_]", .{arr_id});
                        } else {
                            try self.w.print("var __arr_{d} = [_]", .{arr_id});
                        }
                        try self.emitTy(elem_ty);
                        try self.w.writeAll("{ ");
                        for (ls.value.list.elems, 0..) |el, ei| {
                            if (ei > 0) try self.w.writeAll(", ");
                            try self.emitCoercedExpr(el, elem_ty);
                        }
                        try self.w.writeAll(" };\n");
                        try self.writeIndent();
                        try self.w.writeAll("const ");
                        try self.emitIdent(vname);
                        try self.w.writeAll(": ");
                        try self.emitTy(lty.?);
                        try self.w.print(" = __arr_{d}[0..];\n", .{arr_id});
                        self.bindScopeVar(vname, lty, false);
                        if (!self.stmtsMentionIdent(rest_stmts, rest_tail, vname)) {
                            try self.writeIndent();
                            try self.w.writeAll("_ = ");
                            try self.emitIdent(vname);
                            try self.w.writeAll(";\n");
                        }
                        return;
                    }
                    const eff_ty = lty orelse self.checked.exprType(ls.value);
                    const is_owned = isOwnedDynamicTy(eff_ty);
                    const has_mv = is_owned and self.stmtsMayMoveIdent(rest_stmts, rest_tail, vname);
                    const emit_var = (is_mut and (is_owned or self.stmtsMutateOrBorrowIdent(rest_stmts, rest_tail, vname))) or has_mv;
                    const prev_sv = self.lookupScopeVar(vname);
                    const shadowed_zname: ?[]const u8 = if (prev_sv != null or self.findCheckedFn(vname) != null)
                        std.fmt.allocPrint(self.alloc, "{s}__sh_{d}", .{ vname, self.nextLabel() }) catch null
                    else
                        null;
                    try self.writeIndent();
                    try self.w.writeAll(if (emit_var) "var " else "const ");
                    try self.emitIdent(shadowed_zname orelse vname);
                    if (eff_ty) |ty| {
                        if (ty.* != .err and ty.* != .fn_ty) {
                            try self.w.writeAll(": ");
                            try self.emitTy(ty);
                        }
                    }
                    try self.w.writeAll(" = ");
                    if (eff_ty) |ty| {
                        try self.emitCoercedExpr(ls.value, ty);
                    } else {
                        try self.emitExpr(ls.value);
                    }
                    try self.w.writeAll(";\n");
                    self.scope_vars.append(self.alloc, .{
                        .name = vname,
                        .zig_name = shadowed_zname,
                        .ty = eff_ty,
                        .is_mut = emit_var,
                        .is_owned_dyn = is_owned,
                        .has_moved_flag = has_mv,
                    }) catch return error.WriteFailed;
                    if (is_owned) {
                        try self.writeIndent();
                        try self.w.writeAll("defer ");
                        try self.emitBoundIdent(vname);
                        try self.w.writeAll(".deinit();\n");
                        if (emit_var and !has_mv and !self.stmtsMutateOrBorrowIdent(rest_stmts, rest_tail, vname)) {
                            try self.writeIndent();
                            try self.w.writeAll("_ = &");
                            try self.emitBoundIdent(vname);
                            try self.w.writeAll(";\n");
                        }
                        return;
                    }
                    if (!self.stmtsMentionIdent(rest_stmts, rest_tail, vname)) {
                        try self.writeIndent();
                        try self.w.writeAll("_ = ");
                        if (emit_var) try self.w.writeByte('&');
                        try self.emitBoundIdent(vname);
                        try self.w.writeAll(";\n");
                    }
                    return;
                },
                .wildcard => {
                    try self.writeIndent();
                    if (isOwnedDynamicTy(self.checked.exprType(ls.value))) {
                        const dlbl = self.nextLabel();
                        try self.w.print("{{ const __drop_{d} = ", .{dlbl});
                        try self.emitExpr(ls.value);
                        try self.w.print("; __drop_{d}.deinit(); }}\n", .{dlbl});
                    } else if (self.isVoidExpr(ls.value)) {
                        try self.emitExpr(ls.value);
                        try self.w.writeAll(";\n");
                    } else {
                        const dlbl = self.nextLabel();
                        try self.w.print("{{ const __discard_{d} = ", .{dlbl});
                        try self.emitExpr(ls.value);
                        try self.w.print("; _ = __discard_{d}; }}\n", .{dlbl});
                    }
                },
                .tuple => |tp| {
                    const tmp_id = self.nextLabel();
                    try self.writeIndent();
                    try self.w.print("const __tup_{d} = ", .{tmp_id});
                    try self.emitExpr(ls.value);
                    try self.w.writeAll(";\n");
                    for (tp.elems, 0..) |el, ei| {
                        if (el.* == .ident) {
                            const en = self.sourceOf(el.ident.name);
                            const is_el_mut = ls.mutable or el.ident.mutable;
                            try self.writeIndent();
                            try self.w.writeAll(if (is_el_mut) "var " else "const ");
                            try self.emitIdent(en);
                            try self.w.print(" = __tup_{d}[{d}];\n", .{ tmp_id, ei });
                            if (is_el_mut) {
                                if (!self.stmtsMutateOrBorrowIdent(rest_stmts, rest_tail, en)) {
                                    try self.writeIndent();
                                    try self.w.writeAll("_ = &");
                                    try self.emitIdent(en);
                                    try self.w.writeAll(";\n");
                                }
                            } else if (!self.stmtsMentionIdent(rest_stmts, rest_tail, en)) {
                                try self.writeIndent();
                                try self.w.writeAll("_ = ");
                                try self.emitIdent(en);
                                try self.w.writeAll(";\n");
                            }
                        }
                    }
                },
                else => {
                    try self.writeIndent();
                    try self.w.writeAll("_ = ");
                    try self.emitExpr(ls.value);
                    try self.w.writeAll(";\n");
                },
            }
        },
        .use_stmt => {
            // Normally intercepted by emitStmtsWithRest; emit as a discarded value if reached directly.
            try self.writeIndent();
            try self.w.writeAll("_ = ");
            try self.emitUseValueExpr(stmt);
            try self.w.writeAll(";\n");
        },
        .assign_stmt => |asg| {
            const target_ty = self.checked.exprType(asg.target) orelse if (asg.target.* == .ident) blk: {
                if (self.lookupScopeVar(self.sourceOf(asg.target.ident))) |sv| break :blk sv.ty;
                break :blk null;
            } else null;
            if (asg.target.* == .field and asg.target.field.target.* == .index) {
                const ix = asg.target.field.target.index;
                const ix_tty = self.checked.exprType(ix.target);
                const is_vec_tgt = self.isVecTyOrViewToVec(ix_tty);
                if (self.tyBackingKind(ix_tty)) |bk| {
                    const fname = self.sourceOf(asg.target.field.name);
                    switch (bk.kind) {
                        .soa => {
                            try self.writeIndent();
                            if (is_vec_tgt) {
                                try self.w.writeByte('(');
                                if (ix_tty != null and ix_tty.?.* == .tuple and ix.idx.* == .int_lit) {
                try self.w.writeByte('(');
                try self.emitExpr(ix.target);
                try self.w.print(").@\"{s}\"", .{self.sourceOf(ix.idx.int_lit)});
                return;
            }
            try self.emitExpr(ix.target);
                                try self.w.writeAll(").mutView().");
                            } else {
                                if (ix_tty != null and ix_tty.?.* == .tuple and ix.idx.* == .int_lit) {
                try self.w.writeByte('(');
                try self.emitExpr(ix.target);
                try self.w.print(").@\"{s}\"", .{self.sourceOf(ix.idx.int_lit)});
                return;
            }
            try self.emitExpr(ix.target);
                                try self.w.writeByte('.');
                            }
                            try self.emitIdent(fname);
                            try self.w.writeByte('[');
                            try self.emitSliceIndexExpr(ix.idx);
                            try self.w.print("] {s} ", .{asg.op.symbol()});
                            try self.emitAssignmentOperand(asg.value, asg.op, target_ty);
                            try self.w.writeAll(";\n");
                            return;
                        },
                        .aosoa => |w| {
                            const albl = self.nextLabel();
                            try self.writeIndent();
                            if (is_vec_tgt) {
                                try self.w.print("{{ const __ac_{d} = (", .{albl});
                                if (ix_tty != null and ix_tty.?.* == .tuple and ix.idx.* == .int_lit) {
                try self.w.writeByte('(');
                try self.emitExpr(ix.target);
                try self.w.print(").@\"{s}\"", .{self.sourceOf(ix.idx.int_lit)});
                return;
            }
            try self.emitExpr(ix.target);
                                try self.w.print(").mutView(); const __aa_{d} = __ac_{d}.base_elem + ", .{ albl, albl });
                            } else {
                                try self.w.print("{{ const __ac_{d} = &", .{albl});
                                if (ix_tty != null and ix_tty.?.* == .tuple and ix.idx.* == .int_lit) {
                try self.w.writeByte('(');
                try self.emitExpr(ix.target);
                try self.w.print(").@\"{s}\"", .{self.sourceOf(ix.idx.int_lit)});
                return;
            }
            try self.emitExpr(ix.target);
                                try self.w.print("; const __aa_{d} = __ac_{d}.base_elem + ", .{ albl, albl });
                            }
                            try self.emitSliceIndexExpr(ix.idx);
                            try self.w.print("; __ac_{d}.tiles[__aa_{d} / {d}].", .{ albl, albl, w });
                            try self.emitIdent(fname);
                            try self.w.print("[__aa_{d} % {d}] {s} ", .{ albl, w, asg.op.symbol() });
                            try self.emitAssignmentOperand(asg.value, asg.op, target_ty);
                            try self.w.writeAll("; }\n");
                            return;
                        },
                        .aos_slice => {},
                    }
                } else if (is_vec_tgt) {
                    const fname = self.sourceOf(asg.target.field.name);
                    const is_packed_vec_fld = blk: {
                        if (ix_tty) |it| {
                            const inner_v: *const sema.Ty = switch (it.*) {
                                .view => |v| v.target,
                                .path_borrow => |pb| pb.base,
                                else => it,
                            };
                            if (inner_v.* == .vec) {
                                if (inner_v.vec.elem_record) |ri| {
                                    const rec = self.checked.records[ri];
                                    if (findRecordFieldIdx(&rec, fname)) |fi| {
                                        break :blk isFieldPacked(&rec, fi);
                                    }
                                }
                            }
                        }
                        break :blk false;
                    };
                    if (!is_packed_vec_fld) {
                        try self.writeIndent();
                        try self.w.writeByte('(');
                        if (ix_tty != null and ix_tty.?.* == .tuple and ix.idx.* == .int_lit) {
                try self.w.writeByte('(');
                try self.emitExpr(ix.target);
                try self.w.print(").@\"{s}\"", .{self.sourceOf(ix.idx.int_lit)});
                return;
            }
            try self.emitExpr(ix.target);
                        try self.w.writeAll(").mutSlice()[");
                        try self.emitSliceIndexExpr(ix.idx);
                        try self.w.writeAll("].");
                        try self.emitIdent(fname);
                        try self.w.print(" {s} ", .{asg.op.symbol()});
                        try self.emitAssignmentOperand(asg.value, asg.op, target_ty);
                        try self.w.writeAll(";\n");
                        return;
                    }
                }
            }
            if (asg.target.* == .field) {
                const fld = asg.target.field;
                const fname = self.sourceOf(fld.name);
                if (self.checked.exprType(fld.target)) |tty| {
                    if (recordRecordIdxOfTy(tty)) |ridx| {
                        const rec = self.checked.records[ridx];
                        if (findRecordFieldIdx(&rec, fname)) |fidx| {
                            if (isFieldPacked(&rec, fidx)) {
                                const is_vec_elem = fld.target.* == .index and
                                    self.isVecTyOrViewToVec(self.checked.exprType(fld.target.index.target));
                                try self.writeIndent();
                                if (asg.op == .assign) {
                                    if (is_vec_elem) {
                                        try self.w.writeByte('(');
                                        try self.emitExpr(fld.target.index.target);
                                        try self.w.writeAll(").mutSlice()[");
                                        try self.emitSliceIndexExpr(fld.target.index.idx);
                                        try self.w.writeByte(']');
                                    } else {
                                        try self.w.writeByte('(');
                                        try self.emitExpr(fld.target);
                                        try self.w.writeByte(')');
                                    }
                                    try self.w.print(".__aethel_set_{s}(", .{fname});
                                    try self.emitAssignmentOperand(asg.value, asg.op, target_ty);
                                    try self.w.writeAll(");\n");
                                } else {
                                    const plbl = self.nextLabel();
                                    try self.w.print("{{ const __ptgt_{d} = &", .{plbl});
                                    if (is_vec_elem) {
                                        try self.w.writeByte('(');
                                        try self.emitExpr(fld.target.index.target);
                                        try self.w.writeAll(").mutSlice()[");
                                        try self.emitSliceIndexExpr(fld.target.index.idx);
                                        try self.w.writeByte(']');
                                    } else {
                                        try self.emitExpr(fld.target);
                                    }
                                    try self.w.print("; __ptgt_{d}.__aethel_set_{s}(__ptgt_{d}.__aethel_get_{s}() {s} (", .{
                                        plbl,
                                        fname,
                                        plbl,
                                        fname,
                                        asg.op.symbol()[0..1],
                                    });
                                    try self.emitAssignmentOperand(asg.value, asg.op, target_ty);
                                    try self.w.writeAll(")); }\n");
                                }
                                return;
                            }
                        }
                    }
                }
            }
            if (asg.target.* == .index) {
                const ix = asg.target.index;
                const ix_tty = self.checked.exprType(ix.target);
                const has_bk = self.tyBackingKind(ix_tty) != null;
                const is_vec_tgt = self.isVecTyOrViewToVec(ix_tty);
                if (has_bk and asg.op == .assign) {
                    try self.writeIndent();
                    if (is_vec_tgt) try self.w.writeAll("_ = ");
                    if (ix_tty != null and ix_tty.?.* == .tuple and ix.idx.* == .int_lit) {
                try self.w.writeByte('(');
                try self.emitExpr(ix.target);
                try self.w.print(").@\"{s}\"", .{self.sourceOf(ix.idx.int_lit)});
                return;
            }
            try self.emitExpr(ix.target);
                    try self.w.writeAll(if (is_vec_tgt) ".setChecked(@intCast(" else ".set(");
                    try self.emitSliceIndexExpr(ix.idx);
                    try self.w.writeAll(if (is_vec_tgt) "), " else ", ");
                    try self.emitAssignmentOperand(asg.value, asg.op, target_ty);
                    try self.w.writeAll(");\n");
                    return;
                } else if (!has_bk and is_vec_tgt) {
                    try self.writeIndent();
                    try self.w.writeByte('(');
                    if (ix_tty != null and ix_tty.?.* == .tuple and ix.idx.* == .int_lit) {
                try self.w.writeByte('(');
                try self.emitExpr(ix.target);
                try self.w.print(").@\"{s}\"", .{self.sourceOf(ix.idx.int_lit)});
                return;
            }
            try self.emitExpr(ix.target);
                    try self.w.writeAll(").mutSlice()[");
                    try self.emitSliceIndexExpr(ix.idx);
                    try self.w.print("] {s} ", .{asg.op.symbol()});
                    try self.emitAssignmentOperand(asg.value, asg.op, target_ty);
                    try self.w.writeAll(";\n");
                    return;
                }
            }
            if (asg.target.* == .ident and asg.op == .assign and isOwnedDynamicTy(target_ty)) {
                const albl = self.nextLabel();
                try self.writeIndent();
                try self.w.print("{{ const __rasg_{d} = ", .{albl});
                try self.emitCoercedExpr(asg.value, target_ty.?);
                try self.w.writeAll("; ");
                try self.emitExpr(asg.target);
                try self.w.writeAll(".deinit(); ");
                try self.emitExpr(asg.target);
                try self.w.print(" = __rasg_{d}; }}\n", .{albl});
                return;
            }
            const excl_view_deref = asg.target.* == .ident and
                target_ty != null and
                target_ty.?.* == .view and
                target_ty.?.view.mode == .exclusive and
                target_ty.?.view.target.* != .slice and
                target_ty.?.view.target.* != .collection;
            const write_val_ty: ?*const sema.Ty = if (excl_view_deref) target_ty.?.view.target else target_ty;
            if (self.checked.assign_trait_resolutions.get(stmt)) |tres| {
                if (tres.kind == .trait_method) {
                    const tm = tres.kind.trait_method;
                    try self.writeIndent();
                    if (excl_view_deref) try self.w.writeByte('(');
                    try self.emitExpr(asg.target);
                    if (excl_view_deref) try self.w.writeAll(").*");
                    try self.w.writeAll(" = ");
                    try self.emitWitnessExpr(tm.witness);
                    try self.w.writeByte('.');
                    try self.emitIdent(tm.method_name);
                    try self.w.writeByte('(');
                    if (excl_view_deref) try self.w.writeByte('(');
                    try self.emitExpr(asg.target);
                    if (excl_view_deref) try self.w.writeAll(").*");
                    try self.w.writeAll(", ");
                    try self.emitExpr(asg.value);
                    try self.w.writeAll(");\n");
                    return;
                }
            }
            try self.writeIndent();
            if (excl_view_deref) try self.w.writeByte('(');
            try self.emitExpr(asg.target);
            if (excl_view_deref) try self.w.writeAll(").*");
            try self.w.print(" {s} ", .{asg.op.symbol()});
            try self.emitAssignmentOperand(asg.value, asg.op, write_val_ty);
            try self.w.writeAll(";\n");
        },
        .return_stmt => |rs| {
            try self.writeIndent();
            if (rs.value) |v| {
                try self.w.writeAll("return ");
                if (self.current_fn_ret) |rt| {
                    try self.emitCoercedExpr(v, rt);
                } else {
                    try self.emitExpr(v);
                }
                try self.w.writeAll(";\n");
            } else {
                try self.w.writeAll("return;\n");
            }
        },
        .while_stmt => |ws| {
            try self.writeIndent();
            try self.w.writeAll("while (");
            try self.emitExpr(ws.cond);
            try self.w.writeAll(") {\n");
            self.indent += 1;
            if ((try self.emitStmtsWithRest(ws.body.stmts, ws.body.tail)) == null) {
                if (ws.body.tail) |t| try self.emitTailStmt(t);
            }
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
        },
        .for_stmt => |fs| {
            try self.emitForStmt(&fs);
        },
        .expr_stmt => |es| {
            try self.emitTailStmt(es.expr);
        },
    }
}


pub fn isCollectionMapInPlaceExpr(self: *const Emitter, expr: *const ast.Expr) bool {
    return expr.* == .binary and
        expr.binary.op == .pipe and
        expr.binary.right.* == .call and
        expr.binary.right.call.callee.* == .ident and
        std.mem.eql(u8, self.sourceOf(expr.binary.right.call.callee.ident), "map_in_place");
}


pub fn isBlockLikeVoidExpr(self: *const Emitter, expr: *const ast.Expr) bool {
    return switch (expr.*) {
        .if_expr, .block, .view_expr, .fork_expr, .case_expr => true,
        .using_expr => |ue| self.isBlockLikeVoidExpr(ue.target),
        .call => |c| blk: {
            const resolved_name = self.checked.resolvedCallName(c.callee) orelse
                if (c.callee.* == .ident) self.sourceOf(c.callee.ident) else null;
            if (resolved_name) |rn| {
                if (self.findCheckedFn(rn)) |cf| {
                    if (cf.has_extern_abi) {
                        for (cf.param_types) |pt| {
                            if (self.hasExternMarshaledArg(pt)) break :blk true;
                        }
                    }
                }
            }
            break :blk false;
        },
        .binary => |b| b.op == .pipe and b.right.* == .call and blk: {
            if (b.right.call.callee.* == .ident) {
                const cn = self.sourceOf(b.right.call.callee.ident);
                if (std.mem.eql(u8, cn, "map_in_place")) break :blk true;
            }
            const resolved_name = self.checked.resolvedCallName(b.right.call.callee) orelse
                if (b.right.call.callee.* == .ident) self.sourceOf(b.right.call.callee.ident) else null;
            if (resolved_name) |rn| {
                if (self.findCheckedFn(rn)) |cf| {
                    if (cf.has_extern_abi) {
                        for (cf.param_types) |pt| {
                            if (self.hasExternMarshaledArg(pt)) break :blk true;
                        }
                    }
                }
            }
            break :blk false;
        },
        else => false,
    };
}


pub fn emitTailStmt(self: *Emitter, expr: *const ast.Expr) Io.Writer.Error!void {
    try self.writeIndent();
    if (self.isCollectionMapInPlaceExpr(expr)) {
        const pipe = self.flattenCollectionPipeline(expr);
        if (pipe.map_stages.len > 0 and pipe.fold_arg == null) {
            try self.emitCollectionPipeline(expr, pipe, false);
            try self.w.writeByte('\n');
            return;
        }
    }
    if (self.isVoidExpr(expr)) {
        try self.emitExpr(expr);
        if (self.isBlockLikeVoidExpr(expr)) {
            try self.w.writeByte('\n');
        } else {
            try self.w.writeAll(";\n");
        }
    } else if (isOwnedDynamicTy(self.checked.exprType(expr))) {
        const dlbl = self.nextLabel();
        try self.w.print("{{ const __drop_{d} = ", .{dlbl});
        try self.emitExpr(expr);
        try self.w.print("; __drop_{d}.deinit(); }}\n", .{dlbl});
    } else {
        try self.w.writeAll("_ = ");
        try self.emitExpr(expr);
        try self.w.writeAll(";\n");
    }
}


pub fn isUnsizedIntLit(self: *const Emitter, expr: *const ast.Expr) ?struct { negative: bool, mag: u128 } {
    if (expr.* == .int_lit) {
        const p = int_range.parseIntLiteral(self.sourceOf(expr.int_lit)) orelse return null;
        return .{ .negative = false, .mag = p.value };
    }
    if (expr.* == .unary and expr.unary.op == .neg and expr.unary.operand.* == .int_lit) {
        const p = int_range.parseIntLiteral(self.sourceOf(expr.unary.operand.int_lit)) orelse return null;
        return .{ .negative = true, .mag = p.value };
    }
    return null;
}


pub fn tryEmitMoveOwnedExpr(self: *Emitter, expr: *const ast.Expr, target: *const sema.Ty) Io.Writer.Error!bool {
    switch (expr.*) {
        .ident => |sp| {
            const vname = self.sourceOf(sp);
            if (self.lookupScopeVar(vname)) |sv| {
                if (sv.is_owned_dyn and sv.has_moved_flag) {
                    const mlbl = self.nextLabel();
                    try self.w.print("blk_{d}: {{ const __mv_{d} = ", .{ mlbl, mlbl });
                    try self.emitBoundIdent(vname);
                    try self.w.writeAll("; ");
                    try self.emitBoundIdent(vname);
                    try self.w.print(" = .{{}}; break :blk_{d} __mv_{d}; }}", .{ mlbl, mlbl });
                    return true;
                }
            }
            return false;
        },
        .block => |*blk| {
            if (blk.tail) |t| {
                if (self.exprIsDirectMoveAnyOwned(t)) {
                    const mlbl = self.nextLabel();
                    try self.w.print("blk_{d}: {{\n", .{mlbl});
                    self.indent += 1;
                    const bsv = self.pushScopeVars();
                    defer self.popScopeVars(bsv);
                    const blk_use = try self.emitStmtsWithRest(blk.stmts, blk.tail);
                    try self.writeIndent();
                    try self.w.print("break :blk_{d} ", .{mlbl});
                    if (blk_use) |us| try self.emitUseValueExpr(us) else try self.emitCoercedExpr(t, target);
                    try self.w.writeAll(";\n");
                    self.indent -= 1;
                    try self.writeIndent();
                    try self.w.writeByte('}');
                    return true;
                }
            }
            return false;
        },
        .if_expr => |ie| {
            if (ie.else_branch) |eb| {
                const tt_moved = if (ie.then_block.tail) |tt| self.exprIsDirectMoveAnyOwned(tt) else false;
                if (tt_moved or self.exprIsDirectMoveAnyOwned(eb)) {
                    const mlbl = self.nextLabel();
                    try self.w.writeAll("if (");
                    try self.emitExpr(ie.cond);
                    try self.w.print(") blk_{d}: {{\n", .{mlbl});
                    self.indent += 1;
                    const tsv = self.pushScopeVars();
                    const then_use = try self.emitStmtsWithRest(ie.then_block.stmts, ie.then_block.tail);
                    if (then_use) |us| {
                        try self.writeIndent();
                        try self.w.print("break :blk_{d} ", .{mlbl});
                        try self.emitUseValueExpr(us);
                        try self.w.writeAll(";\n");
                    } else if (ie.then_block.tail) |tt| {
                        try self.writeIndent();
                        try self.w.print("break :blk_{d} ", .{mlbl});
                        try self.emitCoercedExpr(tt, target);
                        try self.w.writeAll(";\n");
                    }
                    self.popScopeVars(tsv);
                    self.indent -= 1;
                    try self.writeIndent();
                    try self.w.writeAll("} else ");
                    try self.emitCoercedExpr(eb, target);
                    return true;
                }
            }
            return false;
        },
        else => return false,
    }
}


fn emitRuntimeClosure(self: *Emitter, expr: *const ast.Expr, ty: *const sema.Ty) Io.Writer.Error!void {
    try self.w.writeAll("AethelClosure(");
    try self.emitTy(ty);
    try self.w.writeAll(").from(");
    try self.emitExpr(expr);
    try self.w.writeByte(')');
}

fn emitCaseArmValue(self: *Emitter, expr: *const ast.Expr, ty: *const sema.Ty) Io.Writer.Error!void {
    if (ty.* == .fn_ty) return emitRuntimeClosure(self, expr, ty);
    return self.emitCoercedExpr(expr, ty);
}

pub fn emitCoercedExpr(self: *Emitter, expr: *const ast.Expr, target: *const sema.Ty) Io.Writer.Error!void {
    if (target.* == .err) {
        try self.emitExpr(expr);
        return;
    }
    if (target.* == .vec and expr.* == .list) {
        try self.emitVecListLiteral(expr.list.elems, target);
        return;
    }
    if (isOwnedDynamicTy(target)) {
        if (try self.tryEmitMoveOwnedExpr(expr, target)) return;
    }
    const target_inner: *const sema.Ty = switch (target.*) {
        .view => |v| v.target,
        .path_borrow => |pb| pb.base,
        else => target,
    };
    if ((target_inner.* == .collection or target_inner.* == .slice) and
        self.isVecTyOrViewToVec(self.checked.exprType(expr)))
    {
        const use_mut = switch (target.*) {
            .view => |v| v.mode == .exclusive,
            .path_borrow => |pb| pb.mode == null or pb.mode.? == .exclusive,
            .slice => |s| s.mutable,
            .collection => false,
            else => false,
        };
        try self.w.writeByte('(');
        try self.emitExpr(expr);
        if (self.tyBackingKind(target) != null) {
            try self.w.writeAll(if (use_mut) ").mutView()" else ").asView()");
        } else {
            try self.w.writeAll(if (use_mut) ").mutSlice()" else ").asSlice()");
        }
        return;
    }
    if (target.* == .fn_ty and self.current_fn_ret != null and self.current_fn_ret.?.* == .fn_ty) {
        return emitRuntimeClosure(self, expr, target);
    }
    if (self.checked.numeral_trait_resolutions.get(expr)) |w| {
        if (self.isUnsizedIntLit(expr)) |lit| {
            try self.emitWitnessExpr(w);
            try self.w.writeAll(".from_int(@as(i32, ");
            if (lit.negative and lit.mag != 0) {
                try self.w.print("-{d}", .{lit.mag});
            } else {
                try self.w.print("{d}", .{lit.mag});
            }
            try self.w.writeAll("))");
            return;
        }
    }
    if (target.isInteger()) |target_int| {
        if (self.isUnsizedIntLit(expr)) |lit| {
            try self.w.print("@as({c}{d}, ", .{
                if (target_int.signed) @as(u8, 'i') else @as(u8, 'u'),
                target_int.bits,
            });
            if (lit.negative and lit.mag != 0) {
                try self.w.print("-{d}", .{lit.mag});
            } else {
                try self.w.print("{d}", .{lit.mag});
            }
            try self.w.writeByte(')');
            return;
        }
        if (self.checked.exprType(expr)) |src_ty| {
            if (src_ty.isInteger()) |src_int| {
                if (src_int.signed == target_int.signed and src_int.bits == target_int.bits) {
                    try self.emitExpr(expr);
                    return;
                }
                try self.w.print("@as({c}{d}, @intCast(", .{
                    if (target_int.signed) @as(u8, 'i') else @as(u8, 'u'),
                    target_int.bits,
                });
                try self.emitExpr(expr);
                try self.w.writeAll("))");
                return;
            }
        }
    }
    if ((target.* == .f32 or target.* == .f64)) {
        if (expr.* == .float_lit) {
            try self.emitFloatLitWithTarget(expr.float_lit, target.* == .f32);
            return;
        }
        if (self.isUnsizedIntLit(expr)) |lit| {
            try self.w.print("@as({s}, ", .{if (target.* == .f32) "f32" else "f64"});
            if (lit.negative and lit.mag != 0) {
                try self.w.print("-{d}", .{lit.mag});
            } else {
                try self.w.print("{d}", .{lit.mag});
            }
            try self.w.writeByte(')');
            return;
        }
        if (self.checked.exprType(expr)) |src_ty| {
            if (src_ty.isInteger() != null) {
                try self.w.print("@as({s}, @floatFromInt(", .{if (target.* == .f32) "f32" else "f64"});
                try self.emitExpr(expr);
                try self.w.writeAll("))");
                return;
            }
            if (src_ty.* == .f32 and target.* == .f64) {
                try self.w.writeAll("@as(f64, @floatCast(");
                try self.emitExpr(expr);
                try self.w.writeAll("))");
                return;
            }
        }
    }
    if (target.* == .option and expr.* == .upper_ident and std.mem.eql(u8, self.sourceOf(expr.upper_ident), "None")) {
        try emitNone(self, target);
        return;
    }
    if (isPointerType(target)) {
        const src_ty = self.checked.exprType(expr);
        if (src_ty == null or !isPointerType(src_ty.?)) {
            try self.w.writeByte('&');
            try self.emitExpr(expr);
            return;
        }
    }
    try self.emitExpr(expr);
}


pub fn emitFloatLitWithTarget(self: *Emitter, span: ast.Span, is_f32: bool) Io.Writer.Error!void {
    const raw = self.sourceOf(span);
    try self.w.print("@as({s}, {s})", .{ if (is_f32) "f32" else "f64", raw });
}


pub fn emitStringLit(self: *Emitter, span: ast.Span) Io.Writer.Error!void {
    const raw = self.sourceOf(span);
    if (raw.len < 2) {
        try self.w.writeAll("\"\"");
        return;
    }
    try self.w.writeByte('"');
    const inner = raw[1 .. raw.len - 1];
    var i: usize = 0;
    while (i < inner.len) : (i += 1) {
        const c = inner[i];
        if (c == '\\' and i + 1 < inner.len) {
            const next = inner[i + 1];
            if (next == '0') {
                // Aethel `\0` lowers to Zig `\x00`.
                try self.w.writeAll("\\x00");
                i += 1;
                continue;
            }
            try self.w.writeByte('\\');
            try self.w.writeByte(next);
            i += 1;
            continue;
        }
        switch (c) {
            '\n' => try self.w.writeAll("\\n"),
            '\r' => try self.w.writeAll("\\r"),
            else => try self.w.writeByte(c),
        }
    }
    try self.w.writeByte('"');
}


pub fn commonIntType(a: int_range.IntType, b: int_range.IntType) int_range.IntType {
    if (a.signed == b.signed) {
        return .{ .signed = a.signed, .bits = @max(a.bits, b.bits) };
    }
    const u_bits = if (!a.signed) a.bits else b.bits;
    const s_bits = if (a.signed) a.bits else b.bits;
    const need_u_signed: u16 = @min(@as(u16, 65535), u_bits +| 1);
    return .{ .signed = true, .bits = @max(s_bits, need_u_signed) };
}


pub fn emitExpr(self: *Emitter, expr: *const ast.Expr) Io.Writer.Error!void {
    switch (expr.*) {
        .int_lit => |sp| {
            if (self.checked.numeral_trait_resolutions.get(expr)) |w| {
                const parsed = int_range.parseIntLiteral(self.sourceOf(sp)) orelse {
                    try self.w.writeAll(self.sourceOf(sp));
                    return;
                };
                try self.emitWitnessExpr(w);
                try self.w.print(".from_int(@as(i32, {d}))", .{parsed.value});
                return;
            }
            const ty_opt = self.checked.exprType(expr);
            const parsed = int_range.parseIntLiteral(self.sourceOf(sp)) orelse {
                try self.w.writeAll(self.sourceOf(sp));
                return;
            };
            const target_int: ?int_range.IntType = if (ty_opt) |t| t.isInteger() else null;
            if (target_int) |it| {
                try self.w.print("@as({c}{d}, {d})", .{
                    if (it.signed) @as(u8, 'i') else @as(u8, 'u'),
                    it.bits,
                    parsed.value,
                });
            } else {
                try self.w.print("{d}", .{parsed.value});
            }
        },
        .float_lit => |sp| {
            const ty_opt = self.checked.exprType(expr);
            try self.emitFloatLitWithTarget(sp, ty_opt != null and ty_opt.?.* == .f32);
        },
        .string_lit => |sp| try self.emitStringLit(sp),
        .bool_lit => |bl| try self.w.writeAll(if (bl.value) "true" else "false"),
        .ident => |sp| {
            const name = self.sourceOf(sp);
            if (self.lookupScopeVar(name)) |sv| {
                if (sv.zig_name) |zn| {
                    try self.emitIdent(zn);
                    return;
                }
            }
            if (self.isDerefIdent(name)) {
                try self.w.writeAll("(__ctx.");
                try self.emitIdent(name);
                try self.w.writeAll(".*)");
            } else if (self.isCtxValueIdent(name)) {
                try self.w.writeAll("__ctx.");
                try self.emitIdent(name);
            } else if (self.checked.resolvedIdentName(expr)) |rname| {
                try self.emitIdent(rname);
            } else {
                try self.emitIdent(name);
            }
        },
        .upper_ident => |sp| {
            const name = self.sourceOf(sp);
            if (std.mem.eql(u8, name, "None")) {
                try emitNone(self, self.checked.exprType(expr));
                return;
            }
            if (self.findCheckedVariant(null, name)) |found| {
                const adt_def = &self.checked.adts[found.aidx];
                if (isPureEnumADT(adt_def)) {
                    try self.emitIdent(adt_def.name);
                    try self.w.writeByte('.');
                    try self.emitIdent(name);
                } else if (isCompactPackedADT(adt_def)) {
                    try self.emitIdent(adt_def.name);
                    try self.w.writeAll("{ .tag = .");
                    try self.emitIdent(name);
                    try self.w.writeAll(", .payload = 0 }");
                } else {
                    try self.emitIdent(adt_def.name);
                    try self.w.writeAll("{ .");
                    try self.emitIdent(name);
                    try self.w.writeAll(" = {} }");
                }
                return;
            }
            try self.emitIdent(name);
        },
        .placeholder => try self.w.writeAll("{}"),
        .forall_expr => try self.w.writeAll("true"),
        .unary => |u| {
            if (u.op == .neg) {
                if (self.checked.numeral_trait_resolutions.get(expr)) |w| {
                    if (u.operand.* == .int_lit) {
                        if (int_range.parseIntLiteral(self.sourceOf(u.operand.int_lit))) |parsed| {
                            try self.emitWitnessExpr(w);
                            try self.w.print(".from_int(@as(i32, -{d}))", .{parsed.value});
                            return;
                        }
                    }
                }
                if (self.checked.call_trait_resolutions.get(expr)) |tres| {
                    if (tres.kind == .trait_method) {
                        try self.emitWitnessExpr(tres.kind.trait_method.witness);
                        try self.w.writeByte('.');
                        try self.emitIdent(tres.kind.trait_method.method_name);
                        try self.w.writeByte('(');
                        try self.emitExpr(u.operand);
                        try self.w.writeByte(')');
                        return;
                    }
                }
            }
            if (u.op == .neg and u.operand.* == .int_lit) {
                const parsed = int_range.parseIntLiteral(self.sourceOf(u.operand.int_lit)) orelse {
                    try self.w.writeAll("-(");
                    try self.emitExpr(u.operand);
                    try self.w.writeByte(')');
                    return;
                };
                const ty_opt = self.checked.exprType(expr);
                const target_int: ?int_range.IntType = if (ty_opt) |t| t.isInteger() else null;
                if (target_int) |it| {
                    try self.w.print("@as({c}{d}, -{d})", .{
                        if (it.signed) @as(u8, 'i') else @as(u8, 'u'),
                        it.bits,
                        parsed.value,
                    });
                } else {
                    try self.w.print("-{d}", .{parsed.value});
                }
                return;
            }
            switch (u.op) {
                .neg => {
                    const ty_opt = self.checked.exprType(expr);
                    try self.w.writeAll("(-(");
                    if (ty_opt) |t| {
                        try self.emitCoercedExpr(u.operand, t);
                    } else {
                        try self.emitExpr(u.operand);
                    }
                    try self.w.writeAll("))");
                },
                .not => {
                    try self.w.writeAll("(!(");
                    try self.emitExpr(u.operand);
                    try self.w.writeAll("))");
                },
                .bit_not => {
                    try self.w.writeAll("(~(");
                    try self.emitExpr(u.operand);
                    try self.w.writeAll("))");
                },
                .move_op => try self.emitExpr(u.operand),
                .addr_of => {
                    try self.w.writeAll("(&(");
                    try self.emitExpr(u.operand);
                    try self.w.writeAll("))");
                },
            }
        },
        .binary => |b| try self.emitBinary(expr, &b),
        .cast => |c| {
            const target_ty = self.checked.exprType(expr);
            const inner_ty = self.checked.exprType(c.expr);
            if (c.ty.* == .named and c.ty.named.path.len == 1 and c.ty.named.args.len == 0 and inner_ty != null) {
                const vname = self.sourceOf(c.ty.named.path[0]);
                const adt_idx_opt: ?usize = switch (inner_ty.?.*) {
                    .adt => |ai| ai,
                    .applied => |ap| if (ap.kind == .adt) ap.decl_idx else null,
                    else => null,
                };
                if (adt_idx_opt) |ai| {
                    for (self.checked.adts[ai].variants) |v| {
                        if (std.mem.eql(u8, v.name, vname)) {
                            if (v.field_types.len == 1) try self.w.writeAll("(.{ ");
                            try self.w.writeByte('(');
                            try self.emitExpr(c.expr);
                            try self.w.writeAll(").");
                            try self.emitIdent(vname);
                            if (v.field_types.len == 1) try self.w.writeAll(" })");
                            return;
                        }
                    }
                }
            }
            if (target_ty) |tt| {
                if (tt.isInteger() != null and (inner_ty == null or inner_ty.?.isInteger() != null)) {
                    try self.emitCoercedExpr(c.expr, tt);
                    return;
                }
                if ((tt.* == .f32 or tt.* == .f64) and inner_ty != null and (inner_ty.?.* == .f32 or inner_ty.?.* == .f64)) {
                    try self.w.writeAll("@as(");
                    try self.emitTy(tt);
                    try self.w.writeAll(", @floatCast(");
                    try self.emitExpr(c.expr);
                    try self.w.writeAll("))");
                    return;
                }
                if ((tt.* == .f32 or tt.* == .f64) and inner_ty != null and inner_ty.?.isInteger() != null) {
                    try self.w.writeAll("@as(");
                    try self.emitTy(tt);
                    try self.w.writeAll(", @floatFromInt(");
                    try self.emitExpr(c.expr);
                    try self.w.writeAll("))");
                    return;
                }
                if (tt.isInteger() != null and inner_ty != null and (inner_ty.?.* == .f32 or inner_ty.?.* == .f64)) {
                    try self.w.writeAll("@as(");
                    try self.emitTy(tt);
                    try self.w.writeAll(", @intFromFloat(");
                    try self.emitExpr(c.expr);
                    try self.w.writeAll("))");
                    return;
                }
                try self.w.writeAll("@as(");
                try self.emitTy(tt);
                try self.w.writeAll(", ");
                try self.emitExpr(c.expr);
                try self.w.writeByte(')');
            } else {
                try self.emitExpr(c.expr);
            }
        },
        .call => |call_expr| {
            try self.emitCall(expr, call_expr.callee, call_expr.args, null);
        },
        .field => |fld| {
            if (self.checked.resolvedIdentName(expr)) |rname| {
                try self.emitIdent(rname);
                return;
            }
            const var_name = self.sourceOf(fld.name);
            if (fld.target.* == .upper_ident) {
                const adt_name = self.sourceOf(fld.target.upper_ident);
                if (self.findCheckedVariant(adt_name, var_name)) |found| {
                    try self.emitADTZeroArgVariant(found.aidx, var_name);
                    return;
                }
            }
            if (self.checked.exprType(expr)) |fty| {
                if (fty.* == .adt) {
                    const adt_def = &self.checked.adts[fty.adt];
                    if (self.findCheckedVariant(adt_def.name, var_name)) |found| {
                        try self.emitADTZeroArgVariant(found.aidx, var_name);
                        return;
                    }
                }
            }
            const fname = var_name;
            if (fld.target.* == .index) {
                const ix_tty = self.checked.exprType(fld.target.index.target);
                const is_vec_tgt = self.isVecTyOrViewToVec(ix_tty);
                if (self.tyBackingKind(ix_tty)) |bk| {
                    switch (bk.kind) {
                        .soa => {
                            if (is_vec_tgt) {
                                try self.w.writeByte('(');
                                try self.emitExpr(fld.target.index.target);
                                try self.w.writeAll(").asView().");
                            } else {
                                try self.emitExpr(fld.target.index.target);
                                try self.w.writeByte('.');
                            }
                            try self.emitIdent(fname);
                            try self.w.writeByte('[');
                            try self.emitSliceIndexExpr(fld.target.index.idx);
                            try self.w.writeByte(']');
                            return;
                        },
                        .aosoa => |w| {
                            const albl = self.nextLabel();
                            try self.w.print("blk_{d}: {{ const __ac_{d} = ", .{ albl, albl });
                            if (is_vec_tgt) {
                                try self.w.writeByte('(');
                                try self.emitExpr(fld.target.index.target);
                                try self.w.writeAll(").asView()");
                            } else {
                                try self.emitExpr(fld.target.index.target);
                            }
                            try self.w.print("; const __aa_{d} = __ac_{d}.base_elem + ", .{ albl, albl });
                            try self.emitSliceIndexExpr(fld.target.index.idx);
                            try self.w.print("; break :blk_{d} __ac_{d}.tiles[__aa_{d} / {d}].", .{ albl, albl, albl, w });
                            try self.emitIdent(fname);
                            try self.w.print("[__aa_{d} % {d}]; }}", .{ albl, w });
                            return;
                        },
                        .aos_slice => {},
                    }
                } else if (is_vec_tgt) {
                    try self.w.writeByte('(');
                    try self.emitExpr(fld.target.index.target);
                    try self.w.writeAll(").asSlice()[");
                    try self.emitSliceIndexExpr(fld.target.index.idx);
                    const is_packed_vec_fld = blk: {
                        if (ix_tty) |it| {
                            const inner_v: *const sema.Ty = switch (it.*) {
                                .view => |v| v.target,
                                .path_borrow => |pb| pb.base,
                                else => it,
                            };
                            if (inner_v.* == .vec) {
                                if (inner_v.vec.elem_record) |ri| {
                                    const rec = self.checked.records[ri];
                                    if (findRecordFieldIdx(&rec, fname)) |fi| {
                                        break :blk isFieldPacked(&rec, fi);
                                    }
                                }
                            }
                        }
                        break :blk false;
                    };
                    if (is_packed_vec_fld) {
                        try self.w.print("].__aethel_get_{s}()", .{fname});
                    } else {
                        try self.w.writeAll("].");
                        try self.emitIdent(fname);
                    }
                    return;
                }
            }
            if (std.mem.eql(u8, fname, "len")) {
                if (self.checked.exprType(fld.target)) |ftty| {
                    const dinner: *const sema.Ty = switch (ftty.*) {
                        .view => |v| v.target,
                        .path_borrow => |pb| pb.base,
                        else => ftty,
                    };
                    if (isOwnedDynamicTy(dinner)) {
                        try self.w.writeAll("@as(u64, @intCast((");
                        try self.emitExpr(fld.target);
                        try self.w.writeAll(").len))");
                        return;
                    }
                }
            }
            if (self.checked.exprType(fld.target)) |tty| {
                if (recordRecordIdxOfTy(tty)) |ridx| {
                    const rec = self.checked.records[ridx];
                    if (findRecordFieldIdx(&rec, fname)) |fidx| {
                        if (isFieldPacked(&rec, fidx)) {
                            try self.w.writeByte('(');
                            try self.emitExpr(fld.target);
                            try self.w.print(").__aethel_get_{s}()", .{fname});
                            return;
                        }
                    }
                }
            }
            try self.emitExpr(fld.target);
            if (fname.len > 0 and std.ascii.isDigit(fname[0])) {
                try self.w.print(".@\"{s}\"", .{fname});
            } else {
                try self.w.writeByte('.');
                try self.emitIdent(fname);
            }
        },
        .index => |ix| {
            if (self.checked.pool_projections.get(expr)) |projection| {
                const label = self.nextLabel();
                const index_ty = self.checked.exprType(ix.idx);
                const optional_id = index_ty != null and index_ty.?.* == .option;
                try self.w.print("(blk_pool_proj_{d}: {{ const __pool_id_{d} = ", .{ label, label });
                try self.emitExpr(ix.idx);
                try self.w.writeAll("; ");
                if (optional_id) {
                    try self.w.print("if (__pool_id_{d}.get()) |__pool_id_value_{d}| {{ ", .{ label, label });
                } else {
                    try self.w.print("const __pool_id_value_{d} = __pool_id_{d}; ", .{ label, label });
                }
                try self.w.print("const __pool_row_{d} = ", .{label});
                try self.emitExpr(projection.pool_expr);
                const result_ty = self.checked.exprType(expr);
                try self.w.print(".rowOf(__pool_id_value_{d}) orelse break :blk_pool_proj_{d} ", .{ label, label });
                try emitNone(self, result_ty);
                try self.w.print("; break :blk_pool_proj_{d} ", .{label});
                // Projecting @T packs the lookup result. Projecting Option(@T)
                // keeps an outer tag so a missing row differs from Some(None).
                if (isOptionalIdentity(result_ty)) {
                    try self.emitTy(result_ty.?);
                    try self.w.writeAll(".some(");
                }
                try self.emitExpr(projection.pool_expr);
                try self.w.print(".columnView(.{s})[__pool_row_{d}]", .{ projection.field_path[0], label });
                for (projection.field_path[1..]) |field_name| {
                    try self.w.writeByte('.');
                    try self.emitIdent(field_name);
                }
                if (isOptionalIdentity(result_ty)) try self.w.writeByte(')');
                if (optional_id) {
                    try self.w.print("; }} else break :blk_pool_proj_{d} ", .{label});
                    try emitNone(self, result_ty);
                }
                try self.w.writeAll("; })");
                return;
            }
            const ix_tty = self.checked.exprType(ix.target);
            if (self.tyBackingKind(ix_tty) != null) {
                if (ix_tty != null and ix_tty.?.* == .tuple and ix.idx.* == .int_lit) {
                try self.w.writeByte('(');
                try self.emitExpr(ix.target);
                try self.w.print(").@\"{s}\"", .{self.sourceOf(ix.idx.int_lit)});
                return;
            }
            try self.emitExpr(ix.target);
                if (ix.idx.* == .binary and (ix.idx.binary.op == .range or ix.idx.binary.op == .range_eq)) {
                    try self.w.writeAll(".slice(");
                    try self.emitSliceIndexExpr(ix.idx.binary.left);
                    try self.w.writeAll(", ");
                    try self.emitSliceIndexExpr(ix.idx.binary.right);
                    if (ix.idx.binary.op == .range_eq) try self.w.writeAll(" + 1");
                    try self.w.writeByte(')');
                } else {
                    try self.w.writeAll(".get(");
                    try self.emitSliceIndexExpr(ix.idx);
                    try self.w.writeByte(')');
                }
                return;
            }
            if (self.isVecTyOrViewToVec(ix_tty)) {
                if (ix.idx.* == .binary and (ix.idx.binary.op == .range or ix.idx.binary.op == .range_eq)) {
                    try self.w.writeByte('(');
                    if (ix_tty != null and ix_tty.?.* == .tuple and ix.idx.* == .int_lit) {
                try self.w.writeByte('(');
                try self.emitExpr(ix.target);
                try self.w.print(").@\"{s}\"", .{self.sourceOf(ix.idx.int_lit)});
                return;
            }
            try self.emitExpr(ix.target);
                    try self.w.writeAll(").slice(");
                    try self.emitSliceIndexExpr(ix.idx.binary.left);
                    try self.w.writeAll(", ");
                    try self.emitSliceIndexExpr(ix.idx.binary.right);
                    if (ix.idx.binary.op == .range_eq) try self.w.writeAll(" + 1");
                    try self.w.writeByte(')');
                } else {
                    try self.w.writeByte('(');
                    if (ix_tty != null and ix_tty.?.* == .tuple and ix.idx.* == .int_lit) {
                try self.w.writeByte('(');
                try self.emitExpr(ix.target);
                try self.w.print(").@\"{s}\"", .{self.sourceOf(ix.idx.int_lit)});
                return;
            }
            try self.emitExpr(ix.target);
                    try self.w.writeAll(").asSlice()[");
                    try self.emitSliceIndexExpr(ix.idx);
                    try self.w.writeByte(']');
                }
                return;
            }
            if (ix_tty != null and ix_tty.?.* == .tuple and ix.idx.* == .int_lit) {
                try self.w.writeByte('(');
                try self.emitExpr(ix.target);
                try self.w.print(").@\"{s}\"", .{self.sourceOf(ix.idx.int_lit)});
                return;
            }
            try self.emitExpr(ix.target);
            try self.w.writeByte('[');
            if (ix.idx.* == .binary and (ix.idx.binary.op == .range or ix.idx.binary.op == .range_eq)) {
                try self.emitSliceIndexExpr(ix.idx.binary.left);
                try self.w.writeAll("..");
                try self.emitSliceIndexExpr(ix.idx.binary.right);
            } else {
                try self.emitSliceIndexExpr(ix.idx);
            }
            try self.w.writeByte(']');
        },
        .try_op => |t| {
            const inner_ty = self.checked.exprType(t.operand);
            if (inner_ty != null and inner_ty.?.* == .option) {
                try self.w.writeByte('(');
                try emitOptionValue(self, t.operand);
                if (self.current_fn_ret != null and self.current_fn_ret.?.* == .option) {
                    try self.w.writeAll(" orelse return ");
                    try emitNone(self, self.current_fn_ret);
                    try self.w.writeByte(')');
                } else {
                    try self.w.writeAll(" orelse @panic(\"unwrap None\"))");
                }
            } else if (inner_ty != null and inner_ty.?.* == .result) {
                const r_lbl = self.nextLabel();
                try self.w.writeAll("(switch (");
                try self.emitExpr(t.operand);
                if (self.current_fn_ret != null and self.current_fn_ret.?.* == .result) {
                    try self.w.print(") {{ .Ok => |__ok_{d}| __ok_{d}, .Err => |__err_{d}| return .{{ .Err = __err_{d} }} }})", .{ r_lbl, r_lbl, r_lbl, r_lbl });
                } else {
                    try self.w.print(") {{ .Ok => |__ok_{d}| __ok_{d}, .Err => @panic(\"unwrap Err\") }})", .{ r_lbl, r_lbl });
                }
            } else {
                try self.emitExpr(t.operand);
            }
        },
        .record_lit => |rl| {
            const raw_rname = if (rl.path.len > 0) self.sourceOf(rl.path[rl.path.len - 1]) else "Record";
            const ridx = self.checked.resolvedRecordIdx(expr) orelse self.findCheckedRecordIndex(raw_rname);
            const rname = if (ridx) |ri| self.checked.records[ri].name else raw_rname;
            const lit_ty = self.checked.exprType(expr);
            const pack_reg = if (ridx) |ri| recordPackRegion(&self.checked.records[ri]) else null;
            if (pack_reg) |reg| {
                const rec = self.checked.records[ridx.?];
                const lbl = self.nextLabel();
                try self.w.print("(__lit_{d}: {{ ", .{lbl});
                for (rl.fields, 0..) |rf, ri| {
                    const fname = self.sourceOf(rf.name);
                    const fidx = findRecordFieldIdx(&rec, fname);
                    try self.w.print("const __rl_{d}_{d}", .{ lbl, ri });
                    if (fidx) |fi| {
                        try self.w.writeAll(": ");
                        try self.emitTy(rec.fields[fi].ty);
                    }
                    try self.w.writeAll(" = ");
                    if (rf.value) |val| {
                        if (fidx) |fi| try self.emitCoercedExpr(val, rec.fields[fi].ty) else try self.emitExpr(val);
                    } else {
                        try self.emitIdent(fname);
                    }
                    try self.w.writeAll("; ");
                }
                try self.w.print("var __rec_{d}: ", .{lbl});
                if (lit_ty != null and lit_ty.?.* == .applied and lit_ty.?.applied.args.len > 0) {
                    try self.emitTy(lit_ty.?);
                } else {
                    try self.emitIdent(rname);
                }
                try self.w.writeAll(" = .{ ");
                var wrote_any = false;
                for (rl.fields, 0..) |rf, ri| {
                    const fname = self.sourceOf(rf.name);
                    const fidx = findRecordFieldIdx(&rec, fname);
                    if (fidx != null and isFieldPacked(&rec, fidx.?)) continue;
                    if (wrote_any) try self.w.writeAll(", ");
                    wrote_any = true;
                    try self.w.writeByte('.');
                    try self.emitIdent(fname);
                    try self.w.print(" = __rl_{d}_{d}", .{ lbl, ri });
                }
                if (wrote_any) try self.w.writeAll(", ");
                try self.w.print(".__aethel_pack = std.mem.zeroes([{d}]u8) }}; ", .{reg.len});
                for (rl.fields, 0..) |rf, ri| {
                    const fname = self.sourceOf(rf.name);
                    const fidx = findRecordFieldIdx(&rec, fname) orelse continue;
                    if (!isFieldPacked(&rec, fidx)) continue;
                    try self.w.print("__rec_{d}.__aethel_set_{s}(__rl_{d}_{d}); ", .{ lbl, fname, lbl, ri });
                }
                try self.w.print("break :__lit_{d} __rec_{d}; }})", .{ lbl, lbl });
                return;
            }
            if (lit_ty != null and lit_ty.?.* == .applied and lit_ty.?.applied.args.len > 0) {
                try self.emitTy(lit_ty.?);
            } else {
                try self.emitIdent(rname);
            }
            try self.w.writeAll("{ ");
            {
                for (rl.fields, 0..) |rf, fi| {
                    if (fi > 0) try self.w.writeAll(", ");
                    const fname = self.sourceOf(rf.name);
                    try self.w.writeByte('.');
                    try self.emitIdent(fname);
                    try self.w.writeAll(" = ");
                    var field_ty: ?*const sema.Ty = null;
                    if (ridx) |ri| {
                        for (self.checked.records[ri].fields) |cf| {
                            if (std.mem.eql(u8, cf.name, fname)) {
                                field_ty = cf.ty;
                                break;
                            }
                        }
                    }
                    if (rf.value) |val| {
                        if (field_ty) |ft| {
                            try self.emitCoercedExpr(val, ft);
                        } else {
                            try self.emitExpr(val);
                        }
                    } else {
                        try self.emitIdent(fname);
                    }
                }
            }
            try self.w.writeAll(" }");
        },
        .tuple => |tp| {
            if (tp.elems.len == 0) {
                try self.w.writeAll("{}");
            } else {
                const tup_ty = self.checked.exprType(expr);
                try self.w.writeAll(".{ ");
                for (tp.elems, 0..) |el, i| {
                    if (i > 0) try self.w.writeAll(", ");
                    if (tup_ty != null and tup_ty.?.* == .tuple and i < tup_ty.?.tuple.len) {
                        try self.emitCoercedExpr(el, tup_ty.?.tuple[i]);
                    } else {
                        try self.emitExpr(el);
                    }
                }
                try self.w.writeAll(" }");
            }
        },
        .list => |ls| {
            const list_ty = self.checked.exprType(expr);
            if (list_ty != null and list_ty.?.* == .vec) {
                try self.emitVecListLiteral(ls.elems, list_ty.?);
                return;
            }
            if (list_ty != null and list_ty.?.* == .collection) {
                const cet = list_ty.?.collection.elem_ty;
                try self.w.writeAll("(std.heap.page_allocator.dupe(");
                try self.emitTy(cet);
                try self.w.writeAll(", &[_]");
                try self.emitTy(cet);
                try self.w.writeAll("{ ");
                for (ls.elems, 0..) |el, i| {
                    if (i > 0) try self.w.writeAll(", ");
                    try self.emitCoercedExpr(el, cet);
                }
                try self.w.writeAll(" }) catch unreachable)");
                return;
            }
            const elem_ty_opt: ?*const sema.Ty = if (list_ty) |lt| switch (lt.*) {
                .slice => |s| s.elem,
                .collection => |c| c.elem_ty,
                else => null,
            } else null;
            try self.w.writeAll("&[_]");
            if (elem_ty_opt) |et| {
                try self.emitTy(et);
            } else {
                try self.w.writeAll("u64");
            }
            try self.w.writeAll("{ ");
            for (ls.elems, 0..) |el, i| {
                if (i > 0) try self.w.writeAll(", ");
                if (elem_ty_opt) |et| {
                    try self.emitCoercedExpr(el, et);
                } else {
                    try self.emitExpr(el);
                }
            }
            try self.w.writeAll(" }");
        },
        .block => |*blk| try self.emitBlockExpr(blk),
        .if_expr => |ie| try self.emitIfExpr(expr, &ie),
        .case_expr => |ce| try self.emitCaseExpr(expr, &ce),
        .lambda => |lam| try self.emitLambdaExpr(expr, &lam),
        .view_expr => |vw| {
            const res_void = self.isVoidExpr(expr);
            const lbl = if (res_void) 0 else self.nextLabel();
            if (res_void) {
                try self.w.writeAll("{\n");
            } else {
                try self.w.print("blk_{d}: {{\n", .{lbl});
            }
            self.indent += 1;
            const vsv_mark = self.pushScopeVars();
            defer self.popScopeVars(vsv_mark);
            if (vw.binding) |bspan| {
                const bn = self.sourceOf(bspan);
                const tgt_ty = self.checked.exprType(vw.target);
                const already_ptr = tgt_ty != null and isPointerType(tgt_ty.?);
                const is_slice_like = tgt_ty != null and (tgt_ty.?.* == .slice or tgt_ty.?.* == .collection or
                    (tgt_ty.?.* == .view and (tgt_ty.?.view.target.* == .slice or tgt_ty.?.view.target.* == .collection)));
                try self.writeIndent();
                try self.w.writeAll("const ");
                try self.emitIdent(bn);
                try self.w.writeAll(" = ");
                const handled_aosoa_ptr = blk: {
                    if (!already_ptr and !is_slice_like and vw.target.* == .field and vw.target.field.target.* == .index) {
                        const ix = vw.target.field.target.index;
                        const ix_tty = self.checked.exprType(ix.target);
                        const is_vec_tgt = self.isVecTyOrViewToVec(ix_tty);
                        if (self.tyBackingKind(ix_tty)) |bk| {
                            if (bk.kind == .aosoa) {
                                const w = bk.kind.aosoa;
                                const fname = self.sourceOf(vw.target.field.name);
                                const albl = self.nextLabel();
                                try self.w.print("blk_{d}: {{ const __ac_{d} = ", .{ albl, albl });
                                if (is_vec_tgt) {
                                    try self.w.writeByte('(');
                                    try self.emitExpr(ix.target);
                                    try self.w.writeAll(").asView()");
                                } else {
                                    try self.emitExpr(ix.target);
                                }
                                try self.w.print("; const __aa_{d} = __ac_{d}.base_elem + ", .{ albl, albl });
                                try self.emitSliceIndexExpr(ix.idx);
                                try self.w.print("; break :blk_{d} &__ac_{d}.tiles[__aa_{d} / {d}].", .{ albl, albl, albl, w });
                                try self.emitIdent(fname);
                                try self.w.print("[__aa_{d} % {d}]; }}", .{ albl, w });
                                break :blk true;
                            }
                        } else if (is_vec_tgt and vw.mode != .shared) {
                            const fname = self.sourceOf(vw.target.field.name);
                            try self.w.writeAll("&(");
                            try self.emitExpr(ix.target);
                            try self.w.writeAll(").mutSlice()[");
                            try self.emitSliceIndexExpr(ix.idx);
                            try self.w.writeAll("].");
                            try self.emitIdent(fname);
                            break :blk true;
                        }
                    }
                    break :blk false;
                };
                if (!handled_aosoa_ptr) {
                    if (!already_ptr and !is_slice_like) try self.w.writeByte('&');
                    try self.emitExpr(vw.target);
                }
                try self.w.writeAll(";\n");
                if (tgt_ty) |tt| {
                    if (already_ptr or is_slice_like) {
                        self.bindScopeVar(bn, tt, vw.mode != .shared);
                    } else if (self.alloc.create(sema.Ty) catch null) |vty| {
                        vty.* = .{ .view = .{ .mode = vw.mode orelse .shared, .target = tt, .target_record = recordRecordIdxOfTy(tt) } };
                        self.bindScopeVar(bn, vty, false);
                    }
                }
                if (!self.blockMentionsIdent(&vw.body, bn)) {
                    try self.writeIndent();
                    try self.w.writeAll("_ = ");
                    try self.emitIdent(bn);
                    try self.w.writeAll(";\n");
                }
            }
            const vw_use = try self.emitStmtsWithRest(vw.body.stmts, vw.body.tail);
            if (vw_use) |us| {
                if (!res_void) {
                    try self.writeIndent();
                    try self.w.print("break :blk_{d} ", .{lbl});
                    try self.emitUseValueExpr(us);
                    try self.w.writeAll(";\n");
                }
            } else if (vw.body.tail) |t| {
                if (res_void) {
                    try self.emitTailStmt(t);
                } else {
                    try self.writeIndent();
                    try self.w.print("break :blk_{d} ", .{lbl});
                    try self.emitExpr(t);
                    try self.w.writeAll(";\n");
                }
            }
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeByte('}');
        },
        .fork_expr => |fk| {
            if (!fk.is_parallel or fk.branches.len < 2) {
                try self.w.writeAll("{\n");
                self.indent += 1;
                for (fk.branches) |*br| {
                    const bmark = self.pushScopeVars();
                    defer self.popScopeVars(bmark);
                    try self.writeIndent();
                    try self.w.writeAll("{\n");
                    self.indent += 1;
                    if ((try self.emitStmtsWithRest(br.stmts, br.tail)) == null) {
                        if (br.tail) |t| try self.emitTailStmt(t);
                    }
                    self.indent -= 1;
                    try self.writeIndent();
                    try self.w.writeAll("}\n");
                }
                self.indent -= 1;
                try self.writeIndent();
                try self.w.writeByte('}');
            } else {
                const fork_id = self.nextLabel();
                const branch_caps: [][]const ForkCapture = self.alloc.alloc([]const ForkCapture, fk.branches.len) catch &.{};
                for (fk.branches, 0..) |*br, bi| {
                    if (bi == 0) continue;
                    if (bi < branch_caps.len) {
                        branch_caps[bi] = self.collectFreeCaptures(br) catch &.{};
                    }
                }

                try self.w.writeAll("{\n");
                self.indent += 1;
                try self.writeIndent();
                try self.w.print("// @parallel fork/join: spawning {d} OS worker thread(s) via std.Thread\n", .{fk.branches.len - 1});

                for (fk.branches, 0..) |*br, bi| {
                    if (bi == 0) continue;
                    const caps = if (bi < branch_caps.len) branch_caps[bi] else &.{};
                    try self.writeIndent();
                    try self.w.print("const __ForkWorker_{d}_{d} = struct {{\n", .{ fork_id, bi });
                    self.indent += 1;
                    for (caps) |cap| {
                        try self.writeIndent();
                        try self.emitIdent(cap.name);
                        try self.w.writeAll(": ");
                        if (cap.by_ptr) try self.w.writeByte('*');
                        try self.emitTy(cap.ty);
                        try self.w.writeAll(",\n");
                    }
                    try self.writeIndent();
                    try self.w.writeAll("fn run(__ctx: @This()) void {\n");
                    self.indent += 1;
                    if (caps.len == 0) {
                        try self.writeIndent();
                        try self.w.writeAll("_ = __ctx;\n");
                    }

                    const prev_deref = self.deref_idents;
                    const prev_ctx_vals = self.ctx_value_idents;
                    const prev_scopes = self.scope_vars;
                    var w_deref: std.ArrayList([]const u8) = .empty;
                    var w_ctx_vals: std.ArrayList([]const u8) = .empty;
                    var w_scopes: std.ArrayList(ScopeVar) = .empty;
                    for (caps) |cap| {
                        if (cap.by_ptr) {
                            w_deref.append(self.alloc, cap.name) catch {};
                        } else {
                            w_ctx_vals.append(self.alloc, cap.name) catch {};
                        }
                        w_scopes.append(self.alloc, .{
                            .name = cap.name,
                            .ty = cap.ty,
                            .is_mut = cap.by_ptr,
                        }) catch {};
                    }
                    self.deref_idents = w_deref;
                    self.ctx_value_idents = w_ctx_vals;
                    self.scope_vars = w_scopes;
                    defer {
                        self.deref_idents = prev_deref;
                        self.ctx_value_idents = prev_ctx_vals;
                        self.scope_vars = prev_scopes;
                    }

                    if ((try self.emitStmtsWithRest(br.stmts, br.tail)) == null) {
                        if (br.tail) |t| try self.emitTailStmt(t);
                    }
                    self.indent -= 1;
                    try self.writeIndent();
                    try self.w.writeAll("}\n");
                    self.indent -= 1;
                    try self.writeIndent();
                    try self.w.writeAll("};\n");
                }

                for (1..fk.branches.len) |bi| {
                    const caps = if (bi < branch_caps.len) branch_caps[bi] else &.{};
                    try self.writeIndent();
                    try self.w.print("const __thr_{d}_{d} = std.Thread.spawn(.{{}}, __ForkWorker_{d}_{d}.run, .{{__ForkWorker_{d}_{d}{{ ", .{
                        fork_id,
                        bi,
                        fork_id,
                        bi,
                        fork_id,
                        bi,
                    });
                    for (caps, 0..) |cap, ci| {
                        if (ci > 0) try self.w.writeAll(", ");
                        try self.w.writeByte('.');
                        try self.emitIdent(cap.name);
                        try self.w.writeAll(" = ");
                        if (cap.by_ptr) try self.w.writeByte('&');
                        if (self.isDerefIdent(cap.name)) {
                            try self.w.writeAll("(__ctx.");
                            try self.emitIdent(cap.name);
                            try self.w.writeAll(".*)");
                        } else if (self.isCtxValueIdent(cap.name)) {
                            try self.w.writeAll("__ctx.");
                            try self.emitIdent(cap.name);
                        } else {
                            try self.emitIdent(cap.name);
                        }
                    }
                    try self.w.writeAll(" }}) catch @panic(\"parallel fork: thread spawn failed\");\n");
                }

                // Branch 0 executes concurrently on the caller thread before joining workers.
                {
                    const br0 = &fk.branches[0];
                    const bmark = self.pushScopeVars();
                    defer self.popScopeVars(bmark);
                    try self.writeIndent();
                    try self.w.writeAll("{\n");
                    self.indent += 1;
                    if ((try self.emitStmtsWithRest(br0.stmts, br0.tail)) == null) {
                        if (br0.tail) |t| try self.emitTailStmt(t);
                    }
                    self.indent -= 1;
                    try self.writeIndent();
                    try self.w.writeAll("}\n");
                }

                for (1..fk.branches.len) |bi| {
                    try self.writeIndent();
                    try self.w.print("__thr_{d}_{d}.join();\n", .{ fork_id, bi });
                }
                self.indent -= 1;
                try self.writeIndent();
                try self.w.writeByte('}');
            }
        },
        .using_expr => |ue| try self.emitExpr(ue.target),
        .todo_expr => |td| {
            try self.w.writeAll("@panic(");
            if (td.message) |m| try self.emitExpr(m) else try self.w.writeAll("\"todo\"");
            try self.w.writeByte(')');
        },
        .panic_expr => |pn| {
            try self.w.writeAll("@panic(");
            if (pn.message) |m| try self.emitExpr(m) else try self.w.writeAll("\"panic\"");
            try self.w.writeByte(')');
        },
        .err => try self.w.writeAll("{}"),
    }
}


pub fn operandInteger(ty: ?*const sema.Ty) ?int_range.IntType {
    const operand = ty orelse return null;
    return switch (operand.*) {
        .view => |v| v.target.isInteger(),
        else => operand.isInteger(),
    };
}


pub fn emitAssignmentOperand(self: *Emitter, expr: *const ast.Expr, op: ast.AssignOp, target: ?*const sema.Ty) Io.Writer.Error!void {
    if (target) |ty| {
        if (op == .assign and ty.isInteger() != null) {
            try self.emitIntegerOperand(expr, ty);
        } else {
            try self.emitCoercedExpr(expr, ty);
        }
    } else try self.emitExpr(expr);
}


pub fn emitIntegerOperand(self: *Emitter, expr: *const ast.Expr, target: ?*const sema.Ty) Io.Writer.Error!void {
    if (self.checked.exprType(expr)) |ty| {
        if (ty.* == .view) {
            if (ty.view.target.isInteger()) |source| {
                const integer = if (target) |t| t.isInteger() else null;
                const cast = if (integer != null and
                    (source.signed != integer.?.signed or source.bits != integer.?.bits))
                    integer
                else
                    null;
                if (cast) |t| {
                    try self.w.print("@as({c}{d}, @intCast(", .{
                        if (t.signed) @as(u8, 'i') else @as(u8, 'u'),
                        t.bits,
                    });
                }
                try self.w.writeByte('(');
                try self.emitExpr(expr);
                try self.w.writeAll(").*");
                if (cast != null) try self.w.writeAll("))");
                return;
            }
        }
    }
    if (target) |ty| {
        try self.emitCoercedExpr(expr, ty);
    } else try self.emitExpr(expr);
}


pub fn emitBinary(self: *Emitter, full_expr: *const ast.Expr, b: anytype) Io.Writer.Error!void {
    switch (b.op) {
        .pipe => {
            const pipe = self.flattenCollectionPipeline(full_expr);
            if (pipe.map_stages.len >= 2 or pipe.fold_arg != null) {
                try self.emitCollectionPipeline(full_expr, pipe, true);
                return;
            }
            // Fused `opt_or_res |> map(f) |> unwrap_or(default)` without intermediate allocation.
            if (b.right.* == .call and b.right.call.callee.* == .ident and
                std.mem.eql(u8, self.sourceOf(b.right.call.callee.ident), "unwrap_or") and
                b.right.call.args.len == 1 and b.left.* == .binary and b.left.binary.op == .pipe and
                b.left.binary.right.* == .call and b.left.binary.right.call.callee.* == .ident and
                std.mem.eql(u8, self.sourceOf(b.left.binary.right.call.callee.ident), "map") and
                b.left.binary.right.call.args.len == 1)
            {
                const inner_base = b.left.binary.left;
                const inner_ty = self.checked.exprType(inner_base);
                if (inner_ty != null and (inner_ty.?.* == .option or inner_ty.?.* == .result)) {
                    try self.emitFusedMapUnwrapOr(
                        full_expr,
                        inner_base,
                        inner_ty.?,
                        b.left.binary.right.call.args[0].value,
                        b.right.call.args[0].value,
                    );
                    return;
                }
            }
            if (b.right.* == .using_expr) {
                const ue = b.right.using_expr;
                if (ue.target.* == .call) {
                    try self.emitCall(ue.target, ue.target.call.callee, ue.target.call.args, b.left);
                } else {
                    try self.emitCall(null, ue.target, &.{}, b.left);
                }
                return;
            }
            if (b.right.* == .call) {
                try self.emitCall(b.right, b.right.call.callee, b.right.call.args, b.left);
            } else {
                try self.emitCall(null, b.right, &.{}, b.left);
            }
        },
        .concat => {
            try self.w.writeAll("aethelConcat(");
            try self.emitExpr(b.left);
            try self.w.writeAll(", ");
            try self.emitExpr(b.right);
            try self.w.writeByte(')');
        },
        .eq, .ne, .lt, .le, .gt, .ge => {
            if (self.checked.call_trait_resolutions.get(full_expr)) |tres| {
                if (tres.kind == .trait_method) {
                    const ordering_cases: ?[]const u8 = switch (b.op) {
                        .lt => ".Lt => true, else => false",
                        .le => ".Gt => false, else => true",
                        .gt => ".Gt => true, else => false",
                        .ge => ".Lt => false, else => true",
                        else => null,
                    };
                    if (ordering_cases != null) try self.w.writeAll("(switch (");
                    if (b.op == .ne) try self.w.writeAll("(!(");
                    try self.emitWitnessExpr(tres.kind.trait_method.witness);
                    try self.w.writeByte('.');
                    try self.emitIdent(tres.kind.trait_method.method_name);
                    try self.w.writeByte('(');
                    try self.emitExpr(b.left);
                    try self.w.writeAll(", ");
                    try self.emitExpr(b.right);
                    try self.w.writeByte(')');
                    if (b.op == .ne) try self.w.writeAll("))");
                    if (ordering_cases) |cases| try self.w.print(") {{ {s} }})", .{cases});
                    return;
                }
            }
            const lt = self.checked.exprType(b.left);
            const rt = self.checked.exprType(b.right);
            if (b.op == .eq or b.op == .ne) {
                if (lt != null and (lt.?.* == .record or lt.?.* == .applied)) {
                    if (b.op == .ne) try self.w.writeAll("(!(");
                    try self.w.writeAll("std.meta.eql(");
                    try self.emitExpr(b.left);
                    try self.w.writeAll(", ");
                    try self.emitExpr(b.right);
                    try self.w.writeByte(')');
                    if (b.op == .ne) try self.w.writeAll("))");
                    return;
                }
            }
            if ((lt != null and (lt.?.* == .f32 or lt.?.* == .f64)) or
                (rt != null and (rt.?.* == .f32 or rt.?.* == .f64)))
            {
                const f_target: sema.Ty = if ((lt != null and lt.?.* == .f64) or (rt != null and rt.?.* == .f64)) .f64 else .f32;
                try self.w.writeByte('(');
                try self.emitCoercedExpr(b.left, &f_target);
                try self.w.print(" {s} ", .{b.op.symbol()});
                try self.emitCoercedExpr(b.right, &f_target);
                try self.w.writeByte(')');
                return;
            }
            const li = operandInteger(lt);
            const ri = operandInteger(rt);
            const l_lit = self.isUnsizedIntLit(b.left) != null;
            const r_lit = self.isUnsizedIntLit(b.right) != null;
            const target: ?sema.Ty = if (li != null and ri != null) .{
                .int = if (r_lit and !l_lit) li.? else if (l_lit and !r_lit) ri.? else commonIntType(li.?, ri.?),
            } else null;

            try self.w.writeByte('(');
            try self.emitIntegerOperand(b.left, if (target) |*ty| ty else null);
            try self.w.print(" {s} ", .{b.op.symbol()});
            try self.emitIntegerOperand(b.right, if (target) |*ty| ty else null);
            try self.w.writeByte(')');
        },
        .and_op, .or_op => {
            if (b.op == .and_op and (try self.tryEmitFusedPackedBoolConj(full_expr))) {
                return;
            }
            const sym = if (b.op == .and_op) "and" else "or";
            try self.w.writeByte('(');
            try self.emitExpr(b.left);
            try self.w.print(" {s} ", .{sym});
            try self.emitExpr(b.right);
            try self.w.writeByte(')');
        },
        .add_sat, .sub_sat, .mul_sat => {
            const res_ty = self.checked.exprType(full_expr);
            if (res_ty != null and res_ty.?.* == .int_range) {
                const ir = res_ty.?.int_range;
                if (ir.range == .bounded and ir.synthesized.bits <= 126) {
                    const bounds = ir.range.bounded;
                    const op_sym: []const u8 = switch (b.op) {
                        .add_sat => "+",
                        .sub_sat => "-",
                        .mul_sat => "*",
                        else => unreachable,
                    };
                    try self.w.print("aethelClamp({c}{d}, (@as(i128, ", .{
                        if (ir.synthesized.signed) @as(u8, 'i') else @as(u8, 'u'),
                        ir.synthesized.bits,
                    });
                    if (b.op == .sub_sat) try self.emitIntegerOperand(b.left, null) else try self.emitExpr(b.left);
                    try self.w.print(") {s} @as(i128, ", .{op_sym});
                    if (b.op == .sub_sat) try self.emitIntegerOperand(b.right, null) else try self.emitExpr(b.right);
                    try self.w.print(")), {d}, {d})", .{ bounds.lo, bounds.hi });
                    return;
                }
            }
            try self.emitTypedBinOp(full_expr, b.op, b.left, b.right);
        },
        .add_wrap, .sub_wrap, .mul_wrap => {
            try self.emitTypedBinOp(full_expr, b.op, b.left, b.right);
        },
        .add, .sub, .mul, .bit_or, .bit_xor, .bit_and => {
            if (self.checked.call_trait_resolutions.get(full_expr)) |tres| {
                if (tres.kind == .trait_method) {
                    try self.emitWitnessExpr(tres.kind.trait_method.witness);
                    try self.w.writeByte('.');
                    try self.emitIdent(tres.kind.trait_method.method_name);
                    try self.w.writeByte('(');
                    try self.emitExpr(b.left);
                    try self.w.writeAll(", ");
                    try self.emitExpr(b.right);
                    try self.w.writeByte(')');
                    return;
                }
            }
            try self.emitTypedBinOp(full_expr, b.op, b.left, b.right);
        },
        .div_checked, .rem_checked => {
            const res_ty = self.checked.exprType(full_expr);
            const inner_it: int_range.IntType = if (res_ty != null and res_ty.?.* == .option)
                res_ty.?.option.isInteger() orelse .{ .signed = false, .bits = 64 }
            else
                .{ .signed = false, .bits = 64 };
            const lt = self.checked.exprType(b.left);
            const rt = self.checked.exprType(b.right);
            const li = if (lt) |t| t.isInteger() else null;
            const ri = if (rt) |t| t.isInteger() else null;
            var calc_it = inner_it;
            if (li) |l| calc_it = commonIntType(calc_it, l);
            if (ri) |r| calc_it = commonIntType(calc_it, r);
            const calc_ty = sema.Ty{ .int = calc_it };
            const need_cast = calc_it.signed != inner_it.signed or calc_it.bits != inner_it.bits;
            const lbl = self.nextLabel();
            const i_sign: u8 = if (inner_it.signed) 'i' else 'u';
            const c_sign: u8 = if (calc_it.signed) 'i' else 'u';
            try self.w.print("blk_{d}: {{ const __lhs: {c}{d} = ", .{ lbl, c_sign, calc_it.bits });
            try self.emitCoercedExpr(b.left, &calc_ty);
            try self.w.print("; const __rhs: {c}{d} = ", .{ c_sign, calc_it.bits });
            try self.emitCoercedExpr(b.right, &calc_ty);
            try self.w.print("; if (__rhs == 0) break :blk_{d} @as(?{c}{d}, null); ", .{ lbl, i_sign, inner_it.bits });
            if (b.op == .div_checked) {
                if (calc_it.signed) {
                    try self.w.print("if (__lhs == std.math.minInt({c}{d}) and __rhs == -1) break :blk_{d} @as(?{c}{d}, null); ", .{
                        c_sign, calc_it.bits, lbl, i_sign, inner_it.bits,
                    });
                    try self.w.writeAll("const __q = @divTrunc(__lhs, __rhs); ");
                } else {
                    try self.w.writeAll("const __q = __lhs / __rhs; ");
                }
            } else {
                if (calc_it.signed) {
                    try self.w.print("if (__rhs == -1) break :blk_{d} @as(?{c}{d}, 0); ", .{ lbl, i_sign, inner_it.bits });
                    try self.w.writeAll("const __q = @rem(__lhs, __rhs); ");
                } else {
                    try self.w.writeAll("const __q = __lhs % __rhs; ");
                }
            }
            if (need_cast) {
                try self.w.print("if (__q < std.math.minInt({c}{d}) or __q > std.math.maxInt({c}{d})) break :blk_{d} @as(?{c}{d}, null); break :blk_{d} @as(?{c}{d}, @intCast(__q)); }}", .{
                    i_sign, inner_it.bits, i_sign, inner_it.bits, lbl, i_sign, inner_it.bits, lbl, i_sign, inner_it.bits,
                });
            } else {
                try self.w.print("break :blk_{d} @as(?{c}{d}, __q); }}", .{ lbl, i_sign, inner_it.bits });
            }
        },
        .div, .rem => {
            if (b.op == .div) {
                if (self.checked.call_trait_resolutions.get(full_expr)) |tres| {
                    if (tres.kind == .trait_method) {
                        try self.emitWitnessExpr(tres.kind.trait_method.witness);
                        try self.w.writeByte('.');
                        try self.emitIdent(tres.kind.trait_method.method_name);
                        try self.w.writeByte('(');
                        try self.emitExpr(b.left);
                        try self.w.writeAll(", ");
                        try self.emitExpr(b.right);
                        try self.w.writeByte(')');
                        return;
                    }
                }
            }
            const res_ty = self.checked.exprType(full_expr);
            const lt = self.checked.exprType(b.left);
            const rt = self.checked.exprType(b.right);
            const target_opt = if (res_ty) |t| t.isInteger() else null;
            const li = if (lt) |t| t.isInteger() else null;
            const ri = if (rt) |t| t.isInteger() else null;
            if (target_opt) |target_it| {
                var calc_it = target_it;
                if (li != null and ri != null) {
                    calc_it = commonIntType(commonIntType(li.?, ri.?), target_it);
                }
                const need_cast = calc_it.signed != target_it.signed or calc_it.bits != target_it.bits;
                const calc_ty = sema.Ty{ .int = calc_it };
                if (need_cast) {
                    try self.w.print("@as({c}{d}, @intCast(", .{
                        if (target_it.signed) @as(u8, 'i') else @as(u8, 'u'),
                        target_it.bits,
                    });
                }
                if (calc_it.signed) {
                    const fn_name = if (b.op == .div) "@divTrunc(" else "@rem(";
                    try self.w.writeAll(fn_name);
                    try self.emitCoercedExpr(b.left, &calc_ty);
                    try self.w.writeAll(", ");
                    try self.emitCoercedExpr(b.right, &calc_ty);
                    try self.w.writeByte(')');
                } else {
                    try self.w.writeByte('(');
                    try self.emitCoercedExpr(b.left, &calc_ty);
                    try self.w.print(" {s} ", .{b.op.symbol()});
                    try self.emitCoercedExpr(b.right, &calc_ty);
                    try self.w.writeByte(')');
                }
                if (need_cast) {
                    try self.w.writeAll("))");
                }
                return;
            }
            try self.emitTypedBinOp(full_expr, b.op, b.left, b.right);
        },
        .shl, .shr => {
            const res_ty = self.checked.exprType(full_expr);
            const lt = self.checked.exprType(b.left);
            const rt = self.checked.exprType(b.right);
            const target_opt = if (res_ty) |t| t.isInteger() else null;
            const li = if (lt) |t| t.isInteger() else null;
            const ri = if (rt) |t| t.isInteger() else null;
            if (target_opt) |target_it| {
                const base_it = if (li) |l| commonIntType(l, target_it) else target_it;
                const r2_range: ?int_range.IntRange = if (rt) |t| t.rangeOf() else null;
                const shift_min_bits: u16 = if (r2_range != null and r2_range.? == .bounded and r2_range.?.bounded.hi >= 0)
                    @min(@as(u16, 65535), @as(u16, @intCast(@min(r2_range.?.bounded.hi, 65534))) + 1)
                else if (ri) |r|
                    @min(@as(u16, 65535), @as(u16, 1) << @min(@as(u4, 15), @as(u4, @intCast(@min(r.bits, 15)))))
                else
                    base_it.bits;
                const calc_it = int_range.IntType{
                    .signed = base_it.signed,
                    .bits = @max(base_it.bits, shift_min_bits),
                };
                const need_cast = calc_it.signed != target_it.signed or calc_it.bits != target_it.bits;
                const calc_ty = sema.Ty{ .int = calc_it };
                if (need_cast) {
                    try self.w.print("@as({c}{d}, @intCast(", .{
                        if (target_it.signed) @as(u8, 'i') else @as(u8, 'u'),
                        target_it.bits,
                    });
                }
                try self.w.writeByte('(');
                try self.emitCoercedExpr(b.left, &calc_ty);
                try self.w.print(" {s} @as(std.math.Log2Int({c}{d}), @intCast(", .{
                    b.op.symbol(),
                    if (calc_it.signed) @as(u8, 'i') else @as(u8, 'u'),
                    calc_it.bits,
                });
                try self.emitExpr(b.right);
                try self.w.writeAll(")))");
                if (need_cast) {
                    try self.w.writeAll("))");
                }
                return;
            }
            try self.emitTypedBinOp(full_expr, b.op, b.left, b.right);
        },
        .range, .range_eq => {
            try self.emitExpr(b.left);
        },
    }
}


pub fn intTypeCovers(outer: int_range.IntType, inner: int_range.IntType) bool {
    if (!outer.signed) {
        return !inner.signed and outer.bits >= inner.bits;
    }
    if (inner.signed) {
        return outer.bits >= inner.bits;
    }
    return outer.bits > inner.bits;
}


pub fn emitTypedBinOp(
    self: *Emitter,
    full_expr: *const ast.Expr,
    op: ast.BinaryOp,
    left: *const ast.Expr,
    right: *const ast.Expr,
) Io.Writer.Error!void {
    const sym = op.symbol();
    const res_ty = self.checked.exprType(full_expr);
    const lt = self.checked.exprType(left);
    const rt = self.checked.exprType(right);
    const res_it = if (res_ty) |t| t.isInteger() else null;
    const li = if (lt) |t| t.isInteger() else null;
    const ri = if (rt) |t| t.isInteger() else null;

    if (res_it) |target_it| {
        if (op != .add_wrap and op != .sub_wrap and op != .mul_wrap and
            op != .add_sat and op != .sub_sat and op != .mul_sat and
            li != null and ri != null and
            (!intTypeCovers(target_it, li.?) or !intTypeCovers(target_it, ri.?)))
        {
            const base_it = commonIntType(li.?, ri.?);
            const need_signed = base_it.signed or target_it.signed or op == .sub;
            const extra: u16 = if (!base_it.signed and need_signed) 2 else 1;
            const calc_bits: u16 = switch (op) {
                .add, .sub => @min(@as(u16, 65535), @max(li.?.bits, ri.?.bits) +| extra),
                .mul => @min(@as(u16, 65535), (li.?.bits +| ri.?.bits) +| (if (need_signed and !base_it.signed) @as(u16, 1) else @as(u16, 0))),
                // Bitwise ops compute at the common operand width: the result is never
                // wider, and sema's interval analysis guarantees it fits the target.
                .bit_and, .bit_or, .bit_xor => base_it.bits,
                else => base_it.bits,
            };
            const calc_it = int_range.IntType{ .signed = need_signed, .bits = calc_bits };
            const calc_ty = sema.Ty{ .int = calc_it };
            try self.w.print("@as({c}{d}, @intCast((", .{
                if (target_it.signed) @as(u8, 'i') else @as(u8, 'u'),
                target_it.bits,
            });
            try self.emitCoercedExpr(left, &calc_ty);
            try self.w.print(" {s} ", .{sym});
            try self.emitCoercedExpr(right, &calc_ty);
            try self.w.writeAll(")))");
            return;
        }
        try self.w.writeByte('(');
        if (op == .sub_sat) {
            try self.emitIntegerOperand(left, res_ty);
            try self.w.print(" {s} ", .{sym});
            try self.emitIntegerOperand(right, res_ty);
        } else {
            try self.emitCoercedExpr(left, res_ty.?);
            try self.w.print(" {s} ", .{sym});
            try self.emitCoercedExpr(right, res_ty.?);
        }
        try self.w.writeByte(')');
        return;
    }
    if (res_ty != null and (res_ty.?.* == .f32 or res_ty.?.* == .f64)) {
        try self.w.writeByte('(');
        try self.emitCoercedExpr(left, res_ty.?);
        try self.w.print(" {s} ", .{sym});
        try self.emitCoercedExpr(right, res_ty.?);
        try self.w.writeByte(')');
        return;
    }
    try self.w.writeByte('(');
    try self.emitExpr(left);
    try self.w.print(" {s} ", .{sym});
    try self.emitExpr(right);
    try self.w.writeByte(')');
}


pub fn builtinPrintMode(self: *const Emitter, callee: *const ast.Expr) ?struct { newline: bool, to_stderr: bool } {
    const name: []const u8 = switch (callee.*) {
        .ident => |sp| self.sourceOf(sp),
        .field => |fld| blk: {
            if (fld.target.* == .ident and std.mem.eql(u8, self.sourceOf(fld.target.ident), "io")) {
                break :blk self.sourceOf(fld.name);
            }
            return null;
        },
        else => return null,
    };
    if (std.mem.eql(u8, name, "println")) return .{ .newline = true, .to_stderr = false };
    if (std.mem.eql(u8, name, "print")) return .{ .newline = false, .to_stderr = false };
    if (std.mem.eql(u8, name, "eprintln")) return .{ .newline = true, .to_stderr = true };
    if (std.mem.eql(u8, name, "eprint")) return .{ .newline = false, .to_stderr = true };
    return null;
}


pub fn emitCall(
    self: *Emitter,
    call_expr: ?*const ast.Expr,
    callee: *const ast.Expr,
    args: []const ast.CallArg,
    piped_recv: ?*const ast.Expr,
) Io.Writer.Error!void {
    // 1. Built-in I/O (`println`, `print`, `eprintln`, `eprint` and `io.*`)
    if (self.builtinPrintMode(callee)) |pm| {
        try self.w.writeAll("aethelPrint(.{ ");
        var first = true;
        if (piped_recv) |pr| {
            try self.emitExpr(pr);
            first = false;
        }
        for (args) |arg| {
            if (!first) try self.w.writeAll(", ");
            first = false;
            try self.emitExpr(arg.value);
        }
        try self.w.print(" }}, {s}, {s})", .{
            if (pm.newline) "true" else "false",
            if (pm.to_stderr) "true" else "false",
        });
        return;
    }

    // 1a. std/* dynamic containers & string intrinsics
    if (call_expr) |ce| {
        if (self.checked.pool_intrinsic_calls.get(ce)) |pool_intr| {
            try self.emitPoolIntrinsicCall(ce, pool_intr.operation, args, piped_recv);
            return;
        }
        if (self.checked.std_intrinsic_calls.get(ce)) |intr| {
            try self.emitStdIntrinsicCall(intr, args, piped_recv);
            return;
        }
    }

    // 1b. In-place collection pipeline (`fleet |> map_in_place(fn(e) { ... })`)
    if (callee.* == .ident and std.mem.eql(u8, self.sourceOf(callee.ident), "map_in_place") and
        piped_recv != null and args.len == 1 and args[0].value.* == .lambda)
    {
        const pipe = CollectionPipeline{
            .base = piped_recv.?,
            .map_stages = self.alloc.dupe(*const ast.Expr, &.{args[0].value}) catch &.{args[0].value},
            .fold_arg = null,
            .fold_init = null,
        };
        try self.emitCollectionPipeline(call_expr, pipe, call_expr != null);
        return;
    }

    // 1b-1b. Explicit `drop(x)` builtin
    if (callee.* == .ident and std.mem.eql(u8, self.sourceOf(callee.ident), "drop") and piped_recv == null and args.len == 1) {
        const dlbl = self.nextLabel();
        try self.w.print("(blk_{d}: {{ const __drop_{d} = ", .{ dlbl, dlbl });
        try self.emitExpr(args[0].value);
        try self.w.print("; _ = __drop_{d}; break :blk_{d} {{}}; }})", .{ dlbl, dlbl });
        return;
    }

    // 1b-2. Fallible in-place collection pipeline (`fleet |> try_map_in_place(fn(e) { ... })`)
    if (callee.* == .ident and std.mem.eql(u8, self.sourceOf(callee.ident), "try_map_in_place") and
        ((piped_recv != null and args.len == 1) or (piped_recv == null and args.len == 2)))
    {
        const recv_expr = piped_recv orelse args[0].value;
        const fn_expr = if (piped_recv != null) args[0].value else args[1].value;
        const res_ty = if (call_expr) |ce| self.checked.exprType(ce) else null;
        const lbl = self.nextLabel();
        try self.w.print("__tmap_{d}: {{\n", .{lbl});
        self.indent += 1;
        try self.writeIndent();
        try self.w.print("const __tmap_bak_{d} = ", .{lbl});
        try self.emitExpr(recv_expr);
        try self.w.writeAll(";\n");
        try self.writeIndent();
        try self.w.writeAll("for (&");
        try self.emitExpr(recv_expr);
        try self.w.print(") |*__tmap_el_{d}| {{\n", .{lbl});
        self.indent += 1;
        if (fn_expr.* == .lambda) {
            const lam = fn_expr.lambda;
            if (lam.params.len > 0) {
                const p0 = self.sourceOf(lam.params[0].name);
                try self.writeIndent();
                try self.w.writeAll("const ");
                try self.emitIdent(p0);
                try self.w.print(" = __tmap_el_{d};\n", .{lbl});
            }
            try self.writeIndent();
            try self.w.print("const __tmap_res_{d} = ", .{lbl});
            try self.emitBlockExpr(&lam.body);
            try self.w.writeAll(";\n");
        } else {
            try self.writeIndent();
            try self.w.print("const __tmap_res_{d} = (", .{lbl});
            try self.emitExpr(fn_expr);
            try self.w.print(")(__tmap_el_{d}.*);\n", .{lbl});
        }
        try self.writeIndent();
        try self.w.print("switch (__tmap_res_{d}) {{\n", .{lbl});
        self.indent += 1;
        try self.writeIndent();
        try self.w.writeAll(".Ok => {},\n");
        try self.writeIndent();
        try self.w.print(".Err => |__tmap_e_{d}| {{\n", .{lbl});
        self.indent += 1;
        try self.writeIndent();
        try self.emitExpr(recv_expr);
        try self.w.print(" = __tmap_bak_{d};\n", .{lbl});
        try self.writeIndent();
        if (res_ty) |rt| {
            try self.w.print("break :__tmap_{d} @as(", .{lbl});
            try self.emitTy(rt);
            try self.w.print(", .{{ .Err = __tmap_e_{d} }});\n", .{lbl});
        } else {
            try self.w.print("break :__tmap_{d} .{{ .Err = __tmap_e_{d} }};\n", .{ lbl, lbl });
        }
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("},\n");
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("}\n");
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("}\n");
        try self.writeIndent();
        if (res_ty) |rt| {
            try self.w.print("break :__tmap_{d} @as(", .{lbl});
            try self.emitTy(rt);
            try self.w.writeAll(", .{ .Ok = {} });\n");
        } else {
            try self.w.print("break :__tmap_{d} .{{ .Ok = {{}} }};\n", .{lbl});
        }
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeByte('}');
        return;
    }

    // 1c. Option/Result categorical combinators (`map`, `and_then`, `unwrap_or`, `ok_or`)
    if (callee.* == .ident) {
        const cname = self.sourceOf(callee.ident);
        if ((std.mem.eql(u8, cname, "map") or std.mem.eql(u8, cname, "and_then") or
            std.mem.eql(u8, cname, "unwrap_or") or std.mem.eql(u8, cname, "ok_or")) and
            ((piped_recv != null and args.len == 1) or (piped_recv == null and args.len == 2)))
        {
            const recv_expr = piped_recv orelse args[0].value;
            const comb_val = if (piped_recv != null) args[0].value else args[1].value;
            if (self.checked.exprType(recv_expr)) |rty| {
                if (rty.* == .option or rty.* == .result) {
                    try self.emitOptionResultCombinator(call_expr, cname, recv_expr, rty, comb_val);
                    return;
                }
            }
        }
        if ((std.mem.eql(u8, cname, "min") or std.mem.eql(u8, cname, "max")) and piped_recv == null and args.len == 2) {
            try self.w.print("@{s}(", .{cname});
            try self.emitExpr(args[0].value);
            try self.w.writeAll(", ");
            try self.emitExpr(args[1].value);
            try self.w.writeByte(')');
            return;
        }
    }

    // 2. ADT constructor calls (`Moving(12)`, `Status.Moving(12)`, `Ok(...)`, `Err(...)`, `Some(...)`)
    if (callee.* == .upper_ident) {
        const cname = self.sourceOf(callee.upper_ident);
        const call_ty = if (call_expr) |ce| self.checked.exprType(ce) else null;
        if (std.mem.eql(u8, cname, "Some") and args.len == 1) {
            if (isOptionalIdentity(call_ty)) {
                try self.emitTy(call_ty.?);
                try self.w.writeAll(".some(");
                try self.emitCoercedExpr(args[0].value, call_ty.?.option);
                try self.w.writeByte(')');
            } else if (call_ty != null and call_ty.?.* == .option and call_ty.?.option.* != .err) {
                try self.w.writeAll("@as(?");
                try self.emitTy(call_ty.?.option);
                try self.w.writeAll(", ");
                try self.emitCoercedExpr(args[0].value, call_ty.?.option);
                try self.w.writeByte(')');
            } else {
                try self.w.writeAll("@as(?@TypeOf(");
                try self.emitExpr(args[0].value);
                try self.w.writeAll("), ");
                try self.emitExpr(args[0].value);
                try self.w.writeByte(')');
            }
            return;
        }
        if ((std.mem.eql(u8, cname, "Ok") or std.mem.eql(u8, cname, "Err")) and args.len == 1) {
            if (call_ty != null and call_ty.?.* == .result and
                call_ty.?.result.ok.* != .err and call_ty.?.result.err.* != .err)
            {
                try self.emitTy(call_ty.?);
                try self.w.print("{{ .{s} = ", .{cname});
                const payload_ty = if (std.mem.eql(u8, cname, "Ok")) call_ty.?.result.ok else call_ty.?.result.err;
                try self.emitCoercedExpr(args[0].value, payload_ty);
                try self.w.writeAll(" }");
            } else {
                try self.w.print(".{{ .{s} = ", .{cname});
                if (args.len > 0) try self.emitExpr(args[0].value) else try self.w.writeAll("{}");
                try self.w.writeAll(" }");
            }
            return;
        }
        if (self.findCheckedVariant(null, cname)) |found| {
            try self.emitADTConstruct(found.aidx, found.vidx, args);
            return;
        }
    }
    if (callee.* == .field and callee.field.target.* == .upper_ident) {
        const adt_name = self.sourceOf(callee.field.target.upper_ident);
        const var_name = self.sourceOf(callee.field.name);
        if (self.findCheckedVariant(adt_name, var_name)) |found| {
            try self.emitADTConstruct(found.aidx, found.vidx, args);
            return;
        }
    }

    // 3. Regular user / extern function call (including module-qualified, generic comptime args, FFI slices, and closures).
    if (call_expr != null and callee.* == .field) {
        if (self.checked.resolvedCallName(callee) == null) {
            const call_ty = self.checked.exprType(call_expr.?);
            if (call_ty != null and call_ty.?.* == .adt) {
                const adt_def = &self.checked.adts[call_ty.?.adt];
                const var_name = self.sourceOf(callee.field.name);
                if (self.findCheckedVariant(adt_def.name, var_name)) |found| {
                    try self.emitADTConstruct(found.aidx, found.vidx, args);
                    return;
                }
            }
        }
    }

    const trait_res_opt: ?sema.CallTraitResolution = if (call_expr) |ce| self.checked.call_trait_resolutions.get(ce) else null;
    if (trait_res_opt) |tres| {
        if (tres.kind == .trait_method) {
            const tm = tres.kind.trait_method;
            try self.emitWitnessExpr(tm.witness);
            try self.w.writeByte('.');
            try self.emitIdent(tm.method_name);
            try self.w.writeByte('(');
            var emitted_any = false;
            for (tres.type_args) |ta| {
                if (emitted_any) try self.w.writeAll(", ");
                emitted_any = true;
                try self.emitTy(ta);
            }
            if (piped_recv) |pr| {
                if (emitted_any) try self.w.writeAll(", ");
                emitted_any = true;
                try self.emitCallArg(pr, null);
            }
            for (args) |arg| {
                if (emitted_any) try self.w.writeAll(", ");
                emitted_any = true;
                try self.emitCallArg(arg.value, null);
            }
            try self.w.writeByte(')');
            return;
        }
    }

    const resolved_name = self.checked.resolvedCallName(callee);
    const cf: ?*const sema.CheckedFunction = if (resolved_name) |rn|
        self.findCheckedFn(rn)
    else if (callee.* == .ident and self.lookupScopeVar(self.sourceOf(callee.ident)) == null)
        self.findCheckedFn(self.sourceOf(callee.ident))
    else
        null;
    if (cf == null) {
        const callee_ty = self.checked.exprType(callee);
        const is_fn_val = (callee_ty != null and callee_ty.?.* == .fn_ty) or
            (callee.* == .ident and self.lookupScopeVar(self.sourceOf(callee.ident)) != null);
        if (is_fn_val) {
            try self.w.writeAll("aethelCall(");
            try self.emitExpr(callee);
            try self.w.writeAll(", .{ ");
            var first_c = true;
            if (piped_recv) |pr| {
                first_c = false;
                const p0: ?*const sema.Ty = if (callee_ty != null and callee_ty.?.* == .fn_ty and callee_ty.?.fn_ty.params.len > 0)
                    callee_ty.?.fn_ty.params[0]
                else
                    null;
                try self.emitCallArg(pr, p0);
            }
            const r_off: usize = if (piped_recv != null) 1 else 0;
            for (args, 0..) |arg, ai| {
                if (!first_c) try self.w.writeAll(", ");
                first_c = false;
                const pidx = ai + r_off;
                const pt: ?*const sema.Ty = if (callee_ty != null and callee_ty.?.* == .fn_ty and pidx < callee_ty.?.fn_ty.params.len)
                    callee_ty.?.fn_ty.params[pidx]
                else
                    null;
                try self.emitCallArg(arg.value, pt);
            }
            try self.w.writeAll(" })");
            return;
        }
    }

    const total_offset: usize = if (piped_recv != null) 1 else 0;
    var has_ffi_marshaled = false;
    if (cf != null and cf.?.has_extern_abi) {
        for (cf.?.param_types) |pt| {
            if (self.hasExternMarshaledArg(pt)) {
                has_ffi_marshaled = true;
                break;
            }
        }
    }

    if (cf != null and cf.?.has_extern_abi and has_ffi_marshaled) {
        const ret_void = isVoidTy(cf.?.ret_type);
        const lbl = self.nextLabel();
        if (ret_void) {
            try self.w.writeAll("{ ");
        } else {
            try self.w.print("blk_{d}: {{ ", .{lbl});
        }
        for (cf.?.param_types, 0..) |pt, pidx| {
            if (!self.hasExternMarshaledArg(pt) or pt.* == .fn_ty) continue;
            const arg_val: *const ast.Expr = if (piped_recv != null and pidx == 0)
                piped_recv.?
            else if (pidx >= total_offset and (pidx - total_offset) < args.len)
                args[pidx - total_offset].value
            else
                continue;
            try self.w.print("const __ffi_{d}_{d}: ", .{ lbl, pidx });
            try self.emitTy(pt);
            try self.w.writeAll(" = ");
            if (isByteFieldSliceArg(self, arg_val, pt)) {
                try self.w.writeAll(if (pt.slice.mutable) "@as(*[1]u8, @ptrCast(&" else "@as(*const [1]u8, @ptrCast(&");
                try self.emitExpr(arg_val);
                try self.w.writeAll("))");
            } else {
                try self.emitCoercedExpr(arg_val, pt);
            }
            try self.w.writeAll("; ");
        }
        if (!ret_void) {
            try self.w.print("break :blk_{d} ", .{lbl});
        }
        try self.emitIdent(cf.?.rust_sym orelse cf.?.name);
        try self.w.writeByte('(');
        var first_arg = true;
        for (cf.?.param_types, 0..) |pt, pidx| {
            const is_sl = pt.* == .slice or (pt.* == .view and pt.view.target.* == .slice);
            if (pt.* == .string) {
                if (!first_arg) try self.w.writeAll(", ");
                first_arg = false;
                try self.w.print("(if (__ffi_{d}_{d}.len == 0) @as([*]const u8, @ptrFromInt(1)) else __ffi_{d}_{d}.ptr), __ffi_{d}_{d}.len", .{ lbl, pidx, lbl, pidx, lbl, pidx });
            } else if (pt.* == .fn_ty) {
                if (!first_arg) try self.w.writeAll(", ");
                first_arg = false;
                const arg_val: ?*const ast.Expr = if (piped_recv != null and pidx == 0)
                    piped_recv.?
                else if (pidx >= total_offset and (pidx - total_offset) < args.len)
                    args[pidx - total_offset].value
                else
                    null;
                if (arg_val) |av| {
                    try self.emitExternCallbackTrampoline(pt.fn_ty, av);
                } else {
                    try self.w.writeAll("undefined");
                }
            } else if (is_sl) {
                if (!first_arg) try self.w.writeAll(", ");
                first_arg = false;
                try self.w.print("__ffi_{d}_{d}.ptr, __ffi_{d}_{d}.len", .{ lbl, pidx, lbl, pidx });
            } else if (self.tyBackingKind(pt)) |bk| {
                switch (bk.kind) {
                    .soa => {
                        const fidxs = self.findPathBorrowFieldIndices(bk.ridx, pt);
                        const rec = &self.checked.records[bk.ridx];
                        for (fidxs) |fi| {
                            if (!first_arg) try self.w.writeAll(", ");
                            first_arg = false;
                            try self.w.print("__ffi_{d}_{d}.", .{ lbl, pidx });
                            try self.emitIdent(rec.fields[fi].name);
                            try self.w.writeAll(".ptr");
                        }
                        if (!first_arg) try self.w.writeAll(", ");
                        first_arg = false;
                        try self.w.print("__ffi_{d}_{d}.len", .{ lbl, pidx });
                    },
                    .aosoa => {
                        if (!first_arg) try self.w.writeAll(", ");
                        first_arg = false;
                        try self.w.print("__ffi_{d}_{d}.tiles.ptr, __ffi_{d}_{d}.base_elem, __ffi_{d}_{d}.len", .{ lbl, pidx, lbl, pidx, lbl, pidx });
                    },
                    .aos_slice => {},
                }
            } else {
                if (!first_arg) try self.w.writeAll(", ");
                first_arg = false;
                const arg_val: ?*const ast.Expr = if (piped_recv != null and pidx == 0)
                    piped_recv.?
                else if (pidx >= total_offset and (pidx - total_offset) < args.len)
                    args[pidx - total_offset].value
                else
                    null;
                if (arg_val) |av| {
                    try self.emitCallArg(av, pt);
                }
            }
        }
        try self.w.writeAll("); }");
        return;
    }

    if (cf) |f| {
        try self.emitIdent(if (f.has_extern_abi) (f.rust_sym orelse f.name) else f.name);
    } else {
        try self.emitExpr(callee);
    }
    try self.w.writeByte('(');

    var emitted_any = false;
    if (cf != null and cf.?.type_params.len > 0) {
        const targs = if (call_expr) |ce| self.checked.callTypeArgs(ce) else null;
        for (cf.?.type_params, 0..) |tp, ti| {
            if (emitted_any) try self.w.writeAll(", ");
            emitted_any = true;
            if (targs != null and ti < targs.?.len) {
                try self.emitTy(targs.?[ti]);
            } else {
                try self.w.print("__T_{s}", .{tp});
            }
        }
    }
    if (cf != null and (cf.?.hkt_params.len > 0 or cf.?.constraint_count > 0)) {
        for (cf.?.hkt_params, 0..) |hp, hi| {
            if (emitted_any) try self.w.writeAll(", ");
            emitted_any = true;
            const hn: ?[]const u8 = if (trait_res_opt != null and hi < trait_res_opt.?.hkt_args.len) trait_res_opt.?.hkt_args[hi] else hp;
            try self.emitHKTTypeArg(hn);
        }
        if (trait_res_opt) |tres| {
            for (tres.witnesses) |w| {
                if (emitted_any) try self.w.writeAll(", ");
                emitted_any = true;
                try self.emitWitnessExpr(w);
            }
        } else {
            for (0..cf.?.constraint_count) |wi| {
                if (emitted_any) try self.w.writeAll(", ");
                emitted_any = true;
                try self.w.print("__W_{d}", .{wi});
            }
        }
    }
    const targs_opt: ?[]const *const sema.Ty = if (call_expr) |ce| self.checked.callTypeArgs(ce) else null;
    if (piped_recv) |pr| {
        if (emitted_any) try self.w.writeAll(", ");
        emitted_any = true;
        const param_ty: ?*const sema.Ty = if (cf != null and cf.?.param_types.len > 0)
            self.substCallParamTy(cf.?, targs_opt, cf.?.param_types[0])
        else
            null;
        try self.emitCallArg(pr, param_ty);
    }
    for (args, 0..) |arg, ai| {
        if (emitted_any) try self.w.writeAll(", ");
        emitted_any = true;
        const pidx = ai + total_offset;
        const param_ty: ?*const sema.Ty = if (cf != null and pidx < cf.?.param_types.len)
            self.substCallParamTy(cf.?, targs_opt, cf.?.param_types[pidx])
        else
            null;
        try self.emitCallArg(arg.value, param_ty);
    }
    try self.w.writeByte(')');
}


pub fn emitHKTTypeArg(self: *Emitter, hname: ?[]const u8) Io.Writer.Error!void {
    const hn = hname orelse "Option";
    if (std.mem.eql(u8, hn, "Option")) {
        try self.w.writeAll("struct { fn apply(comptime __A: type) type { return ?__A; } }.apply");
        return;
    }
    if (std.mem.eql(u8, hn, "f") or std.mem.eql(u8, hn, "g") or (hn.len > 0 and hn[0] >= 'a' and hn[0] <= 'z')) {
        try self.w.print("__F_{s}", .{hn});
        return;
    }
    try self.w.print("struct {{ fn apply(comptime __A: type) type {{ return {s}(__A); }} }}.apply", .{hn});
}


pub fn emitWitnessExpr(self: *Emitter, w: sema.ResolvedWitness) Io.Writer.Error!void {
    switch (w) {
        .param => |pidx| try self.w.print("__W_{d}", .{pidx}),
        .concrete => |cw| {
            const inst = self.checked.instances[cw.inst_idx];
            try self.w.print("__Inst_{s}", .{inst.name});
            const is_generic = inst.type_params.len > 0 or inst.hkt_params.len > 0 or inst.constraints.len > 0;
            if (is_generic) {
                try self.w.writeByte('(');
                var comma = false;
                for (cw.type_args) |ta| {
                    if (comma) try self.w.writeAll(", ");
                    comma = true;
                    try self.emitTy(ta);
                }
                for (inst.hkt_params) |hp| {
                    if (comma) try self.w.writeAll(", ");
                    comma = true;
                    try self.emitHKTTypeArg(hp);
                }
                for (cw.sub_witnesses) |sw| {
                    if (comma) try self.w.writeAll(", ");
                    comma = true;
                    try self.emitWitnessExpr(sw);
                }
                try self.w.writeByte(')');
            }
        },
    }
}


pub fn substCallParamTy(
    self: *const Emitter,
    cf: *const sema.CheckedFunction,
    targs_opt: ?[]const *const sema.Ty,
    param_ty: *const sema.Ty,
) *const sema.Ty {
    const targs = targs_opt orelse return param_ty;
    switch (param_ty.*) {
        .type_var => |tv| {
            for (cf.type_params, 0..) |tp, ti| {
                if (ti < targs.len and std.mem.eql(u8, tp, tv)) {
                    return targs[ti];
                }
            }
            return param_ty;
        },
        .tuple => |elems| {
            const new_elems = self.alloc.alloc(*const sema.Ty, elems.len) catch return param_ty;
            for (elems, 0..) |e, i| new_elems[i] = self.substCallParamTy(cf, targs_opt, e);
            const nt = self.alloc.create(sema.Ty) catch return param_ty;
            nt.* = .{ .tuple = new_elems };
            return nt;
        },
        .view => |v| {
            const nt = self.alloc.create(sema.Ty) catch return param_ty;
            nt.* = .{ .view = .{
                .mode = v.mode,
                .target = self.substCallParamTy(cf, targs_opt, v.target),
                .target_record = v.target_record,
            } };
            return nt;
        },
        .fn_ty => |ft| {
            const new_ps = self.alloc.alloc(*const sema.Ty, ft.params.len) catch return param_ty;
            for (ft.params, 0..) |p, i| new_ps[i] = self.substCallParamTy(cf, targs_opt, p);
            const nt = self.alloc.create(sema.Ty) catch return param_ty;
            nt.* = .{ .fn_ty = .{
                .params = new_ps,
                .ret = self.substCallParamTy(cf, targs_opt, ft.ret),
                .is_once = ft.is_once,
            } };
            return nt;
        },
        .slice => |sl| {
            const nt = self.alloc.create(sema.Ty) catch return param_ty;
            nt.* = .{ .slice = .{
                .mutable = sl.mutable,
                .elem = self.substCallParamTy(cf, targs_opt, sl.elem),
            } };
            return nt;
        },
        .option => |inner| {
            const nt = self.alloc.create(sema.Ty) catch return param_ty;
            nt.* = .{ .option = self.substCallParamTy(cf, targs_opt, inner) };
            return nt;
        },
        .result => |res| {
            const nt = self.alloc.create(sema.Ty) catch return param_ty;
            nt.* = .{ .result = .{
                .ok = self.substCallParamTy(cf, targs_opt, res.ok),
                .err = self.substCallParamTy(cf, targs_opt, res.err),
            } };
            return nt;
        },
        .applied => |ap| {
            const new_args = self.alloc.alloc(*const sema.Ty, ap.args.len) catch return param_ty;
            for (ap.args, 0..) |a, i| new_args[i] = self.substCallParamTy(cf, targs_opt, a);
            const nt = self.alloc.create(sema.Ty) catch return param_ty;
            nt.* = .{ .applied = .{
                .kind = ap.kind,
                .decl_idx = ap.decl_idx,
                .args = new_args,
            } };
            return nt;
        },
        else => return param_ty,
    }
}


fn isByteFieldSliceArg(self: *const Emitter, arg: *const ast.Expr, param: *const sema.Ty) bool {
    if (arg.* != .field or param.* != .slice) return false;
    const byte = sema.Ty{ .int = .{ .bits = 8, .signed = false } };
    const ty = self.checked.exprType(arg) orelse return false;
    return param.slice.elem.eql(byte) and ty.eql(byte);
}

pub fn emitCallArg(self: *Emitter, val: *const ast.Expr, expected: ?*const sema.Ty) Io.Writer.Error!void {
    if (expected) |ep| {
        if (isPointerType(ep)) {
            const vty = self.checked.exprType(val);
            if (vty == null or !isPointerType(vty.?)) {
                try self.w.writeByte('&');
                try self.emitExpr(val);
                return;
            }
            try self.emitExpr(val);
            return;
        }
        try self.emitCoercedExpr(val, ep);
        return;
    }
    try self.emitExpr(val);
}


pub fn emitBlockExpr(self: *Emitter, blk: *const ast.Block) Io.Writer.Error!void {
    const bsv_mark = self.pushScopeVars();
    defer self.popScopeVars(bsv_mark);
    const use_cons: ?*const ast.Stmt = for (blk.stmts) |*st| {
        if (st.* == .use_stmt) break st;
    } else null;
    const is_void = if (use_cons) |us| self.useResultIsVoid(us) else if (blk.tail) |t| self.isVoidExpr(t) else true;
    if (is_void) {
        try self.w.writeAll("{\n");
        self.indent += 1;
        if ((try self.emitStmtsWithRest(blk.stmts, blk.tail)) == null) {
            if (blk.tail) |t| try self.emitTailStmt(t);
        }
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeByte('}');
        return;
    }
    const lbl = self.nextLabel();
    try self.w.print("blk_{d}: {{\n", .{lbl});
    self.indent += 1;
    const blk_use = try self.emitStmtsWithRest(blk.stmts, blk.tail);
    try self.writeIndent();
    try self.w.print("break :blk_{d} ", .{lbl});
    if (blk_use) |us| try self.emitUseValueExpr(us) else if (blk.tail) |t| try self.emitExpr(t);
    try self.w.writeAll(";\n");
    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeByte('}');
}


pub fn emitIfExpr(self: *Emitter, full_expr: *const ast.Expr, ie: anytype) Io.Writer.Error!void {
    const res_ty = self.checked.exprType(full_expr);
    const res_void = if (res_ty) |rt| isVoidTy(rt) else self.isVoidExpr(full_expr);
    try self.w.writeAll("if (");
    try self.emitExpr(ie.cond);
    try self.w.writeAll(") ");
    if (!res_void and ie.else_branch != null) {
        const lbl = self.nextLabel();
        try self.w.print("blk_{d}: {{\n", .{lbl});
        self.indent += 1;
        {
            const tsv = self.pushScopeVars();
            defer self.popScopeVars(tsv);
            const then_use = try self.emitStmtsWithRest(ie.then_block.stmts, ie.then_block.tail);
            try self.writeIndent();
            try self.w.print("break :blk_{d} ", .{lbl});
            if (then_use) |us| {
                try self.emitUseValueExpr(us);
            } else if (ie.then_block.tail) |t| {
                if (res_ty) |rt| try self.emitCoercedExpr(t, rt) else try self.emitExpr(t);
            } else {
                try self.w.writeAll("{}");
            }
            try self.w.writeAll(";\n");
        }
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("} else ");
        const eb = ie.else_branch.?;
        if (eb.* == .block) {
            const el_lbl = self.nextLabel();
            try self.w.print("blk_{d}: {{\n", .{el_lbl});
            self.indent += 1;
            {
                const esv = self.pushScopeVars();
                defer self.popScopeVars(esv);
                const else_use = try self.emitStmtsWithRest(eb.block.stmts, eb.block.tail);
                try self.writeIndent();
                try self.w.print("break :blk_{d} ", .{el_lbl});
                if (else_use) |us| {
                    try self.emitUseValueExpr(us);
                } else if (eb.block.tail) |t| {
                    if (res_ty) |rt| try self.emitCoercedExpr(t, rt) else try self.emitExpr(t);
                } else {
                    try self.w.writeAll("{}");
                }
                try self.w.writeAll(";\n");
            }
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeByte('}');
        } else {
            if (res_ty) |rt| try self.emitCoercedExpr(eb, rt) else try self.emitExpr(eb);
        }
    } else {
        try self.w.writeAll("{\n");
        self.indent += 1;
        {
            const tsv = self.pushScopeVars();
            defer self.popScopeVars(tsv);
            if ((try self.emitStmtsWithRest(ie.then_block.stmts, ie.then_block.tail)) == null) {
                if (ie.then_block.tail) |t| try self.emitTailStmt(t);
            }
        }
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeByte('}');
        if (ie.else_branch) |eb| {
            try self.w.writeAll(" else ");
            if (eb.* == .if_expr) {
                try self.emitExpr(eb);
            } else if (eb.* == .block) {
                try self.w.writeAll("{\n");
                self.indent += 1;
                if ((try self.emitStmtsWithRest(eb.block.stmts, eb.block.tail)) == null) {
                    if (eb.block.tail) |t| try self.emitTailStmt(t);
                }
                self.indent -= 1;
                try self.writeIndent();
                try self.w.writeByte('}');
            } else {
                try self.w.writeAll("{\n");
                self.indent += 1;
                try self.emitTailStmt(eb);
                self.indent -= 1;
                try self.writeIndent();
                try self.w.writeByte('}');
            }
        }
    }
}


pub fn isSimpleSwitchPat(self: *const Emitter, pat: *const ast.Pattern) bool {
    return switch (pat.*) {
        .wildcard, .ident => true,
        .literal => |lit| lit.tok.tag == .int_literal or lit.tok.tag == .kw_true or lit.tok.tag == .kw_false,
        .range => |rg| self.isSimpleSwitchPat(rg.lo) and self.isSimpleSwitchPat(rg.hi) and rg.inclusive,
        .constructor => |c| blk: {
            for (c.args) |a| {
                if (a.pattern.* != .ident and a.pattern.* != .wildcard) break :blk false;
            }
            break :blk true;
        },
        .or_pat => |op| blk: {
            for (op.alternatives) |a| {
                if (!self.isSimpleSwitchPat(a)) break :blk false;
            }
            break :blk true;
        },
        else => false,
    };
}


pub fn canUseZigSwitch(self: *const Emitter, ce: anytype) bool {
    if (ce.subjects.len != 1) return false;
    const sub_ty = self.checked.exprType(ce.subjects[0]);
    if (sub_ty != null and (sub_ty.?.* == .string or sub_ty.?.* == .option)) return false;
    for (ce.arms) |arm| {
        if (arm.guard != null) return false;
        if (arm.alternatives.len == 0) return false;
        for (arm.alternatives) |row| {
            if (row.len != 1) return false;
            const p = row[0];
            if (!self.isSimpleSwitchPat(p)) return false;
            if (p.* == .wildcard or p.* == .ident) {
                if (arm.alternatives.len > 1) return false;
            }
            if (p.* == .constructor and p.constructor.args.len > 0 and arm.alternatives.len > 1) {
                return false;
            }
        }
    }
    return true;
}


pub fn canUseOptionIf(self: *const Emitter, ce: anytype) bool {
    if (ce.subjects.len != 1) return false;
    for (ce.arms) |arm| {
        if (arm.guard != null) return false;
        if (arm.alternatives.len == 0) return false;
        for (arm.alternatives) |row| {
            if (row.len != 1) return false;
            if (!self.isSimpleSwitchPat(row[0])) return false;
        }
    }
    return true;
}


pub fn evalSwitchInt(self: *const Emitter, pat: *const ast.Pattern) ?i128 {
    if (pat.* != .literal) return null;
    const lit = pat.literal;
    if (lit.tok.tag != .int_literal) return null;
    const parsed = int_range.parseIntLiteral(self.sourceOf(ast.Span.fromLoc(lit.tok.loc))) orelse return null;
    if (!lit.negative) {
        if (parsed.value > @as(u128, @intCast(std.math.maxInt(i128)))) return null;
        return @intCast(parsed.value);
    }
    if (parsed.value == @as(u128, 1) << 127) return std.math.minInt(i128);
    if (parsed.value > @as(u128, @intCast(std.math.maxInt(i128)))) return null;
    return -@as(i128, @intCast(parsed.value));
}


pub fn collectSwitchIntervals(self: *const Emitter, pat: *const ast.Pattern, list: *std.ArrayList(SwitchIntInterval)) void {
    switch (pat.*) {
        .literal => {
            if (self.evalSwitchInt(pat)) |v| {
                list.append(self.alloc, .{ .lo = v, .hi = v }) catch {};
            }
        },
        .range => |rg| {
            const lo_v = self.evalSwitchInt(rg.lo) orelse return;
            const hi_v = self.evalSwitchInt(rg.hi) orelse return;
            if (lo_v <= hi_v) {
                list.append(self.alloc, .{ .lo = lo_v, .hi = hi_v }) catch {};
            }
        },
        .or_pat => |op| {
            for (op.alternatives) |alt| self.collectSwitchIntervals(alt, list);
        },
        else => {},
    }
}


pub fn zigIntSwitchComplete(self: *const Emitter, sub_ty: *const sema.Ty, arms: anytype) bool {
    const full_dom: int_range.IntRange = switch (sub_ty.*) {
        .int => |it| int_range.IntRange.ofType(it),
        .int_range => |ir| int_range.IntRange.ofType(ir.synthesized),
        else => return false,
    };
    if (full_dom != .bounded) return false;
    const dom = full_dom.bounded;
    var intervals: std.ArrayList(SwitchIntInterval) = .empty;
    for (arms) |arm| {
        for (arm.alternatives) |row| {
            if (row.len == 1) {
                self.collectSwitchIntervals(row[0], &intervals);
            }
        }
    }
    std.mem.sort(SwitchIntInterval, intervals.items, {}, struct {
        fn lessThan(_: void, a: SwitchIntInterval, b: SwitchIntInterval) bool {
            if (a.lo != b.lo) return a.lo < b.lo;
            return a.hi < b.hi;
        }
    }.lessThan);
    var cur: i128 = dom.lo;
    for (intervals.items) |iv| {
        if (iv.hi < cur) continue;
        if (iv.lo > cur) return false;
        if (iv.hi >= dom.hi) return true;
        cur = iv.hi + 1;
    }
    return false;
}


pub fn emitOptionCaseExpr(
    self: *Emitter,
    full_expr: *const ast.Expr,
    ce: anytype,
    inner_ty: *const sema.Ty,
    sub_ty: *const sema.Ty,
) Io.Writer.Error!void {
    const res_ty = self.checked.exprType(full_expr);
    const res_void = if (res_ty) |rt| isVoidTy(rt) else true;

    var some_body: ?*const ast.Expr = null;
    var some_bind: ?[]const u8 = null;
    var some_whole_bind: ?[]const u8 = null;
    var none_body: ?*const ast.Expr = null;
    var none_whole_bind: ?[]const u8 = null;

    for (ce.arms) |arm| {
        for (arm.alternatives) |row| {
            if (row.len != 1) continue;
            var stack_buf: [16]*const ast.Pattern = undefined;
            var stack_len: usize = 0;
            if (row[0].* == .or_pat) {
                for (row[0].or_pat.alternatives) |alt| {
                    if (stack_len < stack_buf.len) {
                        stack_buf[stack_len] = alt;
                        stack_len += 1;
                    }
                }
            } else {
                stack_buf[0] = row[0];
                stack_len = 1;
            }
            for (stack_buf[0..stack_len]) |p| {
                switch (p.*) {
                    .wildcard => {
                        if (some_body == null) some_body = arm.body;
                        if (none_body == null) none_body = arm.body;
                    },
                    .ident => |id| {
                        const vn = self.sourceOf(id.name);
                        if (some_body == null) {
                            some_body = arm.body;
                            some_whole_bind = vn;
                        }
                        if (none_body == null) {
                            none_body = arm.body;
                            none_whole_bind = vn;
                        }
                    },
                    .constructor => |c| {
                        const vn = if (c.path.len > 0) self.sourceOf(c.path[c.path.len - 1]) else "";
                        if (std.mem.eql(u8, vn, "Some")) {
                            if (some_body == null) {
                                some_body = arm.body;
                                if (c.args.len > 0 and c.args[0].pattern.* == .ident) {
                                    some_bind = self.sourceOf(c.args[0].pattern.ident.name);
                                }
                            }
                        } else if (std.mem.eql(u8, vn, "None")) {
                            if (none_body == null) none_body = arm.body;
                        }
                    },
                    else => {},
                }
            }
        }
    }

    const opt_lbl = self.nextLabel();
    const use_capture = some_bind != null and some_body != null and self.exprMentionsIdent(some_body.?, some_bind.?);
    const store_subject = some_whole_bind != null or none_whole_bind != null;
    if (res_void) {
        try self.w.writeAll("{\n");
    } else {
        try self.w.print("blk_{d}: {{\n", .{opt_lbl});
    }
    self.indent += 1;
    if (store_subject) {
        try self.writeIndent();
        try self.w.print("const __opt_{d} = ", .{opt_lbl});
        try self.emitExpr(ce.subjects[0]);
        try self.w.writeAll(";\n");
    }

    try self.writeIndent();
    try self.w.writeAll("if (");
    if (store_subject) {
        try self.w.print("__opt_{d}", .{opt_lbl});
        if (isOptionalIdentity(sub_ty)) try self.w.writeAll(".get()");
    } else {
        try emitOptionValue(self, ce.subjects[0]);
    }
    if (use_capture) {
        try self.w.writeAll(") |");
        try self.emitIdent(some_bind.?);
        try self.w.writeAll("| {\n");
    } else {
        try self.w.writeAll(" != null) {\n");
    }
    self.indent += 1;
    {
        const sv = self.pushScopeVars();
        defer self.popScopeVars(sv);
        if (use_capture) {
            self.bindScopeVar(some_bind.?, inner_ty, false);
        }
        if (some_whole_bind) |wb| {
            try self.writeIndent();
            try self.w.writeAll("const ");
            try self.emitIdent(wb);
            try self.w.print(" = __opt_{d};\n", .{opt_lbl});
            self.bindScopeVar(wb, sub_ty, false);
            if (some_body == null or !self.exprMentionsIdent(some_body.?, wb)) {
                try self.writeIndent();
                try self.w.writeAll("_ = ");
                try self.emitIdent(wb);
                try self.w.writeAll(";\n");
            }
        }
        try self.writeIndent();
        if (some_body) |sb| {
            if (res_void) {
                if (self.isVoidExpr(sb)) {
                    try self.emitExpr(sb);
                    if (!self.isBlockLikeVoidExpr(sb)) try self.w.writeByte(';');
                    try self.w.writeByte('\n');
                } else {
                    try self.w.writeAll("_ = ");
                    try self.emitExpr(sb);
                    try self.w.writeAll(";\n");
                }
            } else {
                try self.w.print("break :blk_{d} ", .{opt_lbl});
                if (res_ty) |rt| try emitCaseArmValue(self, sb, rt) else try self.emitExpr(sb);
                try self.w.writeAll(";\n");
            }
        } else {
            try self.w.writeAll("unreachable;\n");
        }
    }
    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeAll("} else {\n");
    self.indent += 1;
    {
        const nsv = self.pushScopeVars();
        defer self.popScopeVars(nsv);
        if (none_whole_bind) |wb| {
            try self.writeIndent();
            try self.w.writeAll("const ");
            try self.emitIdent(wb);
            try self.w.print(" = __opt_{d};\n", .{opt_lbl});
            self.bindScopeVar(wb, sub_ty, false);
            if (none_body == null or !self.exprMentionsIdent(none_body.?, wb)) {
                try self.writeIndent();
                try self.w.writeAll("_ = ");
                try self.emitIdent(wb);
                try self.w.writeAll(";\n");
            }
        }
        try self.writeIndent();
        if (none_body) |nb| {
            if (res_void) {
                if (self.isVoidExpr(nb)) {
                    try self.emitExpr(nb);
                    if (!self.isBlockLikeVoidExpr(nb)) try self.w.writeByte(';');
                    try self.w.writeByte('\n');
                } else {
                    try self.w.writeAll("_ = ");
                    try self.emitExpr(nb);
                    try self.w.writeAll(";\n");
                }
            } else {
                try self.w.print("break :blk_{d} ", .{opt_lbl});
                if (res_ty) |rt| try emitCaseArmValue(self, nb, rt) else try self.emitExpr(nb);
                try self.w.writeAll(";\n");
            }
        } else {
            try self.w.writeAll("unreachable;\n");
        }
    }
    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeAll("}\n");
    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeByte('}');
}


pub fn caseSubjectType(self: *const Emitter, ce: anytype, index: usize) ?*const sema.Ty {
    const ty = self.checked.exprType(ce.subjects[index]) orelse return null;
    if (ty.* == .view and ty.view.target.isInteger() != null and sema.hasIntegerPattern(ce.arms, index)) {
        return ty.view.target;
    }
    return ty;
}


pub fn emitCaseSubject(self: *Emitter, ce: anytype, index: usize) Io.Writer.Error!void {
    const subject = ce.subjects[index];
    if (self.checked.exprType(subject) != self.caseSubjectType(ce, index)) {
        try self.emitIntegerOperand(subject, null);
    } else {
        try self.emitExpr(subject);
    }
}


pub fn emitCaseExpr(self: *Emitter, full_expr: *const ast.Expr, ce: anytype) Io.Writer.Error!void {
    const res_ty = self.checked.exprType(full_expr);
    const res_void = if (res_ty) |rt| isVoidTy(rt) else true;

    if (ce.subjects.len == 1) {
        const sub_ty = self.checked.exprType(ce.subjects[0]);
        if (sub_ty != null and sub_ty.?.* == .option and self.canUseOptionIf(ce)) {
            try self.emitOptionCaseExpr(full_expr, ce, sub_ty.?.option, sub_ty.?);
            return;
        }
    }

    if (self.canUseZigSwitch(ce)) {
        const sub_ty = self.caseSubjectType(ce, 0);
        const compact_adt: ?*const sema.CheckedADT = if (sub_ty != null and sub_ty.?.* == .adt and
            isCompactPackedADT(&self.checked.adts[sub_ty.?.adt]))
            &self.checked.adts[sub_ty.?.adt]
        else
            null;
        const is_result_union = sub_ty != null and sub_ty.?.* == .result;
        const is_adt_union = is_result_union or (if (compact_adt == null and sub_ty != null and sub_ty.?.* == .adt)
            !isPureEnumADT(&self.checked.adts[sub_ty.?.adt])
        else
            false);

        var compact_lbl: usize = 0;
        if (compact_adt != null) {
            compact_lbl = self.nextLabel();
            if (res_void) {
                try self.w.writeAll("{\n");
            } else {
                try self.w.print("blk_{d}: {{\n", .{compact_lbl});
            }
            self.indent += 1;
            try self.writeIndent();
            try self.w.print("const __adt_{d} = ", .{compact_lbl});
            try self.emitExpr(ce.subjects[0]);
            try self.w.writeAll(";\n");
            try self.writeIndent();
            if (!res_void) {
                try self.w.print("break :blk_{d} switch (__adt_{d}.tag) {{\n", .{ compact_lbl, compact_lbl });
            } else {
                try self.w.print("switch (__adt_{d}.tag) {{\n", .{compact_lbl});
            }
        } else {
            try self.w.writeAll("switch (");
            try self.emitCaseSubject(ce, 0);
            try self.w.writeAll(") {\n");
        }
        self.indent += 1;
        var emitted_else = false;
        for (ce.arms) |arm| {
            try self.writeIndent();
            const pat0 = arm.alternatives[0][0];
            var bind_ident: ?[]const u8 = null;
            var bind_zname: ?[]const u8 = null;
            var compact_var_ft: ?*const sema.Ty = null;
            var multi_bindings: []const ast.PatternArg = &.{};

            if (arm.alternatives.len == 1 and (pat0.* == .wildcard or pat0.* == .ident)) {
                emitted_else = true;
                try self.w.writeAll("else => ");
                if (pat0.* == .ident) {
                    bind_ident = self.sourceOf(pat0.ident.name);
                    compact_var_ft = sub_ty;
                }
            } else {
                for (arm.alternatives, 0..) |row, ri| {
                    if (ri > 0) try self.w.writeAll(", ");
                    try self.emitSwitchPattern(row[0], is_adt_union);
                }
                try self.w.writeAll(" => ");
                if (pat0.* == .constructor and pat0.constructor.args.len > 0) {
                    if (compact_adt) |cadt| {
                        if (pat0.constructor.args.len == 1 and pat0.constructor.args[0].pattern.* == .ident) {
                            const bn = self.sourceOf(pat0.constructor.args[0].pattern.ident.name);
                            const vname = if (pat0.constructor.path.len > 0)
                                self.sourceOf(pat0.constructor.path[pat0.constructor.path.len - 1])
                            else
                                "";
                            for (cadt.variants) |v| {
                                if (std.mem.eql(u8, v.name, vname) and v.field_types.len == 1) {
                                    compact_var_ft = v.field_types[0];
                                    break;
                                }
                            }
                            bind_ident = bn;
                        }
                    } else if (is_adt_union) {
                        if (pat0.constructor.args.len == 1) {
                            const arg_p = pat0.constructor.args[0].pattern;
                            if (arg_p.* == .ident) {
                                const bn = self.sourceOf(arg_p.ident.name);
                                const zn: ?[]const u8 = if (self.lookupScopeVar(bn) != null)
                                    std.fmt.allocPrint(self.alloc, "{s}__sh_{d}", .{ bn, self.nextLabel() }) catch null
                                else
                                    null;
                                try self.w.writeByte('|');
                                try self.emitIdent(zn orelse bn);
                                try self.w.writeAll("| ");
                                bind_ident = bn;
                                bind_zname = zn;
                            }
                        } else {
                            var any_bound = false;
                            for (pat0.constructor.args) |pa| {
                                if (pa.pattern.* == .ident) any_bound = true;
                            }
                            if (any_bound) {
                                try self.w.writeAll("|__tup_cap| ");
                                multi_bindings = pat0.constructor.args;
                            }
                        }
                    }
                }
            }

            if (bind_ident != null or multi_bindings.len > 0) {
                const need_cap_block = (compact_adt != null and bind_ident != null) or
                    (bind_ident != null and !self.exprMentionsIdent(arm.body, bind_ident.?)) or
                    multi_bindings.len > 0;
                if (!need_cap_block and bind_ident != null) {
                    const arm_sv = self.pushScopeVars();
                    defer self.popScopeVars(arm_sv);
                    if (is_result_union and pat0.* == .constructor) {
                        const vn = if (pat0.constructor.path.len > 0)
                            self.sourceOf(pat0.constructor.path[pat0.constructor.path.len - 1])
                        else
                            "";
                        const payload_ty: ?*const sema.Ty = if (std.mem.eql(u8, vn, "Ok"))
                            sub_ty.?.result.ok
                        else if (std.mem.eql(u8, vn, "Err"))
                            sub_ty.?.result.err
                        else
                            null;
                        self.scope_vars.append(self.alloc, .{
                            .name = bind_ident.?,
                            .zig_name = bind_zname,
                            .ty = payload_ty,
                            .is_mut = false,
                            .is_owned_dyn = false,
                            .has_moved_flag = false,
                        }) catch {};
                    } else if (is_adt_union and pat0.* == .constructor) {
                        // Capture binding already bound in Zig arm.
                        self.scope_vars.append(self.alloc, .{
                            .name = bind_ident.?,
                            .zig_name = bind_zname,
                            .ty = null,
                            .is_mut = false,
                            .is_owned_dyn = false,
                            .has_moved_flag = false,
                        }) catch {};
                    } else if (sub_ty) |st| {
                        self.bindScopeVar(bind_ident.?, st, false);
                    }
                    if (res_void) {
                        if (self.isVoidExpr(arm.body)) {
                            try self.emitExpr(arm.body);
                        } else {
                            try self.w.writeAll("{ _ = ");
                            try self.emitExpr(arm.body);
                            try self.w.writeAll("; }");
                        }
                    } else if (res_ty) |rt| {
                        try emitCaseArmValue(self, arm.body, rt);
                    } else {
                        try self.emitExpr(arm.body);
                    }
                    try self.w.writeAll(",\n");
                    continue;
                }
                const lbl = self.nextLabel();
                const arm_sv = self.pushScopeVars();
                defer self.popScopeVars(arm_sv);
                if (res_void) {
                    try self.w.writeAll("{\n");
                } else {
                    try self.w.print("blk_{d}: {{\n", .{lbl});
                }
                self.indent += 1;
                if (compact_adt) |cadt| {
                    if (bind_ident) |bn| {
                        try self.writeIndent();
                        try self.w.writeAll("const ");
                        try self.emitIdent(bn);
                        if (pat0.* == .ident) {
                            try self.w.print(" = __adt_{d};\n", .{compact_lbl});
                            self.bindScopeVar(bn, compact_var_ft, false);
                        } else if (compact_var_ft) |vft| {
                            try self.w.writeAll(": ");
                            try self.emitTy(vft);
                            try self.w.writeAll(" = ");
                            try self.emitUnpackCompactPayload(compact_lbl, vft, cadt.adt_layout.max_payload_bits);
                            try self.w.writeAll(";\n");
                            self.bindScopeVar(bn, vft, false);
                        } else {
                            try self.w.print(" = __adt_{d}.payload;\n", .{compact_lbl});
                        }
                        if (!self.exprMentionsIdent(arm.body, bn)) {
                            try self.writeIndent();
                            try self.w.writeAll("_ = ");
                            try self.emitIdent(bn);
                            try self.w.writeAll(";\n");
                        }
                    }
                } else if (bind_ident) |bn| {
                    self.bindScopeVar(bn, null, false);
                    if (!self.exprMentionsIdent(arm.body, bn)) {
                        try self.writeIndent();
                        try self.w.writeAll("_ = ");
                        try self.emitIdent(bn);
                        try self.w.writeAll(";\n");
                    }
                }
                for (multi_bindings, 0..) |pa, pi| {
                    if (pa.pattern.* == .ident) {
                        const vn = self.sourceOf(pa.pattern.ident.name);
                        try self.writeIndent();
                        try self.w.writeAll("const ");
                        try self.emitIdent(vn);
                        try self.w.print(" = __tup_cap[{d}];\n", .{pi});
                        self.bindScopeVar(vn, null, false);
                        if (!self.exprMentionsIdent(arm.body, vn)) {
                            try self.writeIndent();
                            try self.w.writeAll("_ = ");
                            try self.emitIdent(vn);
                            try self.w.writeAll(";\n");
                        }
                    }
                }
                try self.writeIndent();
                if (res_void) {
                    if (self.isVoidExpr(arm.body)) {
                        try self.emitExpr(arm.body);
                        try self.w.writeAll(";\n");
                    } else {
                        try self.w.writeAll("_ = ");
                        try self.emitExpr(arm.body);
                        try self.w.writeAll(";\n");
                    }
                } else {
                    try self.w.print("break :blk_{d} ", .{lbl});
                    if (res_ty) |rt| try emitCaseArmValue(self, arm.body, rt) else try self.emitExpr(arm.body);
                    try self.w.writeAll(";\n");
                }
                self.indent -= 1;
                try self.writeIndent();
                try self.w.writeAll("},\n");
            } else {
                if (res_void) {
                    if (self.isVoidExpr(arm.body)) {
                        try self.emitExpr(arm.body);
                    } else {
                        try self.w.writeAll("{ _ = ");
                        try self.emitExpr(arm.body);
                        try self.w.writeAll("; }");
                    }
                } else if (res_ty) |rt| {
                    try emitCaseArmValue(self, arm.body, rt);
                } else {
                    try self.emitExpr(arm.body);
                }
                try self.w.writeAll(",\n");
            }
        }
        if (!emitted_else and (sub_ty == null or
            (sub_ty.?.* != .adt and sub_ty.?.* != .bool and sub_ty.?.* != .result and !self.zigIntSwitchComplete(sub_ty.?, ce.arms))))
        {
            try self.writeIndent();
            try self.w.writeAll("else => unreachable,\n");
        }
        self.indent -= 1;
        try self.writeIndent();
        if (compact_adt != null) {
            if (!res_void) {
                try self.w.writeAll("};\n");
            } else {
                try self.w.writeAll("}\n");
            }
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeByte('}');
        } else {
            try self.w.writeByte('}');
        }
        return;
    }

    // General multi-subject / guarded `case` lowered to labeled `if / else if / else`.
    const lbl = self.nextLabel();
    try self.w.print("blk_{d}: {{\n", .{lbl});
    self.indent += 1;
    for (ce.subjects, 0..) |_, si| {
        try self.writeIndent();
        try self.w.print("const __subj_{d} = ", .{si});
        try self.emitCaseSubject(ce, si);
        try self.w.writeAll(";\n");
        try self.writeIndent();
        try self.w.print("_ = __subj_{d};\n", .{si});
    }
    for (ce.arms, 0..) |arm, ai| {
        const row0: []const *const ast.Pattern = if (arm.alternatives.len > 0) arm.alternatives[0] else &.{};
        try self.writeIndent();
        if (ai == 0) {
            try self.w.writeAll("if (");
        } else {
            try self.w.writeAll("else if (");
        }
        var wrote_cond = false;
        if (arm.alternatives.len > 0) {
            try self.w.writeByte('(');
            for (arm.alternatives, 0..) |row, ri| {
                if (ri > 0) try self.w.writeAll(" or ");
                try self.w.writeByte('(');
                var any_in_row = false;
                for (row, 0..) |pat, pi| {
                    if (pi > 0) try self.w.writeAll(" and ");
                    try emitFallbackPatCond(self, pi, pat, isOptionalIdentity(self.caseSubjectType(ce, pi)));
                    any_in_row = true;
                }
                if (!any_in_row) try self.w.writeAll("true");
                try self.w.writeByte(')');
            }
            try self.w.writeByte(')');
            wrote_cond = true;
        }
        if (!wrote_cond) try self.w.writeAll("true");
        try self.w.writeAll(") {\n");
        self.indent += 1;
        for (row0, 0..) |pat, pi| {
            if (pat.* == .ident) {
                const bn = self.sourceOf(pat.ident.name);
                try self.writeIndent();
                try self.w.writeAll("const ");
                try self.emitIdent(bn);
                try self.w.print(" = __subj_{d};\n", .{pi});
                if (!self.exprMentionsIdent(arm.body, bn) and !(arm.guard != null and self.exprMentionsIdent(arm.guard.?, bn))) {
                    try self.writeIndent();
                    try self.w.writeAll("_ = ");
                    try self.emitIdent(bn);
                    try self.w.writeAll(";\n");
                }
            }
        }
        if (arm.guard) |g| {
            try self.writeIndent();
            try self.w.writeAll("if (");
            try self.emitExpr(g);
            try self.w.writeAll(") {\n");
            self.indent += 1;
        }
        try self.writeIndent();
        if (res_void) {
            if (self.isVoidExpr(arm.body)) {
                try self.emitExpr(arm.body);
                try self.w.writeAll(";\n");
            } else {
                try self.w.writeAll("_ = ");
                try self.emitExpr(arm.body);
                try self.w.writeAll(";\n");
            }
            try self.writeIndent();
            try self.w.print("break :blk_{d};\n", .{lbl});
        } else {
            try self.w.print("break :blk_{d} ", .{lbl});
            if (res_ty) |rt| try emitCaseArmValue(self, arm.body, rt) else try self.emitExpr(arm.body);
            try self.w.writeAll(";\n");
        }
        if (arm.guard != null) {
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");
        }
        self.indent -= 1;
        try self.writeIndent();
        try self.w.writeAll("}\n");
    }
    try self.writeIndent();
    if (res_void) {
        try self.w.print("break :blk_{d};\n", .{lbl});
    } else {
        try self.w.writeAll("unreachable;\n");
    }
    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeByte('}');
}


pub fn emitFallbackPatCond(self: *Emitter, subj_idx: usize, pat: *const ast.Pattern, packed_id: bool) Io.Writer.Error!void {
    switch (pat.*) {
        .wildcard, .ident => try self.w.writeAll("true"),
        .literal => |lit| {
            if (lit.tok.tag == .string_literal) {
                try self.w.print("std.mem.eql(u8, __subj_{d}, ", .{subj_idx});
                try self.emitStringLit(ast.Span.fromLoc(lit.tok.loc));
                try self.w.writeByte(')');
            } else {
                try self.w.print("(__subj_{d} == ", .{subj_idx});
                try self.emitSwitchPattern(pat, false);
                try self.w.writeByte(')');
            }
        },
        .range => |rg| {
            try self.w.print("(__subj_{d} >= ", .{subj_idx});
            try self.emitSwitchPattern(rg.lo, false);
            try self.w.print(" and __subj_{d} {s} ", .{ subj_idx, if (rg.inclusive) "<=" else "<" });
            try self.emitSwitchPattern(rg.hi, false);
            try self.w.writeByte(')');
        },
        .constructor => |c| {
            const vname = if (c.path.len > 0) self.sourceOf(c.path[c.path.len - 1]) else "";
            if (std.mem.eql(u8, vname, "None")) {
                try self.w.print("(__subj_{d}{s} == null)", .{ subj_idx, if (packed_id) ".get()" else "" });
            } else if (std.mem.eql(u8, vname, "Some")) {
                try self.w.print("(__subj_{d}{s} != null)", .{ subj_idx, if (packed_id) ".get()" else "" });
            } else {
                try self.w.print("(__subj_{d} == .{s})", .{ subj_idx, vname });
            }
        },
        .or_pat => |op| {
            try self.w.writeByte('(');
            for (op.alternatives, 0..) |alt, ai| {
                if (ai > 0) try self.w.writeAll(" or ");
                try emitFallbackPatCond(self, subj_idx, alt, packed_id);
            }
            try self.w.writeByte(')');
        },
        else => try self.w.writeAll("true"),
    }
}


pub fn emitSwitchPattern(self: *Emitter, pat: *const ast.Pattern, is_adt_union: bool) Io.Writer.Error!void {
    _ = is_adt_union;
    switch (pat.*) {
        .literal => |lit| {
            if (lit.negative) try self.w.writeByte('-');
            const s = self.sourceOf(ast.Span.fromLoc(lit.tok.loc));
            if (lit.tok.tag == .int_literal) {
                const p = int_range.parseIntLiteral(s) orelse {
                    try self.w.writeAll(s);
                    return;
                };
                try self.w.print("{d}", .{p.value});
            } else {
                try self.w.writeAll(s);
            }
        },
        .range => |rg| {
            try self.emitSwitchPattern(rg.lo, false);
            try self.w.writeAll("...");
            try self.emitSwitchPattern(rg.hi, false);
        },
        .constructor => |c| {
            const vname = if (c.path.len > 0) self.sourceOf(c.path[c.path.len - 1]) else "_";
            try self.w.writeByte('.');
            try self.emitIdent(vname);
        },
        .or_pat => |op| {
            for (op.alternatives, 0..) |alt, i| {
                if (i > 0) try self.w.writeAll(", ");
                try self.emitSwitchPattern(alt, false);
            }
        },
        .wildcard, .ident => try self.w.writeAll("else"),
        else => try self.w.writeAll("else"),
    }
}


pub fn rootIdentOf(self: *const Emitter, expr: *const ast.Expr) ?[]const u8 {
    var cur = expr;
    while (true) {
        switch (cur.*) {
            .ident => |sp| return self.sourceOf(sp),
            .field => |f| cur = f.target,
            .index => |ix| cur = ix.target,
            else => return null,
        }
    }
}


pub fn blockMentionsIdent(self: *const Emitter, blk: *const ast.Block, name: []const u8) bool {
    return self.stmtsMentionIdent(blk.stmts, blk.tail, name);
}


pub fn stmtsMentionIdent(self: *const Emitter, stmts: []const ast.Stmt, tail: ?*const ast.Expr, name: []const u8) bool {
    for (stmts) |*st| {
        if (self.stmtMentionsIdent(st, name)) return true;
    }
    if (tail) |t| {
        if (self.exprMentionsIdent(t, name)) return true;
    }
    return false;
}


pub fn stmtMentionsIdent(self: *const Emitter, stmt: *const ast.Stmt, name: []const u8) bool {
    return switch (stmt.*) {
        .proof_stmt => false,
        .let_stmt => |ls| self.exprMentionsIdent(ls.value, name),
        .use_stmt => |us| self.exprMentionsIdent(us.expr, name),
        .assign_stmt => |asg| self.exprMentionsIdent(asg.target, name) or self.exprMentionsIdent(asg.value, name),
        .return_stmt => |rs| if (rs.value) |v| self.exprMentionsIdent(v, name) else false,
        .while_stmt => |ws| self.exprMentionsIdent(ws.cond, name) or self.blockMentionsIdent(&ws.body, name),
        .for_stmt => |fs| self.exprMentionsIdent(fs.iter, name) or self.blockMentionsIdent(&fs.body, name),
        .expr_stmt => |es| self.exprMentionsIdent(es.expr, name),
    };
}


pub fn exprMentionsIdent(self: *const Emitter, expr: *const ast.Expr, name: []const u8) bool {
    return switch (expr.*) {
        .ident => |sp| std.mem.eql(u8, self.sourceOf(sp), name),
        .unary => |u| self.exprMentionsIdent(u.operand, name),
        .binary => |b| self.exprMentionsIdent(b.left, name) or self.exprMentionsIdent(b.right, name),
        .cast => |c| self.exprMentionsIdent(c.expr, name),
        .call => |c| blk: {
            if (self.exprMentionsIdent(c.callee, name)) break :blk true;
            for (c.args) |a| {
                if (self.exprMentionsIdent(a.value, name)) break :blk true;
            }
            break :blk false;
        },
        .field => |fld| self.exprMentionsIdent(fld.target, name),
        .index => |ix| self.exprMentionsIdent(ix.target, name) or self.exprMentionsIdent(ix.idx, name),
        .try_op => |t| self.exprMentionsIdent(t.operand, name),
        .record_lit => |rl| blk: {
            for (rl.fields) |rf| {
                if (rf.value) |v| {
                    if (self.exprMentionsIdent(v, name)) break :blk true;
                } else if (std.mem.eql(u8, self.sourceOf(rf.name), name)) {
                    break :blk true;
                }
            }
            break :blk false;
        },
        .tuple => |tp| blk: {
            for (tp.elems) |el| if (self.exprMentionsIdent(el, name)) break :blk true;
            break :blk false;
        },
        .list => |ls| blk: {
            for (ls.elems) |el| if (self.exprMentionsIdent(el, name)) break :blk true;
            break :blk false;
        },
        .block => |*blk| self.blockMentionsIdent(blk, name),
        .if_expr => |ie| self.exprMentionsIdent(ie.cond, name) or
            self.blockMentionsIdent(&ie.then_block, name) or
            (if (ie.else_branch) |eb| self.exprMentionsIdent(eb, name) else false),
        .case_expr => |ce| blk: {
            for (ce.subjects) |s| if (self.exprMentionsIdent(s, name)) break :blk true;
            for (ce.arms) |arm| {
                if (arm.guard) |g| if (self.exprMentionsIdent(g, name)) break :blk true;
                if (self.exprMentionsIdent(arm.body, name)) break :blk true;
            }
            break :blk false;
        },
        .lambda => |lam| self.blockMentionsIdent(&lam.body, name),
        .view_expr => |vw| self.exprMentionsIdent(vw.target, name) or self.blockMentionsIdent(&vw.body, name),
        .fork_expr => |fk| blk: {
            for (fk.branches) |*br| if (self.blockMentionsIdent(br, name)) break :blk true;
            break :blk false;
        },
        .using_expr => |ue| self.exprMentionsIdent(ue.target, name),
        .todo_expr => |td| if (td.message) |m| self.exprMentionsIdent(m, name) else false,
        .panic_expr => |pn| if (pn.message) |m| self.exprMentionsIdent(m, name) else false,
        else => false,
    };
}


pub fn blockMutatesOrBorrowsIdent(self: *const Emitter, blk: *const ast.Block, name: []const u8) bool {
    return self.stmtsMutateOrBorrowIdent(blk.stmts, blk.tail, name);
}


pub fn stmtsMutateOrBorrowIdent(self: *const Emitter, stmts: []const ast.Stmt, tail: ?*const ast.Expr, name: []const u8) bool {
    for (stmts) |*st| {
        if (self.stmtMutatesOrBorrowsIdent(st, name)) return true;
    }
    if (tail) |t| {
        if (self.exprMutatesOrBorrowsIdent(t, name)) return true;
    }
    return false;
}


pub fn stmtMutatesOrBorrowsIdent(self: *const Emitter, stmt: *const ast.Stmt, name: []const u8) bool {
    return switch (stmt.*) {
        .proof_stmt => false,
        .let_stmt => |ls| self.exprMutatesOrBorrowsIdent(ls.value, name),
        .use_stmt => |us| self.exprMutatesOrBorrowsIdent(us.expr, name),
        .assign_stmt => |asg| blk: {
            if (self.rootIdentOf(asg.target)) |rn| {
                if (std.mem.eql(u8, rn, name)) break :blk true;
            }
            break :blk self.exprMutatesOrBorrowsIdent(asg.value, name);
        },
        .return_stmt => |rs| if (rs.value) |v| self.exprMutatesOrBorrowsIdent(v, name) else false,
        .while_stmt => |ws| self.exprMutatesOrBorrowsIdent(ws.cond, name) or self.blockMutatesOrBorrowsIdent(&ws.body, name),
        .for_stmt => |fs| self.exprMutatesOrBorrowsIdent(fs.iter, name) or self.blockMutatesOrBorrowsIdent(&fs.body, name),
        .expr_stmt => |es| self.exprMutatesOrBorrowsIdent(es.expr, name),
    };
}


pub fn isMutatingStdIntrinsic(kind: sema.StdIntrinsicKind) bool {
    return switch (kind) {
        .vec_push,
        .vec_pop,
        .vec_set,
        .vec_swap_remove,
        .vec_reserve,
        .vec_clear,
        .map_insert,
        .map_put,
        .map_remove,
        .map_clear,
        .set_insert,
        .set_remove,
        .set_clear,
        .deque_push_back,
        .deque_push_front,
        .deque_pop_front,
        .deque_pop_back,
        .deque_clear,
        => true,
        else => false,
    };
}


pub fn stmtsMayMoveIdent(self: *const Emitter, stmts: []const ast.Stmt, tail: ?*const ast.Expr, name: []const u8) bool {
    for (stmts) |*st| {
        if (self.stmtMayMoveIdent(st, name)) return true;
    }
    if (tail) |t| {
        if (self.exprIsDirectMoveOf(t, name) or self.exprMayMoveIdent(t, name)) return true;
    }
    return false;
}


pub fn blockMayMoveIdent(self: *const Emitter, blk: *const ast.Block, name: []const u8) bool {
    return self.stmtsMayMoveIdent(blk.stmts, blk.tail, name);
}


pub fn exprIsDirectMoveOf(self: *const Emitter, expr: *const ast.Expr, name: []const u8) bool {
    return switch (expr.*) {
        .ident => |sp| std.mem.eql(u8, self.sourceOf(sp), name),
        .block => |*b| if (b.tail) |t| self.exprIsDirectMoveOf(t, name) else false,
        .if_expr => |ie| (if (ie.then_block.tail) |tt| self.exprIsDirectMoveOf(tt, name) else false) or
            (if (ie.else_branch) |eb| self.exprIsDirectMoveOf(eb, name) else false),
        else => false,
    };
}


pub fn exprIsDirectMoveAnyOwned(self: *const Emitter, expr: *const ast.Expr) bool {
    return switch (expr.*) {
        .ident => |sp| blk: {
            if (self.lookupScopeVar(self.sourceOf(sp))) |sv| {
                break :blk sv.is_owned_dyn and sv.has_moved_flag;
            }
            break :blk false;
        },
        .block => |*b| if (b.tail) |t| self.exprIsDirectMoveAnyOwned(t) else false,
        .if_expr => |ie| (if (ie.then_block.tail) |tt| self.exprIsDirectMoveAnyOwned(tt) else false) or
            (if (ie.else_branch) |eb| self.exprIsDirectMoveAnyOwned(eb) else false),
        else => false,
    };
}


pub fn stmtMayMoveIdent(self: *const Emitter, stmt: *const ast.Stmt, name: []const u8) bool {
    return switch (stmt.*) {
        .proof_stmt => false,
        .let_stmt => |ls| self.exprIsDirectMoveOf(ls.value, name) or self.exprMayMoveIdent(ls.value, name),
        .use_stmt => |us| self.exprMayMoveIdent(us.expr, name),
        .assign_stmt => |asg| self.exprIsDirectMoveOf(asg.value, name) or self.exprMayMoveIdent(asg.value, name),
        .return_stmt => |rs| if (rs.value) |v| self.exprIsDirectMoveOf(v, name) or self.exprMayMoveIdent(v, name) else false,
        .while_stmt => |ws| self.exprMayMoveIdent(ws.cond, name) or self.blockMayMoveIdent(&ws.body, name),
        .for_stmt => |fs| self.exprMayMoveIdent(fs.iter, name) or self.blockMayMoveIdent(&fs.body, name),
        .expr_stmt => |es| self.exprIsDirectMoveOf(es.expr, name) or self.exprMayMoveIdent(es.expr, name),
    };
}


pub fn callArgConsumesByValue(self: *const Emitter, call_expr: *const ast.Expr, callee: *const ast.Expr, idx: usize, piped: bool) bool {
    if (self.checked.std_intrinsic_calls.get(call_expr)) |_| {
        return idx > 0 or (piped and idx == 0);
    }
    const cn_opt = self.checked.resolvedCallName(callee) orelse
        if (callee.* == .ident) self.sourceOf(callee.ident) else null;
    if (cn_opt) |cn| {
        if (self.findCheckedFn(cn)) |cf| {
            if (idx < cf.param_types.len) {
                const pt = cf.param_types[idx];
                return !isPointerType(pt) and isOwnedDynamicTy(pt);
            }
        }
    }
    if (callee.* == .upper_ident) {
        const un = self.sourceOf(callee.upper_ident);
        if (std.mem.eql(u8, un, "Some") or std.mem.eql(u8, un, "Ok") or std.mem.eql(u8, un, "Err")) return true;
    }
    return false;
}


pub fn exprMayMoveIdent(self: *const Emitter, expr: *const ast.Expr, name: []const u8) bool {
    return switch (expr.*) {
        .unary => |u| self.exprMayMoveIdent(u.operand, name),
        .binary => |b| blk: {
            if (b.op == .pipe and b.right.* == .call) {
                if (self.checked.std_intrinsic_calls.get(b.right) == null and
                    self.callArgConsumesByValue(b.right, b.right.call.callee, 0, false) and
                    self.exprIsDirectMoveOf(b.left, name))
                {
                    break :blk true;
                }
                if (b.right.call.callee.* == .ident and
                    std.mem.eql(u8, self.sourceOf(b.right.call.callee.ident), "map_in_place") and
                    self.exprIsDirectMoveOf(b.left, name) and
                    isOwnedDynamicTy(self.checked.exprType(b.left)))
                {
                    // Non-fold pipe returning Vec moves base through __raw unless discarded;
                    // check only when consumed as value (handled by parent), so inspect args only.
                }
            }
            break :blk self.exprMayMoveIdent(b.left, name) or self.exprMayMoveIdent(b.right, name);
        },
        .call => |c| blk: {
            const is_intr = self.checked.std_intrinsic_calls.get(expr) != null;
            for (c.args, 0..) |a, ai| {
                if (is_intr and ai == 0) {
                    if (self.exprMayMoveIdent(a.value, name)) break :blk true;
                    continue;
                }
                if (self.callArgConsumesByValue(expr, c.callee, ai, false) and self.exprIsDirectMoveOf(a.value, name)) {
                    break :blk true;
                }
                if (self.exprMayMoveIdent(a.value, name)) break :blk true;
            }
            break :blk false;
        },
        .record_lit => |rl| blk: {
            for (rl.fields) |rf| {
                if (rf.value) |v| {
                    if (self.exprIsDirectMoveOf(v, name) or self.exprMayMoveIdent(v, name)) break :blk true;
                } else if (std.mem.eql(u8, self.sourceOf(rf.name), name)) {
                    break :blk true;
                }
            }
            break :blk false;
        },
        .tuple => |tp| blk: {
            for (tp.elems) |el| if (self.exprIsDirectMoveOf(el, name) or self.exprMayMoveIdent(el, name)) break :blk true;
            break :blk false;
        },
        .list => |ls| blk: {
            for (ls.elems) |el| if (self.exprIsDirectMoveOf(el, name) or self.exprMayMoveIdent(el, name)) break :blk true;
            break :blk false;
        },
        .block => |*blk| self.blockMayMoveIdent(blk, name),
        .if_expr => |ie| self.exprMayMoveIdent(ie.cond, name) or
            self.blockMayMoveIdent(&ie.then_block, name) or
            (if (ie.else_branch) |eb| self.exprMayMoveIdent(eb, name) else false),
        .case_expr => |ce| blk: {
            for (ce.arms) |arm| if (self.exprMayMoveIdent(arm.body, name)) break :blk true;
            break :blk false;
        },
        else => false,
    };
}


fn mutatingCallArg(self: *const Emitter, cf: *const sema.CheckedFunction, arg: *const ast.Expr, param: *const sema.Ty, name: []const u8) bool {
    if (!isPointerType(param) and
        !(cf.has_extern_abi and isByteFieldSliceArg(self, arg, param) and param.slice.mutable)) return false;
    const root = self.rootIdentOf(arg) orelse return false;
    return std.mem.eql(u8, root, name);
}

pub fn exprMutatesOrBorrowsIdent(self: *const Emitter, expr: *const ast.Expr, name: []const u8) bool {
    return switch (expr.*) {
        .unary => |u| (u.op == .addr_of and blk: {
            const rn = self.rootIdentOf(u.operand) orelse break :blk false;
            break :blk std.mem.eql(u8, rn, name);
        }) or self.exprMutatesOrBorrowsIdent(u.operand, name),
        .try_op => |t| self.exprMutatesOrBorrowsIdent(t.operand, name),
        .binary => |b| blk: {
            if (b.op == .pipe and b.right.* == .call) {
                if (self.checked.std_intrinsic_calls.get(b.right)) |intr| {
                    if (isMutatingStdIntrinsic(intr.kind)) {
                        if (self.rootIdentOf(b.left)) |rn| {
                            if (std.mem.eql(u8, rn, name)) break :blk true;
                        }
                    }
                } else {
                    if (b.right.call.callee.* == .ident and
                        std.mem.eql(u8, self.sourceOf(b.right.call.callee.ident), "map_in_place"))
                    {
                        if (self.rootIdentOf(b.left)) |rn| {
                            if (std.mem.eql(u8, rn, name)) break :blk true;
                        }
                    }
                    const cn_opt = self.checked.resolvedCallName(b.right.call.callee) orelse
                        if (b.right.call.callee.* == .ident) self.sourceOf(b.right.call.callee.ident) else null;
                    if (cn_opt) |cn| {
                        if (self.findCheckedFn(cn)) |cf| {
                            if (cf.param_types.len > 0) {
                                if (mutatingCallArg(self, cf, b.left, cf.param_types[0], name)) break :blk true;
                                for (b.right.call.args, 1..) |arg, index| {
                                    if (index >= cf.param_types.len) break;
                                    if (mutatingCallArg(self, cf, arg.value, cf.param_types[index], name)) break :blk true;
                                }
                            }
                        }
                    }
                }
            }
            break :blk self.exprMutatesOrBorrowsIdent(b.left, name) or self.exprMutatesOrBorrowsIdent(b.right, name);
        },
        .call => |c| blk: {
            if (self.checked.pool_intrinsic_calls.get(expr)) |intr| {
                if (intr.operation == .spawn or intr.operation == .despawn) {
                    if (c.callee.* == .field) {
                        if (self.rootIdentOf(c.callee.field.target)) |rn| {
                            if (std.mem.eql(u8, rn, name)) break :blk true;
                        }
                    }
                }
            } else if (self.checked.std_intrinsic_calls.get(expr)) |intr| {
                if (isMutatingStdIntrinsic(intr.kind) and c.args.len > 0) {
                    if (self.rootIdentOf(c.args[0].value)) |rn| {
                        if (std.mem.eql(u8, rn, name)) break :blk true;
                    }
                }
            } else {
                const cn_opt = self.checked.resolvedCallName(c.callee) orelse
                    if (c.callee.* == .ident) self.sourceOf(c.callee.ident) else null;
                if (cn_opt) |cn| {
                    if (self.findCheckedFn(cn)) |cf| {
                        for (c.args, 0..) |a, ai| {
                            if (ai >= cf.param_types.len) break;
                            if (mutatingCallArg(self, cf, a.value, cf.param_types[ai], name)) break :blk true;
                        }
                    }
                }
            }
            for (c.args) |a| {
                if (self.exprMutatesOrBorrowsIdent(a.value, name)) break :blk true;
            }
            break :blk false;
        },
        .block => |*blk| self.blockMutatesOrBorrowsIdent(blk, name),
        .if_expr => |ie| self.exprMutatesOrBorrowsIdent(ie.cond, name) or
            self.blockMutatesOrBorrowsIdent(&ie.then_block, name) or
            (if (ie.else_branch) |eb| self.exprMutatesOrBorrowsIdent(eb, name) else false),
        .case_expr => |ce| blk: {
            for (ce.arms) |arm| {
                if (self.exprMutatesOrBorrowsIdent(arm.body, name)) break :blk true;
            }
            break :blk false;
        },
        .view_expr => |vw| blk: {
            if (vw.mode != .shared) {
                if (self.rootIdentOf(vw.target)) |rn| {
                    if (std.mem.eql(u8, rn, name)) break :blk true;
                }
            }
            break :blk self.blockMutatesOrBorrowsIdent(&vw.body, name);
        },
        .fork_expr => |fk| blk: {
            for (fk.branches) |*br| if (self.blockMutatesOrBorrowsIdent(br, name)) break :blk true;
            break :blk false;
        },
        .using_expr => |ue| self.exprMutatesOrBorrowsIdent(ue.target, name),
        else => false,
    };
}


pub fn isValidSimdCmpExpr(
    self: *Emitter,
    rec: *const sema.CheckedRecord,
    elem_param: []const u8,
    locals: []const SimdLocalVar,
    entries: *std.ArrayList(SimdFieldEntry),
    cond: *const ast.Expr,
) ?*const sema.Ty {
    if (cond.* != .binary) return null;
    const b = cond.binary;
    if (!isSimdCmpOp(b.op)) return null;
    const cmp_ty = self.inferSimdExprScalarTy(rec, locals, b.left) orelse
        self.inferSimdExprScalarTy(rec, locals, b.right) orelse return null;
    if (!self.isValidSimdExprForTy(rec, elem_param, locals, entries, b.left, cmp_ty)) return null;
    if (!self.isValidSimdExprForTy(rec, elem_param, locals, entries, b.right, cmp_ty)) return null;
    return cmp_ty;
}


pub fn containsName(list: []const []const u8, name: []const u8) bool {
    for (list) |item| {
        if (std.mem.eql(u8, item, name)) return true;
    }
    return false;
}


pub fn collectPatternBinders(self: *const Emitter, pat: *const ast.Pattern, locals: *std.ArrayList([]const u8)) void {
    switch (pat.*) {
        .ident => |id| locals.append(self.alloc, self.sourceOf(id.name)) catch {},
        .tuple => |tp| for (tp.elems) |el| self.collectPatternBinders(el, locals),
        .constructor => |c| for (c.args) |a| self.collectPatternBinders(a.pattern, locals),
        .alias => |al| {
            self.collectPatternBinders(al.inner, locals);
            locals.append(self.alloc, self.sourceOf(al.name)) catch {};
        },
        .list => |lp| {
            for (lp.elems) |el| self.collectPatternBinders(el, locals);
            if (lp.rest) |rsp| locals.append(self.alloc, self.sourceOf(rsp)) catch {};
        },
        .or_pat => |op| if (op.alternatives.len > 0) self.collectPatternBinders(op.alternatives[0], locals),
        else => {},
    }
}


pub fn collectCapturesBlock(
    self: *const Emitter,
    root_blk: *const ast.Block,
    blk: *const ast.Block,
    locals: *std.ArrayList([]const u8),
    caps: *std.ArrayList(ForkCapture),
) void {
    const lmark = locals.items.len;
    defer locals.shrinkRetainingCapacity(lmark);
    for (blk.stmts) |*st| {
        self.collectCapturesStmt(root_blk, st, locals, caps);
    }
    if (blk.tail) |t| self.collectCapturesExpr(root_blk, t, locals, caps);
}


pub fn collectCapturesStmt(
    self: *const Emitter,
    root_blk: *const ast.Block,
    stmt: *const ast.Stmt,
    locals: *std.ArrayList([]const u8),
    caps: *std.ArrayList(ForkCapture),
) void {
    switch (stmt.*) {
        .proof_stmt => {},
        .let_stmt => |ls| {
            self.collectCapturesExpr(root_blk, ls.value, locals, caps);
            self.collectPatternBinders(ls.pattern, locals);
        },
        .use_stmt => |us| {
            self.collectCapturesExpr(root_blk, us.expr, locals, caps);
            for (us.patterns) |p| self.collectPatternBinders(p, locals);
        },
        .assign_stmt => |asg| {
            self.collectCapturesExpr(root_blk, asg.target, locals, caps);
            self.collectCapturesExpr(root_blk, asg.value, locals, caps);
        },
        .return_stmt => |rs| if (rs.value) |v| self.collectCapturesExpr(root_blk, v, locals, caps),
        .while_stmt => |ws| {
            self.collectCapturesExpr(root_blk, ws.cond, locals, caps);
            self.collectCapturesBlock(root_blk, &ws.body, locals, caps);
        },
        .for_stmt => |fs| {
            self.collectCapturesExpr(root_blk, fs.iter, locals, caps);
            const lmark = locals.items.len;
            defer locals.shrinkRetainingCapacity(lmark);
            self.collectPatternBinders(fs.pattern, locals);
            self.collectCapturesBlock(root_blk, &fs.body, locals, caps);
        },
        .expr_stmt => |es| self.collectCapturesExpr(root_blk, es.expr, locals, caps),
    }
}


pub fn collectCapturesExpr(
    self: *const Emitter,
    root_blk: *const ast.Block,
    expr: *const ast.Expr,
    locals: *std.ArrayList([]const u8),
    caps: *std.ArrayList(ForkCapture),
) void {
    switch (expr.*) {
        .ident => |sp| {
            const name = self.sourceOf(sp);
            if (containsName(locals.items, name)) return;
            const sv = self.lookupScopeVar(name) orelse return;
            for (caps.items) |c| {
                if (std.mem.eql(u8, c.name, name)) return;
            }
            const ty = sv.ty orelse self.checked.exprType(expr) orelse return;
            const is_ptr_or_slice = isPointerType(ty) or ty.* == .slice or ty.* == .collection or
                (ty.* == .view and (ty.view.target.* == .slice or ty.view.target.* == .collection)) or
                (ty.* == .path_borrow and (ty.path_borrow.base.* == .slice or ty.path_borrow.base.* == .collection));
            const by_ptr = sv.is_mut and !is_ptr_or_slice and self.blockMutatesOrBorrowsIdent(root_blk, name);
            caps.append(self.alloc, .{ .name = name, .ty = ty, .by_ptr = by_ptr }) catch {};
        },
        .unary => |u| self.collectCapturesExpr(root_blk, u.operand, locals, caps),
        .binary => |b| {
            self.collectCapturesExpr(root_blk, b.left, locals, caps);
            self.collectCapturesExpr(root_blk, b.right, locals, caps);
        },
        .cast => |c| self.collectCapturesExpr(root_blk, c.expr, locals, caps),
        .call => |c| {
            self.collectCapturesExpr(root_blk, c.callee, locals, caps);
            for (c.args) |a| self.collectCapturesExpr(root_blk, a.value, locals, caps);
        },
        .field => |fld| self.collectCapturesExpr(root_blk, fld.target, locals, caps),
        .index => |ix| {
            self.collectCapturesExpr(root_blk, ix.target, locals, caps);
            self.collectCapturesExpr(root_blk, ix.idx, locals, caps);
        },
        .try_op => |t| self.collectCapturesExpr(root_blk, t.operand, locals, caps),
        .record_lit => |rl| {
            for (rl.fields) |rf| {
                if (rf.value) |v| {
                    self.collectCapturesExpr(root_blk, v, locals, caps);
                } else {
                    const name = self.sourceOf(rf.name);
                    if (!containsName(locals.items, name)) {
                        if (self.lookupScopeVar(name)) |sv| {
                            var already = false;
                            for (caps.items) |c| if (std.mem.eql(u8, c.name, name)) {
                                already = true;
                            };
                            if (!already) {
                                if (sv.ty) |ty| {
                                    const is_ptr_or_slice = isPointerType(ty) or ty.* == .slice or ty.* == .collection;
                                    const by_ptr = sv.is_mut and !is_ptr_or_slice and self.blockMutatesOrBorrowsIdent(root_blk, name);
                                    caps.append(self.alloc, .{ .name = name, .ty = ty, .by_ptr = by_ptr }) catch {};
                                }
                            }
                        }
                    }
                }
            }
        },
        .tuple => |tp| for (tp.elems) |el| self.collectCapturesExpr(root_blk, el, locals, caps),
        .list => |ls| for (ls.elems) |el| self.collectCapturesExpr(root_blk, el, locals, caps),
        .block => |*blk| self.collectCapturesBlock(root_blk, blk, locals, caps),
        .if_expr => |ie| {
            self.collectCapturesExpr(root_blk, ie.cond, locals, caps);
            self.collectCapturesBlock(root_blk, &ie.then_block, locals, caps);
            if (ie.else_branch) |eb| self.collectCapturesExpr(root_blk, eb, locals, caps);
        },
        .case_expr => |ce| {
            for (ce.subjects) |s| self.collectCapturesExpr(root_blk, s, locals, caps);
            for (ce.arms) |arm| {
                const lmark = locals.items.len;
                defer locals.shrinkRetainingCapacity(lmark);
                if (arm.alternatives.len > 0) {
                    for (arm.alternatives[0]) |p| self.collectPatternBinders(p, locals);
                }
                if (arm.guard) |g| self.collectCapturesExpr(root_blk, g, locals, caps);
                self.collectCapturesExpr(root_blk, arm.body, locals, caps);
            }
        },
        .lambda => |lam| {
            const lmark = locals.items.len;
            defer locals.shrinkRetainingCapacity(lmark);
            for (lam.params) |p| locals.append(self.alloc, self.sourceOf(p.name)) catch {};
            self.collectCapturesBlock(root_blk, &lam.body, locals, caps);
        },
        .view_expr => |vw| {
            self.collectCapturesExpr(root_blk, vw.target, locals, caps);
            const lmark = locals.items.len;
            defer locals.shrinkRetainingCapacity(lmark);
            if (vw.binding) |bspan| locals.append(self.alloc, self.sourceOf(bspan)) catch {};
            self.collectCapturesBlock(root_blk, &vw.body, locals, caps);
        },
        .fork_expr => |fk| for (fk.branches) |*br| self.collectCapturesBlock(root_blk, br, locals, caps),
        .todo_expr => |td| if (td.message) |m| self.collectCapturesExpr(root_blk, m, locals, caps),
        .panic_expr => |pn| if (pn.message) |m| self.collectCapturesExpr(root_blk, m, locals, caps),
        else => {},
    }
}


pub fn collectFreeCaptures(self: *const Emitter, br: *const ast.Block) ![]const ForkCapture {
    var locals: std.ArrayList([]const u8) = .empty;
    var caps: std.ArrayList(ForkCapture) = .empty;
    self.collectCapturesBlock(br, br, &locals, &caps);
    return try caps.toOwnedSlice(self.alloc);
}


pub fn collectFreeLambdaCaptures(self: *const Emitter, lam: anytype) ![]const ForkCapture {
    var locals: std.ArrayList([]const u8) = .empty;
    for (lam.params) |p| {
        locals.append(self.alloc, self.sourceOf(p.name)) catch {};
    }
    var caps: std.ArrayList(ForkCapture) = .empty;
    self.collectCapturesBlock(&lam.body, &lam.body, &locals, &caps);
    return try caps.toOwnedSlice(self.alloc);
}


pub fn emitLambdaExpr(self: *Emitter, full_expr: *const ast.Expr, lam: anytype) Io.Writer.Error!void {
    const fn_ty_opt = self.checked.exprType(full_expr);
    const fn_info = if (fn_ty_opt) |ft| if (ft.* == .fn_ty) ft.fn_ty else null else null;
    const ret_ty: ?*const sema.Ty = if (fn_info) |fi| fi.ret else null;
    const ret_is_void = if (ret_ty) |rt| isVoidTy(rt) else (lam.ret == null and lam.body.tail == null);
    const caps = self.collectFreeLambdaCaptures(lam) catch &.{};
    const has_callback_parameter = if (fn_info) |info| for (info.params) |param| {
        if (param.* == .fn_ty) break true;
    } else false else false;
    const use_callable_struct = caps.len != 0 or has_callback_parameter;

    if (!use_callable_struct) {
        try self.w.writeAll("(&((struct {\n");
        self.indent += 1;
        try self.writeIndent();
        try self.w.writeAll("pub fn call(");
    } else {
        try self.w.writeAll("(struct {\n");
        self.indent += 1;
        for (caps) |cap| {
            try self.writeIndent();
            try self.emitIdent(cap.name);
            try self.w.writeAll(": ");
            if (cap.by_ptr) try self.w.writeByte('*');
            try self.emitTy(cap.ty);
            try self.w.writeAll(",\n");
        }
        try self.writeIndent();
        try self.w.writeAll(if (caps.len == 0) "pub fn call(_: @This()" else "pub fn call(__ctx: @This()");
    }

    const param_znames: []?[]const u8 = self.alloc.alloc(?[]const u8, lam.params.len) catch &.{};
    for (lam.params, 0..) |p, pi| {
        const pname = self.sourceOf(p.name);
        if (pi < param_znames.len) {
            param_znames[pi] = if (self.lookupScopeVar(pname) != null or self.findCheckedFn(pname) != null)
                std.fmt.allocPrint(self.alloc, "{s}__sh_{d}", .{ pname, self.nextLabel() }) catch null
            else
                null;
        }
        if (use_callable_struct or pi > 0) try self.w.writeAll(", ");
        try self.emitIdent((if (pi < param_znames.len) param_znames[pi] else null) orelse pname);
        try self.w.writeAll(": ");
        if (fn_info != null and pi < fn_info.?.params.len and fn_info.?.params[pi].* != .err) {
            if (fn_info.?.params[pi].* == .fn_ty) {
                try self.w.writeAll("anytype");
            } else {
                try self.emitTy(fn_info.?.params[pi]);
            }
        } else if (p.ty) |pt| {
            try self.emitAstType(pt);
        } else {
            try self.w.writeAll("usize");
        }
    }
    try self.w.writeAll(") ");
    if (ret_ty != null and ret_ty.?.* != .err) {
        if (ret_ty.?.* == .fn_ty) {
            try self.w.writeAll("AethelClosure(");
            try self.emitTy(ret_ty.?);
            try self.w.writeByte(')');
        } else {
            try self.emitTy(ret_ty.?);
        }
    } else if (lam.ret) |rt| {
        try self.emitAstType(rt);
    } else {
        try self.w.writeAll("void");
    }
    try self.w.writeAll(" {\n");

    self.indent += 1;
    const prev_ret = self.current_fn_ret;
    const prev_deref = self.deref_idents;
    const prev_ctx_vals = self.ctx_value_idents;
    const prev_scopes = self.scope_vars;
    self.current_fn_ret = ret_ty;
    var w_deref: std.ArrayList([]const u8) = .empty;
    var w_ctx_vals: std.ArrayList([]const u8) = .empty;
    var w_scopes: std.ArrayList(ScopeVar) = .empty;
    for (caps) |cap| {
        if (cap.by_ptr) {
            w_deref.append(self.alloc, cap.name) catch {};
        } else {
            w_ctx_vals.append(self.alloc, cap.name) catch {};
        }
        w_scopes.append(self.alloc, .{ .name = cap.name, .ty = cap.ty, .is_mut = cap.by_ptr }) catch {};
    }
    for (lam.params, 0..) |p, pi| {
        const pty: ?*const sema.Ty = if (fn_info != null and pi < fn_info.?.params.len) fn_info.?.params[pi] else null;
        const pname = self.sourceOf(p.name);
        const pzn: ?[]const u8 = if (pi < param_znames.len) param_znames[pi] else null;
        w_scopes.append(self.alloc, .{
            .name = pname,
            .zig_name = pzn,
            .ty = pty,
            .is_mut = p.mutable or (pty != null and isPointerType(pty.?)),
        }) catch {};
        if (!std.mem.eql(u8, pname, "_") and !self.blockMentionsIdent(&lam.body, pname)) {
            try self.writeIndent();
            try self.w.writeAll("_ = ");
            try self.emitIdent(pzn orelse pname);
            try self.w.writeAll(";\n");
        }
    }
    self.deref_idents = w_deref;
    self.ctx_value_idents = w_ctx_vals;
    self.scope_vars = w_scopes;
    defer {
        self.current_fn_ret = prev_ret;
        self.deref_idents = prev_deref;
        self.ctx_value_idents = prev_ctx_vals;
        self.scope_vars = prev_scopes;
    }

    const lam_use = try self.emitStmtsWithRest(lam.body.stmts, lam.body.tail);
    if (lam_use) |us| {
        if (!ret_is_void and !self.useResultIsVoid(us)) {
            try self.writeIndent();
            try self.w.writeAll("return ");
            try self.emitUseValueExpr(us);
            try self.w.writeAll(";\n");
        }
    } else if (lam.body.tail) |t| {
        if (ret_is_void) {
            try self.emitTailStmt(t);
        } else {
            try self.writeIndent();
            try self.w.writeAll("return ");
            if (ret_ty != null and ret_ty.?.* != .err) {
                try self.emitCoercedExpr(t, ret_ty.?);
            } else {
                try self.emitExpr(t);
            }
            try self.w.writeAll(";\n");
        }
    }

    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeAll("}\n");
    self.indent -= 1;
    try self.writeIndent();
    if (!use_callable_struct) {
        try self.w.writeAll("}).call))");
    } else {
        self.scope_vars = prev_scopes;
        try self.w.writeAll("}){ ");
        for (caps, 0..) |cap, ci| {
            if (ci > 0) try self.w.writeAll(", ");
            try self.w.writeByte('.');
            try self.emitIdent(cap.name);
            try self.w.writeAll(" = ");
            if (cap.by_ptr) try self.w.writeByte('&');
            if (self.isDerefIdent_slice(prev_deref.items, cap.name)) {
                try self.w.writeAll("(__ctx.");
                try self.emitIdent(cap.name);
                try self.w.writeAll(".*)");
            } else if (self.isDerefIdent_slice(prev_ctx_vals.items, cap.name)) {
                try self.w.writeAll("__ctx.");
                try self.emitIdent(cap.name);
            } else {
                try self.emitBoundIdent(cap.name);
            }
        }
        try self.w.writeAll(" }");
    }
}


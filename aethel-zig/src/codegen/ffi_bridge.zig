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
const isVoidTy = Emitter.isVoidTy;
const isSimdCmpOp = Emitter.isSimdCmpOp;

pub fn emitExternDecl(self: *Emitter, decl: *const ast.Decl) Io.Writer.Error!void {
    const ex = decl.kind.extern_decl;
    const abi_slice = self.sourceOf(ex.abi);
    try self.w.print("// extern {s} C-ABI declarations\n", .{abi_slice});
    for (ex.fns) |ef| {
        const fname = self.sourceOf(ef.name);
        const cf = self.findCheckedFn(fname);
        try self.w.writeAll("extern \"c\" fn ");
        try self.emitIdent(fname);
        try self.w.writeByte('(');
        var first = true;
        for (ef.params, 0..) |p, pi| {
            const pty_resolved: ?*const sema.Ty = if (cf != null and pi < cf.?.param_types.len) cf.?.param_types[pi] else null;
            if (pty_resolved != null and (pty_resolved.?.* == .slice or (pty_resolved.?.* == .view and pty_resolved.?.view.target.* == .slice))) {
                const ExternSliceInfo = struct { mutable: bool, elem: *const sema.Ty };
                const sl: ExternSliceInfo = if (pty_resolved.?.* == .slice)
                    .{ .mutable = pty_resolved.?.slice.mutable, .elem = pty_resolved.?.slice.elem }
                else
                    .{ .mutable = pty_resolved.?.view.mode == .exclusive and pty_resolved.?.view.target.slice.mutable, .elem = pty_resolved.?.view.target.slice.elem };
                if (!first) try self.w.writeAll(", ");
                first = false;
                try self.emitIdent(self.sourceOf(p.name));
                try self.w.writeAll("_ptr: [*]");
                if (!sl.mutable) try self.w.writeAll("const ");
                try self.emitTy(sl.elem);
                try self.w.writeAll(", ");
                try self.emitIdent(self.sourceOf(p.name));
                try self.w.writeAll("_len: usize");
                continue;
            }
            if (p.ty) |pty| {
                if (pty.* == .slice) {
                    if (!first) try self.w.writeAll(", ");
                    first = false;
                    try self.emitIdent(self.sourceOf(p.name));
                    try self.w.writeAll("_ptr: [*]");
                    if (!pty.slice.mutable) try self.w.writeAll("const ");
                    try self.emitAstType(pty.slice.elem);
                    try self.w.writeAll(", ");
                    try self.emitIdent(self.sourceOf(p.name));
                    try self.w.writeAll("_len: usize");
                    continue;
                }
            }
            if (!first) try self.w.writeAll(", ");
            first = false;
            try self.emitIdent(self.sourceOf(p.name));
            try self.w.writeAll(": ");
            if (pty_resolved != null and pty_resolved.?.* != .err) {
                try self.emitTy(pty_resolved.?);
            } else if (p.ty) |pty| {
                try self.emitAstType(pty);
            } else {
                try self.w.writeAll("usize");
            }
        }
        try self.w.writeAll(") ");
        if (cf != null and cf.?.ret_type.* != .err) {
            try self.emitTy(cf.?.ret_type);
        } else if (ef.ret) |ret| {
            try self.emitAstType(ret);
        } else {
            try self.w.writeAll("void");
        }
        try self.w.writeAll(";\n");
    }
    try self.w.writeByte('\n');
}


pub fn isPointerType(ty: *const sema.Ty) bool {
    if (ty.* == .path_borrow) {
        return ty.path_borrow.base.* != .collection and ty.path_borrow.base.* != .slice and ty.path_borrow.base.* != .opaque_ty;
    }
    if (ty.* == .view) {
        return ty.view.target.* != .collection and ty.view.target.* != .slice and ty.view.target.* != .opaque_ty;
    }
    return false;
}


pub fn findPathBorrowFieldIndices(
    self: *const Emitter,
    ridx: usize,
    pb_ty: *const sema.Ty,
) []const usize {
    const rec = &self.checked.records[ridx];
    var list: std.ArrayList(usize) = .empty;
    if (pb_ty.* == .path_borrow) {
        for (pb_ty.path_borrow.paths) |fp| {
            if (fp.len == 0) continue;
            const fnm = self.sourceOf(fp[0]);
            if (findRecordFieldIdx(rec, fnm)) |fi| {
                var dup = false;
                for (list.items) |prev| if (prev == fi) {
                    dup = true;
                };
                if (!dup) list.append(self.alloc, fi) catch {};
            }
        }
    }
    if (list.items.len == 0) {
        for (0..rec.fields.len) |fi| list.append(self.alloc, fi) catch {};
    }
    return list.toOwnedSlice(self.alloc) catch &.{};
}


pub fn emitCallbackCAbiFnPtrTy(self: *Emitter, ft: sema.FnTy) Io.Writer.Error!void {
    try self.w.writeAll("*const fn (");
    var first = true;
    for (ft.params) |p| {
        if (!first) try self.w.writeAll(", ");
        first = false;
        if (p.* == .string) {
            try self.w.writeAll("noalias [*]const u8, usize");
        } else if (p.* == .slice or (p.* == .view and p.view.target.* == .slice)) {
            const mutable = if (p.* == .slice) p.slice.mutable else (p.view.mode == .exclusive and p.view.target.slice.mutable);
            const elem = if (p.* == .slice) p.slice.elem else p.view.target.slice.elem;
            try self.w.writeAll("noalias [*]");
            if (!mutable) try self.w.writeAll("const ");
            try self.emitTy(elem);
            try self.w.writeAll(", usize");
        } else {
            try self.emitTy(p);
        }
    }
    try self.w.writeAll(") callconv(.c) ");
    if (isVoidTy(ft.ret)) {
        try self.w.writeAll("void");
    } else {
        try self.emitTy(ft.ret);
    }
}


pub fn emitCAbiParamSignature(
    self: *Emitter,
    pname: []const u8,
    pty: *const sema.Ty,
    first: *bool,
) Io.Writer.Error!void {
    if (pty.* == .string) {
        if (!first.*) try self.w.writeAll(", ");
        first.* = false;
        try self.emitIdent(pname);
        try self.w.writeAll("_ptr: [*]const u8, ");
        try self.emitIdent(pname);
        try self.w.writeAll("_len: usize");
        return;
    }
    if (pty.* == .fn_ty) {
        if (!first.*) try self.w.writeAll(", ");
        first.* = false;
        try self.emitIdent(pname);
        try self.w.writeAll("_cb: ");
        try self.emitCallbackCAbiFnPtrTy(pty.fn_ty);
        return;
    }
    if (pty.* == .slice or (pty.* == .view and pty.view.target.* == .slice)) {
        const mutable = if (pty.* == .slice) pty.slice.mutable else (pty.view.mode == .exclusive and pty.view.target.slice.mutable);
        const elem = if (pty.* == .slice) pty.slice.elem else pty.view.target.slice.elem;
        if (!first.*) try self.w.writeAll(", ");
        first.* = false;
        try self.emitIdent(pname);
        try self.w.writeAll("_ptr: [*]");
        if (!mutable) try self.w.writeAll("const ");
        try self.emitTy(elem);
        try self.w.writeAll(", ");
        try self.emitIdent(pname);
        try self.w.writeAll("_len: usize");
        return;
    }
    if (self.tyBackingKind(pty)) |bk| {
        const rec = &self.checked.records[bk.ridx];
        switch (bk.kind) {
            .soa => {
                const fidxs = self.findPathBorrowFieldIndices(bk.ridx, pty);
                const is_mut = switch (pty.*) {
                    .path_borrow => |pb| pb.mode == null or pb.mode.? == .exclusive,
                    .view => |v| v.mode == .exclusive,
                    .collection => true,
                    else => false,
                };
                for (fidxs) |fi| {
                    const f = rec.fields[fi];
                    if (!first.*) try self.w.writeAll(", ");
                    first.* = false;
                    try self.w.print("{s}_{s}_ptr: [*]{s}", .{ pname, f.name, if (is_mut) "" else "const " });
                    try self.emitTy(f.ty);
                }
                if (!first.*) try self.w.writeAll(", ");
                first.* = false;
                try self.w.print("{s}_len: usize", .{pname});
                return;
            },
            .aosoa => |w| {
                const is_mut = switch (pty.*) {
                    .path_borrow => |pb| pb.mode == null or pb.mode.? == .exclusive,
                    .view => |v| v.mode == .exclusive,
                    .collection => true,
                    else => false,
                };
                if (!first.*) try self.w.writeAll(", ");
                first.* = false;
                try self.w.print("{s}_tiles: [*]{s}__AethelTile_{d}_{s}, {s}_base: usize, {s}_len: usize", .{
                    pname,
                    if (is_mut) "" else "const ",
                    w,
                    rec.name,
                    pname,
                    pname,
                });
                return;
            },
            .aos_slice => {},
        }
    }
    if (!first.*) try self.w.writeAll(", ");
    first.* = false;
    try self.emitIdent(pname);
    try self.w.writeAll(": ");
    try self.emitTy(pty);
}


pub fn emitExternalFnProto(self: *Emitter, decl: *const ast.Decl) Io.Writer.Error!void {
    const fd = decl.kind.fn_decl;
    const fname = self.checked.declCanonicalName(decl.span.start) orelse self.sourceOf(fd.name);
    const cf = self.findCheckedFn(fname) orelse return;
    const ext_sym = cf.rust_sym orelse fname;
    try self.w.print("// @external(rust) {s} -> {s}\n", .{ fname, ext_sym });
    try self.w.writeAll("extern \"c\" fn ");
    try self.emitIdent(ext_sym);
    try self.w.writeByte('(');
    var first = true;
    for (fd.params, 0..) |p, pi| {
        const pty = if (pi < cf.param_types.len) cf.param_types[pi] else continue;
        try self.emitCAbiParamSignature(self.sourceOf(p.name), pty, &first);
    }
    try self.w.writeAll(") ");
    try self.emitTy(cf.ret_type);
    try self.w.writeAll(";\n\n");
}


pub fn hasExternMarshaledArg(self: *const Emitter, pt: *const sema.Ty) bool {
    if (pt.* == .string or pt.* == .fn_ty) return true;
    if (pt.* == .slice or (pt.* == .view and pt.view.target.* == .slice)) return true;
    return self.tyBackingKind(pt) != null;
}


pub fn emitExternCallbackTrampoline(self: *Emitter, ft: sema.FnTy, arg_val: *const ast.Expr) Io.Writer.Error!void {
    try self.w.writeAll("&((struct {\n");
    self.indent += 1;
    try self.writeIndent();
    try self.w.writeAll("fn __aethel_cb(");
    var first = true;
    for (ft.params, 0..) |cp, ci| {
        if (!first) try self.w.writeAll(", ");
        first = false;
        if (cp.* == .string) {
            try self.w.print("noalias __cb_{d}_ptr: [*]const u8, __cb_{d}_len: usize", .{ ci, ci });
        } else if (cp.* == .slice or (cp.* == .view and cp.view.target.* == .slice)) {
            const mutable = if (cp.* == .slice) cp.slice.mutable else (cp.view.mode == .exclusive and cp.view.target.slice.mutable);
            const elem = if (cp.* == .slice) cp.slice.elem else cp.view.target.slice.elem;
            try self.w.print("noalias __cb_{d}_ptr: [*]", .{ci});
            if (!mutable) try self.w.writeAll("const ");
            try self.emitTy(elem);
            try self.w.print(", __cb_{d}_len: usize", .{ci});
        } else {
            try self.w.print("__cb_{d}: ", .{ci});
            try self.emitTy(cp);
        }
    }
    try self.w.writeAll(") callconv(.c) ");
    const ret_void = isVoidTy(ft.ret);
    if (ret_void) {
        try self.w.writeAll("void");
    } else {
        try self.emitTy(ft.ret);
    }
    try self.w.writeAll(" {\n");
    self.indent += 1;

    if (arg_val.* == .lambda) {
        const lam = arg_val.lambda;
        const prev_ret = self.current_fn_ret;
        const prev_deref = self.deref_idents;
        const prev_ctx_vals = self.ctx_value_idents;
        const prev_scopes = self.scope_vars;
        self.current_fn_ret = ft.ret;
        var w_scopes: std.ArrayList(ScopeVar) = .empty;
        for (lam.params, 0..) |lp, pi| {
            const pname = self.sourceOf(lp.name);
            const cp = if (pi < ft.params.len) ft.params[pi] else lp_blk: {
                break :lp_blk self.checked.exprType(arg_val) orelse break;
            };
            try self.writeIndent();
            try self.w.writeAll("const ");
            try self.emitIdent(pname);
            try self.w.writeAll(": ");
            try self.emitTy(cp);
            if (cp.* == .string or cp.* == .slice or (cp.* == .view and cp.view.target.* == .slice)) {
                try self.w.print(" = __cb_{d}_ptr[0..__cb_{d}_len];\n", .{ pi, pi });
            } else {
                try self.w.print(" = __cb_{d};\n", .{pi});
            }
            w_scopes.append(self.alloc, .{
                .name = pname,
                .ty = cp,
                .is_mut = lp.mutable or isPointerType(cp),
            }) catch {};
            if (!std.mem.eql(u8, pname, "_") and !self.blockMentionsIdent(&lam.body, pname)) {
                try self.writeIndent();
                try self.w.writeAll("_ = &");
                try self.emitIdent(pname);
                try self.w.writeAll(";\n");
            }
        }
        self.deref_idents = .empty;
        self.ctx_value_idents = .empty;
        self.scope_vars = w_scopes;
        defer {
            self.current_fn_ret = prev_ret;
            self.deref_idents = prev_deref;
            self.ctx_value_idents = prev_ctx_vals;
            self.scope_vars = prev_scopes;
        }
        const lam_use = try self.emitStmtsWithRest(lam.body.stmts, lam.body.tail);
        if (lam_use) |us| {
            if (!ret_void and !self.useResultIsVoid(us)) {
                try self.writeIndent();
                try self.w.writeAll("return ");
                try self.emitUseValueExpr(us);
                try self.w.writeAll(";\n");
            }
        } else if (lam.body.tail) |t| {
            if (ret_void) {
                try self.emitTailStmt(t);
            } else {
                try self.writeIndent();
                try self.w.writeAll("return ");
                try self.emitCoercedExpr(t, ft.ret);
                try self.w.writeAll(";\n");
            }
        }
    } else {
        const target_name: []const u8 = self.checked.resolvedIdentName(arg_val) orelse
            if (arg_val.* == .ident) self.sourceOf(arg_val.ident) else if (arg_val.* == .field) self.sourceOf(arg_val.field.name) else "";
        try self.writeIndent();
        if (!ret_void) {
            try self.w.writeAll("return ");
        }
        if (std.mem.eql(u8, target_name, "main")) {
            try self.w.writeAll("aethel_main");
        } else {
            try self.emitIdent(target_name);
        }
        try self.w.writeByte('(');
        for (ft.params, 0..) |cp, ci| {
            if (ci > 0) try self.w.writeAll(", ");
            if (cp.* == .string or cp.* == .slice or (cp.* == .view and cp.view.target.* == .slice)) {
                try self.w.print("__cb_{d}_ptr[0..__cb_{d}_len]", .{ ci, ci });
            } else {
                try self.w.print("__cb_{d}", .{ci});
            }
        }
        try self.w.writeAll(");\n");
    }

    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeAll("}\n");
    self.indent -= 1;
    try self.writeIndent();
    try self.w.writeAll("}).__aethel_cb)");
}


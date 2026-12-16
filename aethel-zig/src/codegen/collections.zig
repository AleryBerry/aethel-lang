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
const isSimdCmpOp = Emitter.isSimdCmpOp;

pub fn isVecTyOrViewToVec(self: *const Emitter, ty: ?*const sema.Ty) bool {
    _ = self;
    const t = ty orelse return false;
    const inner: *const sema.Ty = switch (t.*) {
        .view => |v| v.target,
        .path_borrow => |pb| pb.base,
        else => t,
    };
    return inner.* == .vec;
}


pub fn emitVecListLiteral(self: *Emitter, elems: []const *const ast.Expr, vec_ty: *const sema.Ty) Io.Writer.Error!void {
    try self.emitTy(vec_ty);
    if (elems.len == 0) {
        try self.w.writeAll(".new()");
        return;
    }
    const elem_ty = vec_ty.vec.elem_ty;
    try self.w.writeAll(".fromSlice(&[_]");
    try self.emitTy(elem_ty);
    try self.w.writeAll("{ ");
    for (elems, 0..) |el, ei| {
        if (ei > 0) try self.w.writeAll(", ");
        try self.emitCoercedExpr(el, elem_ty);
    }
    try self.w.writeAll(" })");
}


pub fn emitStdIntrinsicRecv(
    self: *Emitter,
    args: []const ast.CallArg,
    piped_recv: ?*const ast.Expr,
) Io.Writer.Error!void {
    const recv_expr = piped_recv orelse args[0].value;
    try self.w.writeByte('(');
    try self.emitExpr(recv_expr);
    try self.w.writeByte(')');
}


fn isByte(ty: *const sema.Ty) bool {
    const integer = ty.isInteger() orelse return false;
    return !integer.signed and integer.bits == 8;
}

pub fn emitStdIntrinsicCall(
    self: *Emitter,
    intr: sema.StdIntrinsicCall,
    args: []const ast.CallArg,
    piped_recv: ?*const ast.Expr,
) Io.Writer.Error!void {
    if (self.container_trace and piped_recv == null and !intr.recv_is_ptr and
        args.len > 0 and args[0].value.* == .ident)
    {
        const observation: ?[]const u8 = switch (intr.kind) {
            .map_insert, .map_get, .map_remove => "__result",
            .set_insert => "if (__result) null else 0",
            .set_contains, .set_remove => "if (__result) 0 else null",
            else => null,
        };
        if (observation) |observed| {
            const byte_map = intr.container_ty.* == .map and
                isByte(intr.container_ty.map.key_ty) and isByte(intr.container_ty.map.val_ty);
            const byte_set = intr.container_ty.* == .set and isByte(intr.container_ty.set.elem_ty);
            if (byte_map or byte_set) {
                try self.w.writeAll("(trace: { const __result = ");
                self.container_trace = false;
                defer self.container_trace = true;
                try emitStdIntrinsicCall(self, intr, args, piped_recv);
                try self.w.writeAll("; aethelTraceContainer");
                try self.w.writeByte('(');
                try self.emitExpr(args[0].value);
                try self.w.print(", {s}); break :trace __result; }})", .{observed});
                return;
            }
        }
    }
    const roff: usize = if (piped_recv != null) 0 else 1;
    const is_layout_vec = intr.container_ty.* == .vec and self.tyBackingKind(intr.container_ty) != null;
    switch (intr.kind) {
        .vec_new, .map_new, .set_new, .deque_new => {
            try self.emitTy(intr.container_ty);
            try self.w.writeAll(".new()");
        },
        .vec_with_capacity, .map_with_capacity, .set_with_capacity, .deque_with_capacity => {
            try self.emitTy(intr.container_ty);
            try self.w.writeAll(".withCapacity(@as(u64, @intCast(");
            try self.emitExpr(args[0].value);
            try self.w.writeAll(")))");
        },
        .vec_len, .map_len, .set_len, .deque_len => {
            try self.w.writeAll("@as(u64, @intCast(");
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".len))");
        },
        .vec_capacity => {
            if (self.tyBackingKind(intr.container_ty)) |bk| {
                switch (bk.kind) {
                    .aosoa => |w| {
                        try self.w.writeAll("@as(u64, @intCast(");
                        try self.emitStdIntrinsicRecv(args, piped_recv);
                        try self.w.print(".tile_cap * {d}))", .{w});
                        return;
                    },
                    else => {},
                }
            }
            try self.w.writeAll("@as(u64, @intCast(");
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".cap))");
        },
        .vec_is_empty, .map_is_empty, .set_is_empty, .deque_is_empty => {
            try self.w.writeByte('(');
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".len == 0)");
        },
        .vec_push => {
            const elem_ty = intr.container_ty.vec.elem_ty;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".push(");
            try self.emitCoercedExpr(args[roff].value, elem_ty);
            try self.w.writeByte(')');
        },
        .vec_pop => {
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".pop()");
        },
        .vec_get => {
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(if (is_layout_vec) ".getOpt(@as(u64, @intCast(" else ".get(@as(u64, @intCast(");
            try self.emitExpr(args[roff].value);
            try self.w.writeAll(")))");
        },
        .vec_set => {
            const elem_ty = intr.container_ty.vec.elem_ty;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(if (is_layout_vec) ".setChecked(@as(u64, @intCast(" else ".set(@as(u64, @intCast(");
            try self.emitExpr(args[roff].value);
            try self.w.writeAll(")), ");
            try self.emitCoercedExpr(args[roff + 1].value, elem_ty);
            try self.w.writeByte(')');
        },
        .vec_swap_remove => {
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".swapRemove(@as(u64, @intCast(");
            try self.emitExpr(args[roff].value);
            try self.w.writeAll(")))");
        },
        .vec_reserve => {
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".reserve(@as(u64, @intCast(");
            try self.emitExpr(args[roff].value);
            try self.w.writeAll(")))");
        },
        .vec_clear, .map_clear, .set_clear, .deque_clear => {
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".clear()");
        },
        .vec_as_slice => {
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".asSlice()");
        },
        .vec_as_mut_slice => {
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".mutSlice()");
        },
        .vec_as_collection => {
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(if (is_layout_vec) ".asView()" else ".asSlice()");
        },
        .map_insert => {
            const kv = intr.container_ty.map;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".insert(");
            try self.emitCoercedExpr(args[roff].value, kv.key_ty);
            try self.w.writeAll(", ");
            try self.emitCoercedExpr(args[roff + 1].value, kv.val_ty);
            try self.w.writeByte(')');
        },
        .map_put => {
            const kv = intr.container_ty.map;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".put(");
            try self.emitCoercedExpr(args[roff].value, kv.key_ty);
            try self.w.writeAll(", ");
            try self.emitCoercedExpr(args[roff + 1].value, kv.val_ty);
            try self.w.writeByte(')');
        },
        .map_get => {
            const kv = intr.container_ty.map;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".get(");
            try self.emitCoercedExpr(args[roff].value, kv.key_ty);
            try self.w.writeByte(')');
        },
        .map_contains => {
            const kv = intr.container_ty.map;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".contains(");
            try self.emitCoercedExpr(args[roff].value, kv.key_ty);
            try self.w.writeByte(')');
        },
        .map_remove => {
            const kv = intr.container_ty.map;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".remove(");
            try self.emitCoercedExpr(args[roff].value, kv.key_ty);
            try self.w.writeByte(')');
        },
        .set_insert => {
            const et = intr.container_ty.set.elem_ty;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".insert(");
            try self.emitCoercedExpr(args[roff].value, et);
            try self.w.writeByte(')');
        },
        .set_contains => {
            const et = intr.container_ty.set.elem_ty;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".contains(");
            try self.emitCoercedExpr(args[roff].value, et);
            try self.w.writeByte(')');
        },
        .set_remove => {
            const et = intr.container_ty.set.elem_ty;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".remove(");
            try self.emitCoercedExpr(args[roff].value, et);
            try self.w.writeByte(')');
        },
        .deque_push_back => {
            const et = intr.container_ty.deque.elem_ty;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".pushBack(");
            try self.emitCoercedExpr(args[roff].value, et);
            try self.w.writeByte(')');
        },
        .deque_push_front => {
            const et = intr.container_ty.deque.elem_ty;
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".pushFront(");
            try self.emitCoercedExpr(args[roff].value, et);
            try self.w.writeByte(')');
        },
        .deque_pop_front => {
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".popFront()");
        },
        .deque_pop_back => {
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".popBack()");
        },
        .deque_get => {
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".get(@as(u64, @intCast(");
            try self.emitExpr(args[roff].value);
            try self.w.writeAll(")))");
        },
        .str_len => {
            try self.w.writeAll("@as(u64, @intCast(");
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".len))");
        },
        .str_is_empty => {
            try self.w.writeByte('(');
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(".len == 0)");
        },
        .str_eq => {
            try self.w.writeAll("std.mem.eql(u8, ");
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(", ");
            try self.emitExpr(args[roff].value);
            try self.w.writeByte(')');
        },
        .str_concat => {
            try self.w.writeAll("aethelConcat(");
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(", ");
            try self.emitExpr(args[roff].value);
            try self.w.writeByte(')');
        },
        .str_repeat => {
            try self.w.writeAll("aethelStrRepeat(");
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(", @as(u64, @intCast(");
            try self.emitExpr(args[roff].value);
            try self.w.writeAll(")))");
        },
        .str_starts_with => {
            try self.w.writeAll("aethelStrStartsWith(");
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(", ");
            try self.emitExpr(args[roff].value);
            try self.w.writeByte(')');
        },
        .str_ends_with => {
            try self.w.writeAll("aethelStrEndsWith(");
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(", ");
            try self.emitExpr(args[roff].value);
            try self.w.writeByte(')');
        },
        .str_contains => {
            try self.w.writeAll("aethelStrContains(");
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(", ");
            try self.emitExpr(args[roff].value);
            try self.w.writeByte(')');
        },
        .str_byte_at => {
            try self.w.writeAll("aethelStrByteAt(");
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(", @as(u64, @intCast(");
            try self.emitExpr(args[roff].value);
            try self.w.writeAll(")))");
        },
        .str_slice_bytes => {
            try self.w.writeAll("aethelStrSlice(");
            try self.emitStdIntrinsicRecv(args, piped_recv);
            try self.w.writeAll(", @as(u64, @intCast(");
            try self.emitExpr(args[roff].value);
            try self.w.writeAll(")), @as(u64, @intCast(");
            try self.emitExpr(args[roff + 1].value);
            try self.w.writeAll(")))");
        },
    }
}

pub fn emitPoolIntrinsicCall(
    self: *Emitter,
    call_expr: *const ast.Expr,
    operation: sema.PoolOperation,
    args: []const ast.CallArg,
    piped_recv: ?*const ast.Expr,
) Io.Writer.Error!void {
    const callee = call_expr.call.callee;
    const receiver = piped_recv orelse if (callee.* == .field) callee.field.target else null;
    const recv_offset: usize = if (piped_recv != null) 0 else 1;
    switch (operation) {
        .with_capacity => {
            const result_ty = self.checked.exprType(call_expr).?;
            try self.w.writeAll("(blk: { const __pool_init = ");
            try self.emitTy(self.checked.pool_intrinsic_calls.get(call_expr).?.pool_ty);
            try self.w.writeAll(".init(aethel_gpa, @intCast(");
            try self.emitExpr(args[0].value);
            try self.w.writeAll(")); break :blk if (__pool_init) |__pool| ");
            try self.emitTy(result_ty);
            try self.w.writeAll("{ .Ok = __pool } else |__pool_err| ");
            try self.emitTy(result_ty);
            try self.w.writeAll("{ .Err = switch (__pool_err) { error.OutOfMemory => .OutOfMemory, error.CapacityTooLarge => .CapacityTooLarge, error.BrandExhausted => .BrandExhausted } }; })");
        },
        .spawn => {
            try self.w.writeAll("(blk: { const __spawn = ");
            try self.emitExpr(receiver.?);
            try self.w.writeAll(".spawn(");
            try self.emitExpr(args[recv_offset].value);
            try self.w.writeAll("); break :blk if (__spawn) |__id| ");
            try self.emitTy(self.checked.exprType(call_expr).?);
            try self.w.writeAll("{ .Ok = __id } else |_| ");
            try self.emitTy(self.checked.exprType(call_expr).?);
            try self.w.writeAll("{ .Err = ");
            const result_ty = self.checked.exprType(call_expr).?;
            if (result_ty.* == .result and result_ty.result.err.* == .adt) {
                try self.w.writeAll(".StoreFull");
            } else {
                try self.w.writeAll("{}");
            }
            try self.w.writeAll(" }; })");
        },
        .despawn, .contains => {
            try self.emitExpr(receiver.?);
            try self.w.writeAll(if (operation == .despawn) ".despawn(" else ".contains(");
            try self.emitExpr(args[recv_offset].value);
            try self.w.writeByte(')');
        },
        .get => {
            try self.emitExpr(receiver.?);
            try self.w.writeAll(".get(");
            try self.emitExpr(args[recv_offset].value);
            try self.w.writeByte(')');
        },
        .len => {
            try self.w.writeAll("@as(u64, @intCast(");
            try self.emitExpr(receiver.?);
            try self.w.writeAll(".len))");
        },
        .ids => {
            try self.w.writeAll(".ids()");
        },
        .as_collection => {
            try self.w.writeAll(".asCollection()");
        },
    }
}


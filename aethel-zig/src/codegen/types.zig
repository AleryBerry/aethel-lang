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
const isPointerType = Emitter.isPointerType;
const isVoidTy = Emitter.isVoidTy;
const isSimdCmpOp = Emitter.isSimdCmpOp;

fn emitContainerDictionary(self: *Emitter, name: []const u8, key: *const sema.Ty) Io.Writer.Error!void {
    for (self.checked.container_dictionaries) |dictionary| {
        if (std.mem.eql(u8, dictionary.name, name) and dictionary.key.eql(key.*)) {
            try self.w.writeAll(", ");
            return self.emitWitnessExpr(dictionary.witness);
        }
    }
    unreachable; // Container dictionary annotations are resolved before code generation.
}

pub fn emitTy(self: *Emitter, ty: *const sema.Ty) Io.Writer.Error!void {
    switch (ty.*) {
        .int => |it| try self.w.print("{c}{d}", .{ if (it.signed) @as(u8, 'i') else @as(u8, 'u'), it.bits }),
        .int_range => |ir| try self.w.print("{c}{d}", .{
            if (ir.synthesized.signed) @as(u8, 'i') else @as(u8, 'u'),
            ir.synthesized.bits,
        }),
        .f32 => try self.w.writeAll("f32"),
        .f64 => try self.w.writeAll("f64"),
        .bool => try self.w.writeAll("bool"),
        .string => try self.w.writeAll("[]const u8"),
        .unit, .err => try self.w.writeAll("void"),
        .record => |ridx| {
            if (ridx < self.checked.records.len) {
                try self.emitIdent(self.checked.records[ridx].name);
            } else {
                try self.w.writeAll("void");
            }
        },
        .adt => |aidx| {
            if (aidx < self.checked.adts.len) {
                try self.emitIdent(self.checked.adts[aidx].name);
            } else {
                try self.w.writeAll("void");
            }
        },
        .opaque_ty => try self.w.writeAll("?*anyopaque"),
        .slice => |sl| {
            if (sl.mutable) {
                try self.w.writeAll("[]");
            } else {
                try self.w.writeAll("[]const ");
            }
            try self.emitTy(sl.elem);
        },
        .collection => |c| {
            if (c.elem_record) |ridx| {
                if (ridx < self.checked.records.len) {
                    const rec = &self.checked.records[ridx];
                    switch (recordBackingKind(rec)) {
                        .soa => {
                            try self.w.print("__AethelSoA_{s}", .{rec.name});
                            return;
                        },
                        .aosoa => |w| {
                            try self.w.print("__AethelAoSoA_{d}_{s}", .{ w, rec.name });
                            return;
                        },
                        .aos_slice => {},
                    }
                }
            }
            try self.w.writeAll("[]");
            try self.emitTy(c.elem_ty);
        },
        .vec => |v| {
            if (v.elem_record) |ridx| {
                if (ridx < self.checked.records.len) {
                    const rec = &self.checked.records[ridx];
                    switch (recordBackingKind(rec)) {
                        .soa => {
                            try self.w.print("__AethelDynSoA_{s}", .{rec.name});
                            return;
                        },
                        .aosoa => |w| {
                            try self.w.print("__AethelDynAoSoA_{d}_{s}", .{ w, rec.name });
                            return;
                        },
                        .aos_slice => {},
                    }
                }
            }
            try self.w.writeAll("AethelVec(");
            try self.emitTy(v.elem_ty);
            try self.w.writeByte(')');
        },
        .pool => |p| {
            try self.w.writeAll("AethelPool.Pool(");
            try self.emitTy(p.elem_ty);
            try self.w.writeByte(')');
        },
        .map => |m| {
            try self.w.writeAll(if (m.key_dictionary.len == 0) "AethelMap(" else "AethelMapWith(");
            try self.emitTy(m.key_ty);
            try self.w.writeAll(", ");
            try self.emitTy(m.val_ty);
            if (m.key_dictionary.len != 0) try emitContainerDictionary(self, m.key_dictionary, m.key_ty);
            try self.w.writeByte(')');
        },
        .set => |s| {
            try self.w.writeAll(if (s.key_dictionary.len == 0) "AethelSet(" else "AethelSetWith(");
            try self.emitTy(s.elem_ty);
            if (s.key_dictionary.len != 0) try emitContainerDictionary(self, s.key_dictionary, s.elem_ty);
            try self.w.writeByte(')');
        },
        .deque => |d| {
            try self.w.writeAll("AethelDeque(");
            try self.emitTy(d.elem_ty);
            try self.w.writeByte(')');
        },
        .view => |v| {
            if (v.target.* == .collection or v.target.* == .slice) {
                try self.emitTy(v.target);
            } else if (v.target.* == .opaque_ty) {
                if (v.mode == .exclusive) {
                    try self.w.writeAll("?*anyopaque");
                } else {
                    try self.w.writeAll("?*const anyopaque");
                }
            } else {
                if (v.mode == .exclusive) {
                    try self.w.writeByte('*');
                } else {
                    try self.w.writeAll("*const ");
                }
                try self.emitTy(v.target);
            }
        },
        .path_borrow => |pb| {
            if (pb.base.* == .collection or pb.base.* == .slice) {
                try self.emitTy(pb.base);
            } else if (pb.mode != null and pb.mode.? == .shared) {
                try self.w.writeAll("*const ");
                try self.emitTy(pb.base);
            } else {
                try self.w.writeByte('*');
                try self.emitTy(pb.base);
            }
        },
        .tuple => |elems| {
            if (elems.len == 0) {
                try self.w.writeAll("void");
            } else {
                try self.w.writeAll("struct { ");
                for (elems, 0..) |el, i| {
                    if (i > 0) try self.w.writeAll(", ");
                    try self.emitTy(el);
                }
                try self.w.writeAll(" }");
            }
        },
        .option => |inner| {
            if (isOptionalIdentity(ty)) {
                try self.w.writeAll("AethelPool.OptionalIdentity(");
                try self.emitTy(inner.hkt_app.arg);
                try self.w.writeByte(')');
                return;
            }
            try self.w.writeByte('?');
            try self.emitTy(inner);
        },
        .result => |res| {
            try self.w.writeAll("AethelResult(");
            try self.emitTy(res.ok);
            try self.w.writeAll(", ");
            try self.emitTy(res.err);
            try self.w.writeByte(')');
        },
        .fn_ty => |ft| {
            try self.w.writeAll("*const fn (");
            for (ft.params, 0..) |p, i| {
                if (i > 0) try self.w.writeAll(", ");
                try self.emitTy(p);
            }
            try self.w.writeAll(") ");
            try self.emitTy(ft.ret);
        },
        .type_var => |tv| try self.w.print("__T_{s}", .{tv}),
        .applied => |ap| {
            const base_name = switch (ap.kind) {
                .record => self.checked.records[ap.decl_idx].name,
                .adt => self.checked.adts[ap.decl_idx].name,
                .opaque_ty => "Opaque",
            };
            try self.emitIdent(base_name);
            if (ap.args.len > 0) {
                try self.w.writeByte('(');
                for (ap.args, 0..) |a, ai| {
                    if (ai > 0) try self.w.writeAll(", ");
                    try self.emitTy(a);
                }
                try self.w.writeByte(')');
            }
        },
        .hkt_app => |ha| {
            if (std.mem.eql(u8, ha.ctor, "AethelIdentity")) {
                try self.w.writeAll("AethelPool.Identity(");
            } else {
                try self.w.print("__F_{s}(", .{ha.ctor});
            }
            try self.emitTy(ha.arg);
            try self.w.writeByte(')');
        },
    }
}


pub fn emitAstType(self: *Emitter, ty_ast: *const ast.TypeExpr) Io.Writer.Error!void {
    switch (ty_ast.*) {
        .primitive => |p| switch (p.prim) {
            .unsigned => |bits| try self.w.print("u{d}", .{bits}),
            .signed => |bits| try self.w.print("i{d}", .{bits}),
            .f32 => try self.w.writeAll("f32"),
            .f64 => try self.w.writeAll("f64"),
            .bool => try self.w.writeAll("bool"),
        },
        .named => |n| {
            if (n.path.len > 0) {
                const head = self.sourceOf(n.path[n.path.len - 1]);
                if (std.mem.eql(u8, head, "String")) {
                    try self.w.writeAll("[]const u8");
                } else if (std.mem.eql(u8, head, "Option") and n.args.len > 0) {
                    try self.w.writeByte('?');
                    try self.emitAstType(n.args[0]);
                } else if (std.mem.eql(u8, head, "Result") and n.args.len >= 2) {
                    try self.w.writeAll("AethelResult(");
                    try self.emitAstType(n.args[0]);
                    try self.w.writeAll(", ");
                    try self.emitAstType(n.args[1]);
                    try self.w.writeByte(')');
                } else {
                    try self.emitIdent(head);
                }
            } else {
                try self.w.writeAll("void");
            }
        },
        .type_var => |tv| try self.w.print("__T_{s}", .{self.sourceOf(tv.name)}),
        .slice => |sl| {
            try self.w.writeAll(if (sl.mutable) "[]" else "[]const ");
            try self.emitAstType(sl.elem);
        },
        .tuple => |tp| {
            if (tp.elems.len == 0) {
                try self.w.writeAll("void");
            } else {
                try self.w.writeAll("struct { ");
                for (tp.elems, 0..) |el, i| {
                    if (i > 0) try self.w.writeAll(", ");
                    try self.emitAstType(el);
                }
                try self.w.writeAll(" }");
            }
        },
        else => try self.w.writeAll("void"),
    }
}


pub fn isPureEnumADT(adt: *const sema.CheckedADT) bool {
    for (adt.variants) |v| {
        if (v.field_types.len > 0) return false;
    }
    return true;
}


pub fn isCompactPackedADT(adt: *const sema.CheckedADT) bool {
    if (isPureEnumADT(adt)) return false;
    if (adt.adt_layout.tag_bits == 0 or adt.adt_layout.max_payload_bits == 0) return false;
    if (adt.adt_layout.total_bits > 8) return false;
    for (adt.variants) |v| {
        if (v.field_types.len > 1) return false;
        if (v.field_types.len == 1) {
            const ft = v.field_types[0];
            if (ft.* != .bool and ft.isInteger() == null) return false;
        }
    }
    return true;
}


pub fn isFieldPacked(rec: *const sema.CheckedRecord, fidx: usize) bool {
    if (rec.is_flat_c or fidx >= rec.record_layout.fields.len) return false;
    return rec.record_layout.fields[fidx].bit_offset != null;
}


pub fn recordHasPackedFields(rec: *const sema.CheckedRecord) bool {
    if (rec.is_flat_c) return false;
    for (rec.record_layout.fields) |fp| {
        if (fp.bit_offset != null) return true;
    }
    return false;
}


pub fn recordPackRegion(rec: *const sema.CheckedRecord) ?sema.PackRegion {
    return sema.computePackRegion(rec);
}


pub fn recordBackingKind(rec: *const sema.CheckedRecord) BackingKind {
    if (rec.fields.len == 0 or recordHasPackedFields(rec)) return .aos_slice;
    if (rec.collection_layout) |cl| {
        return switch (cl) {
            .soa => .soa,
            .aosoa => |w| .{ .aosoa = w },
            else => .aos_slice,
        };
    }
    return .aos_slice;
}


pub fn tyBackingKind(self: *const Emitter, ty: ?*const sema.Ty) ?struct { ridx: usize, kind: BackingKind } {
    const t = ty orelse return null;
    const inner: *const sema.Ty = switch (t.*) {
        .view => |v| v.target,
        .path_borrow => |pb| pb.base,
        else => t,
    };
    const ridx = switch (inner.*) {
        .collection => |c| c.elem_record,
        .vec => |v| v.elem_record,
        else => null,
    } orelse return null;
    if (ridx >= self.checked.records.len) return null;
    const bk = recordBackingKind(&self.checked.records[ridx]);
    if (bk == .aos_slice) return null;
    return .{ .ridx = ridx, .kind = bk };
}


pub fn emitBackingHelpers(self: *Emitter, rec: *const sema.CheckedRecord) Io.Writer.Error!void {
    switch (recordBackingKind(rec)) {
        .aos_slice => {},
        .soa => {
            try self.w.print("const __AethelSoA_{s} = struct {{\n", .{rec.name});
            try self.w.writeAll("    len: usize,\n");
            for (rec.fields) |f| {
                try self.w.writeAll("    ");
                try self.emitIdent(f.name);
                try self.w.writeAll(": []");
                try self.emitTy(f.ty);
                try self.w.writeAll(",\n");
            }
            try self.w.writeAll("    pub inline fn slice(self: @This(), lo: usize, hi: usize) @This() {\n");
            try self.w.writeAll("        return .{ .len = hi - lo");
            for (rec.fields) |f| {
                try self.w.writeAll(", .");
                try self.emitIdent(f.name);
                try self.w.writeAll(" = self.");
                try self.emitIdent(f.name);
                try self.w.writeAll("[lo..hi]");
            }
            try self.w.writeAll(" };\n    }\n");
            try self.w.writeAll("    pub inline fn get(self: @This(), idx: usize) ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(" {\n        return .{ ");
            for (rec.fields, 0..) |f, fi| {
                if (fi > 0) try self.w.writeAll(", ");
                try self.w.writeByte('.');
                try self.emitIdent(f.name);
                try self.w.writeAll(" = self.");
                try self.emitIdent(f.name);
                try self.w.writeAll("[idx]");
            }
            try self.w.writeAll(" };\n    }\n");
            try self.w.writeAll("    pub inline fn set(self: @This(), idx: usize, v: ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(") void {\n");
            for (rec.fields) |f| {
                try self.w.writeAll("        self.");
                try self.emitIdent(f.name);
                try self.w.writeAll("[idx] = v.");
                try self.emitIdent(f.name);
                try self.w.writeAll(";\n");
            }
            try self.w.writeAll("    }\n};\n");
            try self.w.print("const __AethelDynSoA_{s} = struct {{\n", .{rec.name});
            try self.w.writeAll("    len: usize = 0,\n    cap: usize = 0,\n");
            for (rec.fields) |f| {
                try self.w.writeAll("    ");
                try self.emitIdent(f.name);
                try self.w.writeAll(": ?[*]align(64) ");
                try self.emitTy(f.ty);
                try self.w.writeAll(" = null,\n");
            }
            try self.w.writeAll("    pub fn new() @This() { return .{}; }\n");
            try self.w.writeAll("    pub fn withCapacity(req_cap: u64) @This() {\n        var self = @This(){};\n        if (req_cap > 0) self.ensureExactCap(@intCast(req_cap));\n        return self;\n    }\n");
            try self.w.writeAll("    pub fn fromSlice(src: []const ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(") @This() {\n        var self = @This(){};\n        if (src.len > 0) {\n            self.ensureExactCap(src.len);\n            for (src, 0..) |item, k| self.set(k, item);\n            self.len = src.len;\n        }\n        return self;\n    }\n");
            try self.w.writeAll("    fn allocExactCap(self: *@This(), new_cap: usize) void {\n");
            for (rec.fields, 0..) |f, fi| {
                try self.w.print("        const __nf_{d} = aethel_gpa.alignedAlloc(", .{fi});
                try self.emitTy(f.ty);
                try self.w.writeAll(", .@\"64\", new_cap) catch @panic(\"aethel: out of memory\");\n");
                try self.w.writeAll("        if (self.");
                try self.emitIdent(f.name);
                try self.w.print(") |op| {{ if (self.len > 0) @memcpy(__nf_{d}[0..self.len], op[0..self.len]); if (self.cap > 0) aethel_gpa.free(op[0..self.cap]); }}\n", .{fi});
                try self.w.writeAll("        self.");
                try self.emitIdent(f.name);
                try self.w.print(" = __nf_{d}.ptr;\n", .{fi});
            }
            try self.w.writeAll("        self.cap = new_cap;\n    }\n");
            try self.w.writeAll("    fn ensureExactCap(self: *@This(), exact_cap: usize) void {\n        if (exact_cap <= self.cap) return;\n        self.allocExactCap(exact_cap);\n    }\n");
            try self.w.writeAll("    fn ensureCap(self: *@This(), min_cap: usize) void {\n");
            try self.w.writeAll("        if (min_cap <= self.cap) return;\n");
            try self.w.writeAll("        var new_cap: usize = if (self.cap == 0) 8 else self.cap * 2;\n");
            try self.w.writeAll("        while (new_cap < min_cap) new_cap *= 2;\n");
            try self.w.writeAll("        self.allocExactCap(new_cap);\n    }\n");
            try self.w.writeAll("    pub fn reserve(self: *@This(), additional: u64) void { self.ensureCap(self.len + @as(usize, @intCast(additional))); }\n");
            try self.w.writeAll("    pub fn push(self: *@This(), v: ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(") void {\n        if (self.len == self.cap) self.ensureCap(self.len + 1);\n        self.set(self.len, v);\n        self.len += 1;\n    }\n");
            try self.w.writeAll("    pub fn pop(self: *@This()) ?");
            try self.emitIdent(rec.name);
            try self.w.writeAll(" {\n        if (self.len == 0) return null;\n        self.len -= 1;\n        return self.get(self.len);\n    }\n");
            try self.w.writeAll("    pub inline fn get(self: @This(), idx: usize) ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(" {\n        return .{ ");
            for (rec.fields, 0..) |f, fi| {
                if (fi > 0) try self.w.writeAll(", ");
                try self.w.writeByte('.');
                try self.emitIdent(f.name);
                try self.w.writeAll(" = self.");
                try self.emitIdent(f.name);
                try self.w.writeAll(".?[idx]");
            }
            try self.w.writeAll(" };\n    }\n");
            try self.w.writeAll("    pub fn getOpt(self: @This(), idx: u64) ?");
            try self.emitIdent(rec.name);
            try self.w.writeAll(" {\n        const i: usize = @intCast(idx);\n        if (i >= self.len) return null;\n        return self.get(i);\n    }\n");
            try self.w.writeAll("    pub inline fn set(self: @This(), idx: usize, v: ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(") void {\n");
            for (rec.fields) |f| {
                try self.w.writeAll("        self.");
                try self.emitIdent(f.name);
                try self.w.writeAll(".?[idx] = v.");
                try self.emitIdent(f.name);
                try self.w.writeAll(";\n");
            }
            try self.w.writeAll("    }\n");
            try self.w.writeAll("    pub fn setChecked(self: *@This(), idx: u64, v: ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(") bool {\n        const i: usize = @intCast(idx);\n        if (i >= self.len) return false;\n        self.set(i, v);\n        return true;\n    }\n");
            try self.w.writeAll("    pub fn swapRemove(self: *@This(), idx: u64) ?");
            try self.emitIdent(rec.name);
            try self.w.writeAll(" {\n        const i: usize = @intCast(idx);\n        if (i >= self.len) return null;\n        const removed = self.get(i);\n        self.len -= 1;\n        if (i != self.len) self.set(i, self.get(self.len));\n        return removed;\n    }\n");
            try self.w.writeAll("    pub fn clear(self: *@This()) void { self.len = 0; }\n");
            try self.w.print("    pub inline fn asView(self: @This()) __AethelSoA_{s} {{\n        return .{{ .len = self.len", .{rec.name});
            for (rec.fields) |f| {
                try self.w.writeAll(", .");
                try self.emitIdent(f.name);
                try self.w.writeAll(" = if (self.");
                try self.emitIdent(f.name);
                try self.w.writeAll(") |p| p[0..self.len] else &.{}");
            }
            try self.w.writeAll(" };\n    }\n");
            try self.w.print("    pub inline fn mutView(self: *@This()) __AethelSoA_{s} {{\n        return self.asView();\n    }}\n", .{rec.name});
            try self.w.print("    pub inline fn slice(self: @This(), lo: usize, hi: usize) __AethelSoA_{s} {{\n        return self.asView().slice(lo, hi);\n    }}\n", .{rec.name});
            try self.w.writeAll("    pub fn deinit(self: @This()) void {\n        if (self.cap > 0) {\n");
            for (rec.fields) |f| {
                try self.w.writeAll("            if (self.");
                try self.emitIdent(f.name);
                try self.w.writeAll(") |p| aethel_gpa.free(p[0..self.cap]);\n");
            }
            try self.w.writeAll("        }\n    }\n};\n");
        },
        .aosoa => |w| {
            var all_c_abi = true;
            for (rec.fields) |f| {
                const ok = switch (f.ty.*) {
                    .int => |it| it.bits >= 8 and std.math.isPowerOfTwo(it.bits),
                    .int_range => |ir| ir.synthesized.bits >= 8 and std.math.isPowerOfTwo(ir.synthesized.bits),
                    .f32, .f64 => true,
                    .record => true,
                    else => false,
                };
                if (!ok) {
                    all_c_abi = false;
                    break;
                }
            }
            try self.w.print("const __AethelTile_{d}_{s} = {s} {{\n", .{
                w,
                rec.name,
                if (all_c_abi) "extern struct" else "struct",
            });
            for (rec.fields, 0..) |f, fi| {
                try self.w.writeAll("    ");
                try self.emitIdent(f.name);
                try self.w.print(": [{d}]", .{w});
                try self.emitTy(f.ty);
                try self.w.writeAll(if (fi == 0) " align(64),\n" else ",\n");
            }
            try self.w.writeAll("};\n");
            try self.w.print("const __AethelAoSoA_{d}_{s} = struct {{\n", .{ w, rec.name });
            try self.w.print("    tiles: []__AethelTile_{d}_{s},\n", .{ w, rec.name });
            try self.w.writeAll("    base_elem: usize = 0,\n");
            try self.w.writeAll("    len: usize,\n");
            try self.w.writeAll("    pub inline fn slice(self: @This(), lo: usize, hi: usize) @This() {\n");
            try self.w.writeAll("        return .{ .tiles = self.tiles, .base_elem = self.base_elem + lo, .len = hi - lo };\n    }\n");
            try self.w.writeAll("    pub inline fn get(self: @This(), idx: usize) ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(" {\n        const __a = self.base_elem + idx;\n");
            try self.w.print("        const __t = &self.tiles[__a / {d}];\n", .{w});
            try self.w.print("        const __l = __a % {d};\n", .{w});
            try self.w.writeAll("        return .{ ");
            for (rec.fields, 0..) |f, fi| {
                if (fi > 0) try self.w.writeAll(", ");
                try self.w.writeByte('.');
                try self.emitIdent(f.name);
                try self.w.writeAll(" = __t.");
                try self.emitIdent(f.name);
                try self.w.writeAll("[__l]");
            }
            try self.w.writeAll(" };\n    }\n");
            try self.w.writeAll("    pub inline fn set(self: @This(), idx: usize, v: ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(") void {\n        const __a = self.base_elem + idx;\n");
            try self.w.print("        const __t = &self.tiles[__a / {d}];\n", .{w});
            try self.w.print("        const __l = __a % {d};\n", .{w});
            for (rec.fields) |f| {
                try self.w.writeAll("        __t.");
                try self.emitIdent(f.name);
                try self.w.writeAll("[__l] = v.");
                try self.emitIdent(f.name);
                try self.w.writeAll(";\n");
            }
            try self.w.writeAll("    }\n};\n");
            try self.w.print("const __AethelDynAoSoA_{d}_{s} = struct {{\n", .{ w, rec.name });
            try self.w.print("    tiles: ?[*]__AethelTile_{d}_{s} = null,\n", .{ w, rec.name });
            try self.w.writeAll("    len: usize = 0,\n    tile_cap: usize = 0,\n");
            try self.w.writeAll("    pub fn new() @This() { return .{}; }\n");
            try self.w.writeAll("    pub fn withCapacity(req_cap: u64) @This() {\n        var self = @This(){};\n");
            try self.w.print("        if (req_cap > 0) self.ensureExactTileCap((@as(usize, @intCast(req_cap)) + {d}) / {d});\n        return self;\n    }}\n", .{ w - 1, w });
            try self.w.writeAll("    pub fn fromSlice(src: []const ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(") @This() {\n        var self = @This(){};\n        if (src.len > 0) {\n");
            try self.w.print("            self.ensureExactTileCap((src.len + {d}) / {d});\n", .{ w - 1, w });
            try self.w.writeAll("            for (src, 0..) |item, k| self.set(k, item);\n            self.len = src.len;\n        }\n        return self;\n    }\n");
            try self.w.writeAll("    fn allocExactTileCap(self: *@This(), new_tc: usize) void {\n");
            try self.w.print("        const new_mem = aethel_gpa.alloc(__AethelTile_{d}_{s}, new_tc) catch @panic(\"aethel: out of memory\");\n", .{ w, rec.name });
            try self.w.writeAll("        if (self.tiles) |old_t| {\n            if (self.tile_cap > 0) {\n                @memcpy(new_mem[0..self.tile_cap], old_t[0..self.tile_cap]);\n                aethel_gpa.free(old_t[0..self.tile_cap]);\n            }\n        }\n");
            try self.w.writeAll("        self.tiles = new_mem.ptr;\n        self.tile_cap = new_tc;\n    }\n");
            try self.w.writeAll("    fn ensureExactTileCap(self: *@This(), exact_tc: usize) void {\n");
            try self.w.writeAll("        if (exact_tc <= self.tile_cap) return;\n");
            try self.w.writeAll("        self.allocExactTileCap(exact_tc);\n    }\n");
            try self.w.writeAll("    fn ensureTileCap(self: *@This(), min_tcap: usize) void {\n");
            try self.w.writeAll("        if (min_tcap <= self.tile_cap) return;\n");
            try self.w.writeAll("        var new_tc: usize = if (self.tile_cap == 0) 1 else self.tile_cap * 2;\n");
            try self.w.writeAll("        while (new_tc < min_tcap) new_tc *= 2;\n");
            try self.w.writeAll("        self.allocExactTileCap(new_tc);\n    }\n");
            try self.w.print("    pub fn reserve(self: *@This(), additional: u64) void {{\n        const need_elems = self.len + @as(usize, @intCast(additional));\n        if (need_elems > 0) self.ensureTileCap((need_elems + {d}) / {d});\n    }}\n", .{ w - 1, w });
            try self.w.writeAll("    pub fn push(self: *@This(), v: ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(") void {\n");
            try self.w.print("        const need_tc = (self.len + 1 + {d}) / {d};\n", .{ w - 1, w });
            try self.w.writeAll("        if (need_tc > self.tile_cap) self.ensureTileCap(need_tc);\n");
            try self.w.writeAll("        self.set(self.len, v);\n        self.len += 1;\n    }\n");
            try self.w.writeAll("    pub fn pop(self: *@This()) ?");
            try self.emitIdent(rec.name);
            try self.w.writeAll(" {\n        if (self.len == 0) return null;\n        self.len -= 1;\n        return self.get(self.len);\n    }\n");
            try self.w.writeAll("    pub inline fn get(self: @This(), idx: usize) ");
            try self.emitIdent(rec.name);
            try self.w.print(" {{\n        const __t = &self.tiles.?[idx / {d}];\n        const __l = idx % {d};\n        return .{{ ", .{ w, w });
            for (rec.fields, 0..) |f, fi| {
                if (fi > 0) try self.w.writeAll(", ");
                try self.w.writeByte('.');
                try self.emitIdent(f.name);
                try self.w.writeAll(" = __t.");
                try self.emitIdent(f.name);
                try self.w.writeAll("[__l]");
            }
            try self.w.writeAll(" };\n    }\n");
            try self.w.writeAll("    pub fn getOpt(self: @This(), idx: u64) ?");
            try self.emitIdent(rec.name);
            try self.w.writeAll(" {\n        const i: usize = @intCast(idx);\n        if (i >= self.len) return null;\n        return self.get(i);\n    }\n");
            try self.w.writeAll("    pub inline fn set(self: @This(), idx: usize, v: ");
            try self.emitIdent(rec.name);
            try self.w.print(") void {{\n        const __t = &self.tiles.?[idx / {d}];\n        const __l = idx % {d};\n", .{ w, w });
            for (rec.fields) |f| {
                try self.w.writeAll("        __t.");
                try self.emitIdent(f.name);
                try self.w.writeAll("[__l] = v.");
                try self.emitIdent(f.name);
                try self.w.writeAll(";\n");
            }
            try self.w.writeAll("    }\n");
            try self.w.writeAll("    pub fn setChecked(self: *@This(), idx: u64, v: ");
            try self.emitIdent(rec.name);
            try self.w.writeAll(") bool {\n        const i: usize = @intCast(idx);\n        if (i >= self.len) return false;\n        self.set(i, v);\n        return true;\n    }\n");
            try self.w.writeAll("    pub fn swapRemove(self: *@This(), idx: u64) ?");
            try self.emitIdent(rec.name);
            try self.w.writeAll(" {\n        const i: usize = @intCast(idx);\n        if (i >= self.len) return null;\n        const removed = self.get(i);\n        self.len -= 1;\n        if (i != self.len) self.set(i, self.get(self.len));\n        return removed;\n    }\n");
            try self.w.writeAll("    pub fn clear(self: *@This()) void { self.len = 0; }\n");
            try self.w.print("    pub inline fn asView(self: @This()) __AethelAoSoA_{d}_{s} {{\n        return .{{ .tiles = if (self.tiles) |t| t[0..self.tile_cap] else &.{{}}, .base_elem = 0, .len = self.len }};\n    }}\n", .{ w, rec.name });
            try self.w.print("    pub inline fn mutView(self: *@This()) __AethelAoSoA_{d}_{s} {{\n        return self.asView();\n    }}\n", .{ w, rec.name });
            try self.w.print("    pub inline fn slice(self: @This(), lo: usize, hi: usize) __AethelAoSoA_{d}_{s} {{\n        return self.asView().slice(lo, hi);\n    }}\n", .{ w, rec.name });
            try self.w.writeAll("    pub fn deinit(self: @This()) void {\n        if (self.tile_cap > 0) {\n            if (self.tiles) |t| aethel_gpa.free(t[0..self.tile_cap]);\n        }\n    }\n};\n");
        },
    }
}


pub fn emitTypeDecl(self: *Emitter, decl: *const ast.Decl) Io.Writer.Error!void {
    const td = decl.kind.type_decl;
    const name = self.checked.declCanonicalName(decl.span.start) orelse self.sourceOf(td.name);
    switch (td.body) {
        .record => {
            if (self.findCheckedRecordIndex(name)) |ridx| {
                const rec = self.checked.records[ridx];
                if (td.type_params.len > 0) {
                    try self.w.writeAll("fn ");
                    try self.emitIdent(name);
                    try self.w.writeByte('(');
                    for (td.type_params, 0..) |tp, ti| {
                        if (ti > 0) try self.w.writeAll(", ");
                        try self.w.print("comptime __T_{s}: type", .{self.sourceOf(tp)});
                    }
                    try self.w.writeAll(") type {\n    return struct {\n");
                    for (rec.fields) |f| {
                        try self.w.writeAll("        ");
                        try self.emitIdent(f.name);
                        try self.w.writeAll(": ");
                        try self.emitTy(f.ty);
                        try self.w.writeAll(",\n");
                    }
                    try self.w.writeAll("    };\n}\n");
                    return;
                }
                try self.w.print("// Aethel verified layout: size={d} align={d} conflicts={d}{s}\n", .{
                    rec.record_layout.size,
                    rec.record_layout.alignment,
                    rec.conflicts.len,
                    if (rec.is_flat_c) " (flat C-ABI)" else "",
                });
                const pack_reg = recordPackRegion(&rec);
                const is_lifted_extern = (rec.rust_lift_strategy != null);
                const use_extern_struct = rec.is_flat_c or is_lifted_extern;
                var can_assert_size = (pack_reg != null) or use_extern_struct;
                for (rec.fields) |f| {
                    switch (f.ty.*) {
                        .int, .int_range, .f32, .f64, .bool => {},
                        .record => |inner_ri| {
                            const inner = &self.checked.records[inner_ri];
                            if (!inner.is_flat_c and inner.rust_lift_strategy == null) can_assert_size = false;
                        },
                        else => can_assert_size = false,
                    }
                }

                // Order physical fields by layout byte_offset ascending unless @layout(flat).
                const order: []usize = self.alloc.alloc(usize, rec.fields.len) catch &.{};
                if (order.len == rec.fields.len) {
                    for (order, 0..) |*slot, i| slot.* = i;
                    if (!rec.is_flat_c) {
                        var a: usize = 0;
                        while (a < order.len) : (a += 1) {
                            var b: usize = a + 1;
                            while (b < order.len) : (b += 1) {
                                const fa = rec.record_layout.fields[order[a]];
                                const fb = rec.record_layout.fields[order[b]];
                                const swap = if (fb.byte_offset != fa.byte_offset)
                                    fb.byte_offset < fa.byte_offset
                                else
                                    (fb.bit_offset orelse 0) < (fa.bit_offset orelse 0);
                                if (swap) {
                                    const tmp = order[a];
                                    order[a] = order[b];
                                    order[b] = tmp;
                                }
                            }
                        }
                    }
                }

                try self.w.writeAll("const ");
                try self.emitIdent(name);
                try self.w.writeAll(if (use_extern_struct) " = extern struct {\n" else " = struct {\n");
                self.indent += 1;
                const iter_len = if (order.len == rec.fields.len) order.len else rec.fields.len;
                for (0..iter_len) |oi| {
                    const fi = if (order.len == rec.fields.len) order[oi] else oi;
                    if (isFieldPacked(&rec, fi)) continue;
                    const f = rec.fields[fi];
                    try self.writeIndent();
                    try self.emitIdent(f.name);
                    try self.w.writeAll(": ");
                    try self.emitTy(f.ty);
                    try self.w.writeAll(",\n");
                }
                if (pack_reg) |reg| {
                    try self.writeIndent();
                    try self.w.print("__aethel_pack: [{d}]u8 = std.mem.zeroes([{d}]u8),\n", .{ reg.len, reg.len });
                    for (rec.fields, 0..) |f, fi| {
                        if (!isFieldPacked(&rec, fi)) continue;
                        const fp = rec.record_layout.fields[fi];
                        const rel_bit: usize = (fp.byte_offset - reg.base) * 8 + fp.bit_offset.?;
                        const adt_idx_opt: ?usize = switch (f.ty.*) {
                            .adt => |aidx| aidx,
                            .applied => |ap| if (ap.kind == .adt) ap.decl_idx else null,
                            else => null,
                        };
                        if (adt_idx_opt) |aidx| {
                            const adt_def = &self.checked.adts[aidx];
                            const bits = @max(@as(u16, 1), adt_def.adt_layout.total_bits);
                            const is_compact = isCompactPackedADT(adt_def);
                            try self.writeIndent();
                            try self.w.print("pub inline fn __aethel_get_{s}(self: @This()) ", .{f.name});
                            try self.emitTy(f.ty);
                            if (is_compact) {
                                try self.w.print(" {{ return @bitCast(@as(u8, aethelReadBits(u{d}, &self.__aethel_pack, {d}))); }}\n", .{ bits, rel_bit });
                            } else {
                                try self.w.print(" {{ return @enumFromInt(aethelReadBits(u{d}, &self.__aethel_pack, {d})); }}\n", .{ bits, rel_bit });
                            }
                            try self.writeIndent();
                            try self.w.print("pub inline fn __aethel_set_{s}(self: *@This(), __v: ", .{f.name});
                            try self.emitTy(f.ty);
                            if (is_compact) {
                                try self.w.print(") void {{ aethelWriteBits(u{d}, &self.__aethel_pack, {d}, @truncate(@as(u8, @bitCast(__v)))); }}\n", .{ bits, rel_bit });
                            } else {
                                try self.w.print(") void {{ aethelWriteBits(u{d}, &self.__aethel_pack, {d}, @intCast(@intFromEnum(__v))); }}\n", .{ bits, rel_bit });
                            }
                        } else {
                            try self.writeIndent();
                            try self.w.print("pub inline fn __aethel_get_{s}(self: @This()) ", .{f.name});
                            try self.emitTy(f.ty);
                            try self.w.print(" {{ return aethelReadBits(", .{});
                            try self.emitTy(f.ty);
                            try self.w.print(", &self.__aethel_pack, {d}); }}\n", .{rel_bit});
                            try self.writeIndent();
                            try self.w.print("pub inline fn __aethel_set_{s}(self: *@This(), __v: ", .{f.name});
                            try self.emitTy(f.ty);
                            try self.w.print(") void {{ aethelWriteBits(", .{});
                            try self.emitTy(f.ty);
                            try self.w.print(", &self.__aethel_pack, {d}, __v); }}\n", .{rel_bit});
                        }
                    }
                }
                self.indent -= 1;
                try self.w.writeAll("};\n");
                if (can_assert_size) {
                    try self.w.writeAll("comptime {\n");
                    try self.w.writeAll("    if (@sizeOf(");
                    try self.emitIdent(name);
                    if (use_extern_struct) {
                        try self.w.print(") != {d}) @compileError(\"flat C-ABI record size mismatch\");\n", .{rec.record_layout.size});
                    } else {
                        try self.w.print(") > {d}) @compileError(\"packed record size exceeds verified layout\");\n", .{rec.record_layout.size});
                    }
                    try self.w.writeAll("}\n");
                }
                try self.emitBackingHelpers(&rec);
            }
        },
        .variants => {
            if (self.findCheckedADTIndex(name)) |aidx| {
                const adt_def = &self.checked.adts[aidx];
                const pure_enum = isPureEnumADT(adt_def);
                const compact_packed = isCompactPackedADT(adt_def);
                try self.w.print("// Aethel compact ADT layout: tag_bits={d} max_payload_bits={d} total_bytes={d}\n", .{
                    adt_def.adt_layout.tag_bits,
                    adt_def.adt_layout.max_payload_bits,
                    adt_def.adt_layout.total_bytes,
                });
                if (compact_packed) {
                    try self.w.writeAll("const ");
                    try self.emitIdent(name);
                    try self.w.writeAll(" = packed struct(u8) {\n");
                    self.indent += 1;
                    try self.writeIndent();
                    try self.w.print("pub const Tag = enum(u{d}) {{\n", .{adt_def.adt_layout.tag_bits});
                    self.indent += 1;
                    for (adt_def.variants, 0..) |v, vi| {
                        try self.writeIndent();
                        try self.emitIdent(v.name);
                        try self.w.print(" = {d},\n", .{vi});
                    }
                    self.indent -= 1;
                    try self.writeIndent();
                    try self.w.writeAll("};\n");
                    try self.writeIndent();
                    try self.w.writeAll("tag: Tag,\n");
                    try self.writeIndent();
                    try self.w.print("payload: u{d} = 0,\n", .{adt_def.adt_layout.max_payload_bits});
                    const used_bits: u16 = @intCast(adt_def.adt_layout.tag_bits + adt_def.adt_layout.max_payload_bits);
                    if (used_bits < 8) {
                        try self.writeIndent();
                        try self.w.print("__pad: u{d} = 0,\n", .{8 - used_bits});
                    }
                    self.indent -= 1;
                    try self.w.writeAll("};\n");
                    try self.w.writeAll("comptime {\n");
                    try self.w.writeAll("    if (@sizeOf(");
                    try self.emitIdent(name);
                    try self.w.writeAll(") != 1) @compileError(\"compact ADT must occupy 1 byte\");\n");
                    try self.w.writeAll("}\n");
                } else {
                    try self.w.writeAll("const ");
                    try self.emitIdent(name);
                    if (pure_enum) {
                        try self.w.writeAll(" = enum {\n");
                    } else {
                        try self.w.writeAll(" = union(enum) {\n");
                    }
                    self.indent += 1;
                    for (adt_def.variants) |v| {
                        try self.writeIndent();
                        try self.emitIdent(v.name);
                        if (!pure_enum) {
                            try self.w.writeAll(": ");
                            if (v.field_types.len == 0) {
                                try self.w.writeAll("void");
                            } else if (v.field_types.len == 1) {
                                try self.emitTy(v.field_types[0]);
                            } else {
                                try self.w.writeAll("struct { ");
                                for (v.field_types, 0..) |ft, fi| {
                                    if (fi > 0) try self.w.writeAll(", ");
                                    try self.emitTy(ft);
                                }
                                try self.w.writeAll(" }");
                            }
                        }
                        try self.w.writeAll(",\n");
                    }
                    self.indent -= 1;
                    try self.w.writeAll("};\n");
                }
            }
        },
        .alias => |ty_ast| {
            try self.w.writeAll("const ");
            try self.emitIdent(name);
            try self.w.writeAll(" = ");
            if (self.checked.aliasType(name)) |aty| {
                if (aty.* != .err) {
                    try self.emitTy(aty);
                } else {
                    try self.emitAstType(ty_ast);
                }
            } else {
                try self.emitAstType(ty_ast);
            }
            try self.w.writeAll(";\n");
        },
        .empty => {
            try self.w.writeAll("const ");
            try self.emitIdent(name);
            try self.w.writeAll(" = ?*anyopaque;\n");
        },
    }
}


pub fn emitPackCompactPayload(
    self: *Emitter,
    val_expr: *const ast.Expr,
    ft: *const sema.Ty,
    max_pay_bits: u16,
) Io.Writer.Error!void {
    if (ft.* == .bool) {
        try self.w.print("@as(u{d}, @intFromBool(", .{max_pay_bits});
        try self.emitExpr(val_expr);
        try self.w.writeAll("))");
        return;
    }
    const it = ft.isInteger() orelse {
        try self.w.print("@as(u{d}, @intCast(", .{max_pay_bits});
        try self.emitExpr(val_expr);
        try self.w.writeAll("))");
        return;
    };
    if (it.signed) {
        try self.w.print("@as(u{d}, @as(u{d}, @bitCast(", .{ max_pay_bits, it.bits });
        try self.emitCoercedExpr(val_expr, ft);
        try self.w.writeAll(")))");
    } else if (it.bits < max_pay_bits) {
        try self.w.print("@as(u{d}, ", .{max_pay_bits});
        try self.emitCoercedExpr(val_expr, ft);
        try self.w.writeByte(')');
    } else {
        try self.emitCoercedExpr(val_expr, ft);
    }
}


pub fn emitUnpackCompactPayload(
    self: *Emitter,
    adt_id: usize,
    ft: *const sema.Ty,
    max_pay_bits: u16,
) Io.Writer.Error!void {
    if (ft.* == .bool) {
        try self.w.print("((__adt_{d}.payload & 1) != 0)", .{adt_id});
        return;
    }
    const it = ft.isInteger() orelse {
        try self.w.print("__adt_{d}.payload", .{adt_id});
        return;
    };
    if (it.signed) {
        if (it.bits < max_pay_bits) {
            try self.w.print("@as(i{d}, @bitCast(@as(u{d}, @truncate(__adt_{d}.payload))))", .{ it.bits, it.bits, adt_id });
        } else {
            try self.w.print("@as(i{d}, @bitCast(__adt_{d}.payload))", .{ it.bits, adt_id });
        }
    } else if (it.bits < max_pay_bits) {
        try self.w.print("@as(u{d}, @truncate(__adt_{d}.payload))", .{ it.bits, adt_id });
    } else {
        try self.w.print("__adt_{d}.payload", .{adt_id});
    }
}


pub fn emitADTZeroArgVariant(self: *Emitter, aidx: usize, var_name: []const u8) Io.Writer.Error!void {
    const adt_def = &self.checked.adts[aidx];
    if (isPureEnumADT(adt_def)) {
        try self.emitIdent(adt_def.name);
        try self.w.writeByte('.');
        try self.emitIdent(var_name);
    } else if (isCompactPackedADT(adt_def)) {
        try self.emitIdent(adt_def.name);
        try self.w.writeAll("{ .tag = .");
        try self.emitIdent(var_name);
        try self.w.writeAll(", .payload = 0 }");
    } else {
        try self.emitIdent(adt_def.name);
        try self.w.writeAll("{ .");
        try self.emitIdent(var_name);
        try self.w.writeAll(" = {} }");
    }
}


pub fn emitADTConstruct(self: *Emitter, aidx: usize, vidx: usize, args: []const ast.CallArg) Io.Writer.Error!void {
    const adt_def = &self.checked.adts[aidx];
    const variant = adt_def.variants[vidx];
    if (isPureEnumADT(adt_def)) {
        try self.emitIdent(adt_def.name);
        try self.w.writeByte('.');
        try self.emitIdent(variant.name);
        return;
    }
    if (isCompactPackedADT(adt_def)) {
        try self.emitIdent(adt_def.name);
        try self.w.writeAll("{ .tag = .");
        try self.emitIdent(variant.name);
        try self.w.writeAll(", .payload = ");
        if (variant.field_types.len == 1 and args.len > 0) {
            try self.emitPackCompactPayload(args[0].value, variant.field_types[0], adt_def.adt_layout.max_payload_bits);
        } else {
            try self.w.writeByte('0');
        }
        try self.w.writeAll(" }");
        return;
    }
    try self.emitIdent(adt_def.name);
    try self.w.writeAll("{ .");
    try self.emitIdent(variant.name);
    try self.w.writeAll(" = ");
    if (variant.field_types.len == 0) {
        try self.w.writeAll("{}");
    } else if (variant.field_types.len == 1) {
        if (args.len > 0) {
            try self.emitCoercedExpr(args[0].value, variant.field_types[0]);
        } else {
            try self.w.writeAll("{}");
        }
    } else {
        try self.w.writeAll(".{ ");
        for (args, 0..) |arg, ai| {
            if (ai > 0) try self.w.writeAll(", ");
            if (ai < variant.field_types.len) {
                try self.emitCoercedExpr(arg.value, variant.field_types[ai]);
            } else {
                try self.emitExpr(arg.value);
            }
        }
        try self.w.writeAll(" }");
    }
    try self.w.writeAll(" }");
}


pub fn isOptionalIdentity(maybe_ty: ?*const sema.Ty) bool {
    const ty = maybe_ty orelse return false;
    return ty.* == .option and ty.option.* == .hkt_app and
        std.mem.eql(u8, ty.option.hkt_app.ctor, "AethelIdentity");
}

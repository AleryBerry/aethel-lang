const std = @import("std");
const lexer = @import("../frontend/lexer.zig");
const ast = @import("../frontend/ast.zig");
const int_range = @import("int_range.zig");
const layout = @import("layout.zig");
const law_verifier = @import("../verify/law_verifier.zig");
const rust_lift = @import("../interop/rust_lift.zig");
const types = @import("types.zig");
const analyzer_mod = @import("analyzer.zig");
const Analyzer = analyzer_mod.Analyzer;
const Ty = types.Ty;
const IntType = types.IntType;
const IntRange = types.IntRange;
const SemaDiagnostic = types.SemaDiagnostic;
const CheckedField = types.CheckedField;
const CheckedRecord = types.CheckedRecord;
const CheckedADT = types.CheckedADT;
const CheckedADTVariant = types.CheckedADTVariant;
const CheckedCollection = types.CheckedCollection;
const CheckedFunction = types.CheckedFunction;
const CheckedTrait = types.CheckedTrait;
const CheckedTraitParam = types.CheckedTraitParam;
const CheckedTraitMethod = types.CheckedTraitMethod;
const CheckedTraitLaw = types.CheckedTraitLaw;
const CheckedInstance = types.CheckedInstance;
const CheckedInstanceMethod = types.CheckedInstanceMethod;
const CheckedLaw = types.CheckedLaw;
const CheckedLawClause = types.CheckedLawClause;
const CheckedModule = types.CheckedModule;
const ResolvedConstraint = types.ResolvedConstraint;
const ResolvedWitness = types.ResolvedWitness;
const CallTraitResolution = types.CallTraitResolution;
const ForeignContract = types.ForeignContract;
const FieldAccessEffect = types.FieldAccessEffect;
const BorrowPerm = types.BorrowPerm;
const PermTraceOp = types.PermTraceOp;
const AffineForm = types.AffineForm;
const SymbolicSlice = types.SymbolicSlice;
const AccessIndex = types.AccessIndex;
const OrderFact = types.OrderFact;
const DisjointCertEmit = types.DisjointCertEmit;
const ForkAccessEmit = types.ForkAccessEmit;
const ForkTaskEmit = types.ForkTaskEmit;
const ForkCertEmit = types.ForkCertEmit;
const StdIntrinsicKind = types.StdIntrinsicKind;
const StdIntrinsicCall = types.StdIntrinsicCall;
const LawVerdict = types.LawVerdict;
const ParamFieldEffect = analyzer_mod.ParamFieldEffect;
const CallLink = analyzer_mod.CallLink;
const FnSig = analyzer_mod.FnSig;
const TraitMethodDef = analyzer_mod.TraitMethodDef;
const TraitLawDef = analyzer_mod.TraitLawDef;
const TraitDef = analyzer_mod.TraitDef;
const InstanceDef = analyzer_mod.InstanceDef;
const ConstEntry = analyzer_mod.ConstEntry;
const OpaqueDef = analyzer_mod.OpaqueDef;
const TypeAliasEntry = analyzer_mod.TypeAliasEntry;
const ModuleAliasImport = analyzer_mod.ModuleAliasImport;
const MemberImport = analyzer_mod.MemberImport;
const Binding = analyzer_mod.Binding;
const ActiveView = analyzer_mod.ActiveView;
const AccessRecord = analyzer_mod.AccessRecord;
const ExprResult = analyzer_mod.ExprResult;
const invertCmpOp = Analyzer.invertCmpOp;
const flipCmpOp = Analyzer.flipCmpOp;
const narrowByCmp = Analyzer.narrowByCmp;
const traits_mod = @import("traits.zig");
const ffi_mod = @import("ffi.zig");
const expr_mod = @import("expr.zig");
const RecordDef = Analyzer.RecordDef;
const ADTDef = Analyzer.ADTDef;
const VariantInfo = Analyzer.VariantInfo;
const FieldRangeEntry = Analyzer.FieldRangeEntry;
const UseLawSelector = Analyzer.UseLawSelector;
const RecordInvariant = Analyzer.RecordInvariant;
const ExternalRustSpec = Analyzer.ExternalRustSpec;
const TypeBitInfo = Analyzer.TypeBitInfo;
const recordOfType = Analyzer.recordOfType;
const evalConstInt = Analyzer.evalConstInt;
const stripStringQuotes = Analyzer.stripStringQuotes;
const containsUnresolvedTypeVar = Analyzer.containsUnresolvedTypeVar;
const isTyNonNegativeNat = Analyzer.isTyNonNegativeNat;
const WriteTargetInfo = expr_mod.WriteTargetInfo;
const FreeVarRef = expr_mod.FreeVarRef;
const StdModuleNs = expr_mod.StdModuleNs;
const IntervalTruth = traits_mod.IntervalTruth;

pub fn containsAccess(slice: []const FieldAccessEffect, target: FieldAccessEffect) bool {
    for (slice) |item| {
        if (item.record_idx == target.record_idx and item.field_idx == target.field_idx) return true;
    }
    return false;
}

pub const EarlyReleaseTrigger = struct {
    stmt_idx: usize,
    view_id: usize,
};


pub fn releaseActiveViewById(self: *Analyzer, vid: usize) void {
    for (self.active_views.items) |*view| {
        if ((view.id == vid or view.returned_group == vid) and view.active) {
            view.active = false;
            if (view.in_trace) {
                if (self.current_perm_trace) |trace| {
                    trace.append(self.alloc, .{ .release = .{ .view_id = view.id } }) catch {};
                }
            }
        }
        if (view.frozen_by == vid) view.frozen_by = null;
    }
}


pub fn peekWriteTargetType(self: *Analyzer, target: *const ast.Expr) ?*const Ty {
    switch (target.*) {
        .ident => |sp| {
            const vb = self.lookupVar(sp.slice(self.source)) orelse return null;
            return vb.ty;
        },
        .field => |fld| {
            const bt = self.peekWriteTargetType(fld.target) orelse return null;
            const ridx = recordOfType(bt) orelse return null;
            const fidx = self.findRecordField(ridx, fld.name.slice(self.source)) orelse return null;
            return self.record_defs.items[ridx].fields[fidx].ty;
        },
        .index => |ix| {
            const bt = self.peekWriteTargetType(ix.target) orelse return null;
            return switch (bt.*) {
                .slice => |sl| sl.elem,
                .collection => |c| c.elem_ty,
                .view => |v| switch (v.target.*) {
                    .slice => |sl| sl.elem,
                    .collection => |c| c.elem_ty,
                    else => null,
                },
                else => null,
            };
        },
        else => return null,
    }
}

pub const ResolvedRoot = struct {
    root_name: ?[]const u8 = null,
    through_view_id: ?usize = null,
    view_index_key: ?AccessIndex = null,
    view_record_idx: ?usize = null,
    view_field_idx: ?usize = null,
};


pub fn resolveAccessRoot(self: *Analyzer, expr: *const ast.Expr) ResolvedRoot {
    const raw_root = self.extractRootIdent(expr) orelse return .{};
    if (self.lookupVar(raw_root)) |vb| {
        if (vb.view_id != null or vb.view_root != null) {
            return .{
                .root_name = vb.view_root orelse raw_root,
                .through_view_id = vb.view_id,
                .view_index_key = vb.view_index_key,
                .view_record_idx = vb.view_record_idx,
                .view_field_idx = vb.view_field_idx,
            };
        }
    }
    return .{ .root_name = raw_root, .through_view_id = null, .view_index_key = null };
}


pub fn checkAuthorizedPathAccess(self: *Analyzer, root_name: []const u8, field_idx: ?usize, is_write: bool, is_excl_view: bool, span: ast.Span) void {
    const vb = self.lookupVar(root_name) orelse return;
    if (vb.authorized_paths) |auths| {
        if (field_idx) |fi| {
            var allowed = false;
            for (auths) |ai| {
                if (ai == fi) {
                    allowed = true;
                    break;
                }
            }
            if (!allowed) {
                self.addError(.unauthorized_field_access, span, if (is_write)
                    "write violates parameter ~>.{...} path borrow contract"
                else
                    "read violates parameter ~>.{...} path borrow contract");
            }
        } else {
            self.addError(.unauthorized_field_access, span, "whole-record access violates parameter ~>.{...} path borrow contract");
        }
    }
    if (is_write or is_excl_view) {
        if ((vb.ty.* == .view and vb.ty.view.mode == .shared) or
            (vb.ty.* == .path_borrow and vb.ty.path_borrow.mode != null and vb.ty.path_borrow.mode.? == .shared))
        {
            self.addError(.borrow_conflict, span, "cannot mutate or take exclusive view through a shared borrow");
        }
    }
}


pub fn knownCollectionLength(self: *Analyzer, expr: *const ast.Expr) ?usize {
    return switch (expr.*) {
        .ident => |name| if (self.lookupVar(name.slice(self.source))) |binding| binding.known_collection_len else null,
        .index => |ix| blk: {
            const parent_len = knownCollectionLength(self, ix.target) orelse break :blk null;
            if (ix.idx.* != .binary) break :blk null;
            const interval = ix.idx.binary;
            if (interval.op != .range and interval.op != .range_eq) break :blk null;
            const start = knownBoundValue(self, interval.left) orelse break :blk null;
            const end = knownBoundValue(self, interval.right) orelse break :blk null;
            if (start < 0 or end < start or end > parent_len) break :blk null;
            if (interval.op == .range_eq and end == parent_len) break :blk null;
            break :blk @as(usize, @intCast(end - start)) + @intFromBool(interval.op == .range_eq);
        },
        else => null,
    };
}

pub fn knownBoundValue(self: *Analyzer, expr: *const ast.Expr) ?i128 {
    if (expr.* == .field and std.mem.eql(u8, expr.field.name.slice(self.source), "len")) {
        if (knownCollectionLength(self, expr.field.target)) |length| return @intCast(length);
    }
    return evalConstInt(self.source, expr);
}

pub fn checkFixedCollectionBound(
    self: *Analyzer,
    target: *const ast.Expr,
    index: *const ast.Expr,
    value: ExprResult,
    allow_end: bool,
) void {
    if (self.in_dead_branch or value.ty.* == .err) return;
    const length = knownCollectionLength(self, target) orelse return;
    if (value.range orelse value.ty.rangeOf()) |range| {
        if (range == .bounded and range.bounded.lo >= 0 and
            (range.bounded.hi < length or (allow_end and range.bounded.hi == length))) return;
    }
    self.addError(.borrow_conflict, index.getSpan(), "collection access requires a dominating in-bounds range");
}

pub fn checkWriteTarget(self: *Analyzer, target: *const ast.Expr, stmt_span: ast.Span) std.mem.Allocator.Error!WriteTargetInfo {
    switch (target.*) {
        .ident => |sp| {
            const name = sp.slice(self.source);
            const vb = self.lookupVar(name) orelse {
                self.addError(.unknown_ident, sp, "assignment to undeclared identifier");
                return .{ .ty = try self.allocTy(.err), .range = null };
            };
            if (vb.moved) {
                self.addError(.use_after_move, sp, "cannot assign to moved value");
            }
            const is_excl_view_target = vb.ty.* == .view and vb.ty.view.mode == .exclusive and
                vb.ty.view.target.* != .slice and vb.ty.view.target.* != .collection;
            const unreachable_scalar_view = self.in_dead_branch and vb.ty.* == .view and vb.ty.view.target.isInteger() != null;
            if (!vb.mutable and !is_excl_view_target and !unreachable_scalar_view) {
                self.addError(.mutability_error, sp, "cannot assign to immutable binding; mark with 'mut'");
            }
            if (is_excl_view_target and (vb.view_id != null or vb.view_root != null)) {
                try self.recordAccess(
                    vb.view_root orelse name,
                    vb.view_record_idx orelse recordOfType(vb.ty.view.target),
                    vb.view_field_idx,
                    true,
                    stmt_span,
                    vb.view_index_key,
                    vb.view_id,
                );
            } else if (recordOfType(vb.ty) != null or isVariantType(vb.ty)) {
                try self.recordAccess(name, recordOfType(vb.ty), null, true, stmt_span, null, vb.view_id);
            } else if (self.active_fork_start) |fstart| {
                if (!self.in_projection_base and vb.decl_span.start < fstart and vb.ty.* != .fn_ty) {
                    try self.recordAccess(name, recordOfType(vb.ty), null, true, stmt_span, null, vb.view_id);
                }
            }
            // Assigning to an integer/local variable advances its SSA identity for AffineIndex facts.
            vb.ssa_version +|= 1;
            vb.known_collection_len = null;
            if (unreachable_scalar_view) return .{ .ty = vb.ty.view.target, .range = vb.ty.view.target.rangeOf() };
            return .{ .ty = vb.ty, .range = vb.range };
        },
        .field => |fld| {
            var base: ExprResult = undefined;
            var idx_key: ?AccessIndex = null;
            var resolved: ResolvedRoot = .{};
            const prev_proj = self.in_projection_base;
            self.in_projection_base = true;
            if (fld.target.* == .index) {
                const prev_sup = self.suppress_index_access;
                self.suppress_index_access = true;
                base = try self.checkExpr(fld.target, null);
                self.suppress_index_access = prev_sup;
                self.in_projection_base = prev_proj;
                resolved = self.resolveAccessRoot(fld.target.index.target);
                idx_key = resolved.view_index_key orelse self.extractAccessIndex(fld.target.index.idx);
            } else {
                base = try self.checkExpr(fld.target, null);
                self.in_projection_base = prev_proj;
                resolved = self.resolveAccessRoot(fld.target);
                idx_key = resolved.view_index_key;
            }
            const ridx = recordOfType(base.ty) orelse {
                return .{ .ty = try self.allocTy(.err), .range = null };
            };
            const fname = fld.name.slice(self.source);
            const fidx = self.findRecordField(ridx, fname) orelse {
                self.addError(.unknown_ident, fld.name, "unknown field on record");
                return .{ .ty = try self.allocTy(.err), .range = null };
            };
            // Verify path-borrow authorization (`~>.{...}`) and view write permission.
            if (self.extractRootIdent(fld.target)) |raw_rn| {
                self.checkAuthorizedPathAccess(raw_rn, fidx, true, false, fld.name);
            }
            if (resolved.root_name) |rn| {
                try self.recordAccess(rn, ridx, fidx, true, stmt_span, idx_key, resolved.through_view_id);
            }
            const cf = self.record_defs.items[ridx].fields[fidx];
            const narrowed_rng = if (fld.target.* == .ident)
                self.lookupFieldRange(fld.target.ident.slice(self.source), fname)
            else
                null;
            return .{ .ty = cf.ty, .range = narrowed_rng orelse cf.ty.rangeOf() };
        },
        .index => |ix| {
            const prev_proj = self.in_projection_base;
            self.in_projection_base = true;
            const base = try self.checkExpr(ix.target, null);
            self.in_projection_base = false;
            if (base.ty.* == .tuple and ix.idx.* == .int_lit) {
                self.in_projection_base = prev_proj;
                const idx_val = std.fmt.parseInt(usize, ix.idx.int_lit.slice(self.source), 10) catch null;
                if (idx_val) |ti| {
                    if (ti < base.ty.tuple.len) {
                        const ety = base.ty.tuple[ti];
                        return .{ .ty = ety, .range = ety.rangeOf() };
                    }
                }
            }
            const index = try self.checkExpr(ix.idx, null);
            self.checkFixedCollectionBound(ix.target, ix.idx, index, false);
            self.in_projection_base = prev_proj;
            const elem_ty: *const Ty = switch (base.ty.*) {
                .slice => |sl| sl.elem,
                .collection => |c| c.elem_ty,
                .vec => |v| v.elem_ty,
                .view => |v| switch (v.target.*) {
                    .slice => |sl| sl.elem,
                    .collection => |c| c.elem_ty,
                    .vec => |vc| vc.elem_ty,
                    else => try self.allocTy(.{ .int = .{ .signed = false, .bits = 8 } }),
                },
                else => try self.allocTy(.{ .int = .{ .signed = false, .bits = 8 } }),
            };
            if (self.extractRootIdent(ix.target)) |rn| {
                if (self.lookupVar(rn)) |vb| {
                    if (vb.ty.* == .view and vb.ty.view.mode == .shared) {
                        self.addError(.borrow_conflict, ix.target.getSpan(), "cannot write through a shared view");
                    } else if (vb.ty.* == .slice and !vb.ty.slice.mutable) {
                        self.addError(.mutability_error, ix.target.getSpan(), "cannot write to immutable slice");
                    } else if (vb.ty.* == .vec and !vb.mutable) {
                        self.addError(.mutability_error, ix.target.getSpan(), "cannot write element of immutable Vec; mark binding 'mut'");
                    }
                }
            }
            const resolved = self.resolveAccessRoot(ix.target);
            if (resolved.root_name) |rn| {
                const idx_key = resolved.view_index_key orelse self.extractAccessIndex(ix.idx);
                try self.recordAccess(rn, recordOfType(elem_ty), null, true, stmt_span, idx_key, resolved.through_view_id);
            }
            return .{ .ty = elem_ty, .range = elem_ty.rangeOf() };
        },
        else => return .{ .ty = try self.allocTy(.err), .range = null },
    }
}


pub fn findRecordField(self: *const Analyzer, ridx: usize, fname: []const u8) ?usize {
    for (self.record_defs.items[ridx].fields, 0..) |f, i| {
        if (std.mem.eql(u8, f.name, fname)) return i;
    }
    return null;
}


fn isVariantType(ty: *const Ty) bool {
    return ty.* == .adt or (ty.* == .applied and ty.applied.kind == .adt);
}

pub fn extractRootIdent(self: *const Analyzer, expr: *const ast.Expr) ?[]const u8 {
    var cur = expr;
    while (true) {
        switch (cur.*) {
            .ident => |sp| return sp.slice(self.source),
            .field => |f| cur = f.target,
            .index => |ix| cur = ix.target,
            .cast => |cast| {
                const input = self.expr_types.get(cast.expr) orelse return null;
                if (!isVariantType(input)) return null;
                cur = cast.expr;
            },
            else => return null,
        }
    }
}


pub fn fieldsMayOverlap(a_field: ?usize, b_field: ?usize) bool {
    return a_field == null or b_field == null or a_field.? == b_field.?;
}


pub fn isViewAncestor(self: *const Analyzer, ancestor_id: usize, start_parent: ?usize) bool {
    var cur = start_parent;
    var steps: usize = 0;
    while (cur) |pid| {
        if (pid == ancestor_id) return true;
        steps += 1;
        if (steps > self.active_views.items.len) break;
        var next_parent: ?usize = null;
        for (self.active_views.items) |av| {
            if (av.id == pid) {
                next_parent = av.parent_view_id;
                break;
            }
        }
        cur = next_parent;
    }
    return false;
}


pub fn canActivateView(self: *Analyzer, vid: usize) bool {
    var target_av: ?*const ActiveView = null;
    for (self.active_views.items) |*av| {
        if (av.id == vid) {
            target_av = av;
            break;
        }
    }
    const mine = target_av orelse return true;
    for (self.active_views.items) |other| {
        if (!other.active or other.id == vid) continue;
        if (self.isViewAncestor(other.id, mine.parent_view_id)) continue;
        if (!std.mem.eql(u8, other.root_name, mine.root_name)) continue;
        if (mine.index_key != null and other.index_key != null) {
            if (self.accessIndicesDisjoint(mine.index_key.?, other.index_key.?, false)) continue;
        }
        if (fieldsMayOverlap(mine.field_idx, other.field_idx)) return false;
    }
    return true;
}


pub fn hasAlternativeViewFootprint(self: *const Analyzer, view_id: ?usize) bool {
    const id = view_id orelse return false;
    for (self.active_views.items) |view| {
        if (view.returned_group == id and view.id != id) return true;
    }
    return false;
}

pub fn recordAccess(
    self: *Analyzer,
    root_name: []const u8,
    record_idx: ?usize,
    field_idx: ?usize,
    is_write: bool,
    span: ast.Span,
    index_key: ?AccessIndex,
    through_view_id: ?usize,
) std.mem.Allocator.Error!void {
    if (through_view_id) |id| {
        for (0..self.active_views.items.len) |index| {
            const view = self.active_views.items[index];
            if (view.returned_group == id and view.id != id) {
                try recordAccessOne(self, view.root_name, view.record_idx, view.field_idx, is_write, span, view.index_key, view.id);
            }
        }
    }
    try recordAccessOne(self, root_name, record_idx, field_idx, is_write, span, index_key, through_view_id);
}

fn recordAccessOne(
    self: *Analyzer,
    root_name: []const u8,
    record_idx: ?usize,
    field_idx: ?usize,
    is_write: bool,
    span: ast.Span,
    index_key: ?AccessIndex,
    through_view_id: ?usize,
) std.mem.Allocator.Error!void {
    if (self.in_dead_branch) return;
    // 1. Access explicitly routed through a live `View` binding:
    if (through_view_id) |vid| {
        for (self.active_views.items) |*av| {
            if (av.id != vid) continue;
            if (!av.active) {
                self.addError(.borrow_conflict, span, "view used after release");
                break;
            }
            if (av.frozen_by != null) {
                self.addError(.borrow_conflict, span, "cannot access parent view while a reborrowed child view is active");
                break;
            }
            if (is_write) {
                switch (av.perm) {
                    .shared, .frozen => {
                        self.addError(.borrow_conflict, span, "cannot mutate through a shared or frozen view");
                    },
                    .reserved => {
                        if (!self.canActivateView(vid)) {
                            self.addError(.borrow_conflict, span, "cannot activate reserved exclusive view while a conflicting shared view is live");
                        } else {
                            av.perm = .active_exclusive;
                            if (av.in_trace) {
                                if (self.current_perm_trace) |pt| {
                                    try pt.append(self.alloc, .{ .activate = .{ .view_id = vid } });
                                    try pt.append(self.alloc, .{ .write = .{ .view_id = vid, .val = 1 } });
                                }
                            }
                        }
                    },
                    .active_exclusive => {
                        if (av.in_trace) {
                            if (self.current_perm_trace) |pt| {
                                try pt.append(self.alloc, .{ .write = .{ .view_id = vid, .val = 1 } });
                            }
                        }
                    },
                }
            } else {
                if (av.in_trace) {
                    if (self.current_perm_trace) |pt| {
                        try pt.append(self.alloc, .{ .read = .{ .view_id = vid } });
                    }
                }
            }
            break;
        }
    } else {
        // 2. Direct access on raw root `root_name`: check all active overlapping views.
        for (self.active_views.items) |*av| {
            if (!av.active) continue;
            if (!std.mem.eql(u8, av.root_name, root_name)) continue;

            // Disjoint slice / element index proves non-overlap on arrays/collections.
            if (av.index_key != null and index_key != null) {
                if (self.accessIndicesDisjoint(av.index_key.?, index_key.?, false)) continue;
            }

            const same_field = fieldsMayOverlap(av.field_idx, field_idx);
            if (!same_field) {
                // Disjoint sibling concurrent exclusive view + access adds co-borrow conflict edge!
                if ((is_write or av.perm == .reserved or av.perm == .active_exclusive) and record_idx != null and av.field_idx != null and field_idx != null) {
                    try self.addConflictEdge(record_idx.?, av.field_idx.?, field_idx.?);
                }
                continue;
            }

            // Legacy lexical guard sentinel view (unused exclusive view binding in scope):
            if (av.is_sentinel and av.perm != .shared) {
                if (is_write and av.perm == .reserved and self.canActivateView(av.id)) {
                    av.perm = .active_exclusive;
                    if (av.in_trace) {
                        if (self.current_perm_trace) |pt| {
                            try pt.append(self.alloc, .{ .activate = .{ .view_id = av.id } });
                            try pt.append(self.alloc, .{ .write = .{ .view_id = av.id, .val = 1 } });
                        }
                    }
                }
                continue;
            }

            if (is_write) {
                if (av.perm == .shared or av.perm == .frozen) {
                    self.addError(.borrow_conflict, span, "cannot mutate path while an active shared view locks it");
                } else {
                    self.addError(.borrow_conflict, span, "cannot mutate raw path while an exclusive view borrows it");
                }
            } else {
                // Shared read of raw root: ALLOWED during `.reserved` (two-phase lazy borrow!),
                // REJECTED during `.active_exclusive`!
                if (av.perm == .active_exclusive) {
                    self.addError(.borrow_conflict, span, "cannot read path while an activated exclusive view holds it");
                } else if (av.perm == .reserved and self.branch_depth == 0 and record_idx != null and self.current_perm_trace != null) {
                    const tmp_id = self.next_view_id;
                    self.next_view_id += 1;
                    try self.current_perm_trace.?.append(self.alloc, .{ .reserve = .{
                        .view_id = tmp_id,
                        .root_name = root_name,
                        .record_idx = record_idx.?,
                        .field_idx = field_idx,
                        .perm = .shared,
                    } });
                    try self.current_perm_trace.?.append(self.alloc, .{ .read = .{ .view_id = tmp_id } });
                    try self.current_perm_trace.?.append(self.alloc, .{ .release = .{ .view_id = tmp_id } });
                }
            }
        }
    }
    if (self.current_accesses) |acc_list| {
        const is_fork_local = if (self.active_fork_start) |fstart| blk_fl: {
            if (self.lookupVar(root_name)) |vb| {
                break :blk_fl vb.decl_span.start >= fstart;
            }
            break :blk_fl false;
        } else false;
        if (!is_fork_local) {
            const root_decl_start = if (self.lookupVar(root_name)) |binding| binding.decl_span.start else null;
            var access_decl_start = root_decl_start;
            if (through_view_id) |id| {
                for (self.active_views.items) |view| {
                    if (view.id == id) {
                        access_decl_start = view.root_decl_start orelse root_decl_start;
                        break;
                    }
                }
            }
            try acc_list.append(self.alloc, .{
                .root_name = root_name,
                .root_decl_start = access_decl_start,
                .record_idx = record_idx,
                .field_idx = field_idx,
                .index_key = index_key,
                .is_write = is_write,
                .write_val = if (is_write) self.pending_write_val else 1,
                .span = span,
            });
        }
    }
}


pub fn addConflictEdge(self: *Analyzer, ridx: usize, a: usize, b: usize) std.mem.Allocator.Error!void {
    if (a == b) return;
    const list = &self.record_defs.items[ridx].conflicts;
    for (list.items) |edge| {
        if ((edge.a == a and edge.b == b) or (edge.a == b and edge.b == a)) return;
    }
    try list.append(self.alloc, .{ .a = a, .b = b });
}


pub fn extractDynVecBorrowRoot(self: *Analyzer, expr: *const ast.Expr) ?[]const u8 {
    switch (expr.*) {
        .index => |ix| {
            if (self.extractRootIdent(ix.target)) |rn| {
                if (self.lookupVar(rn)) |vb| {
                    if (vb.ty.* == .vec or (vb.ty.* == .view and vb.ty.view.target.* == .vec)) return rn;
                }
            }
            return null;
        },
        .call => |c| {
            if (self.resolveStdNsForCall(c.callee)) |info| {
                if (info.ns == .vec and (std.mem.eql(u8, info.method, "as_slice") or std.mem.eql(u8, info.method, "as_collection")) and c.args.len >= 1) {
                    return self.extractRootIdent(c.args[0].value);
                }
            }
            return null;
        },
        else => return null,
    }
}


pub fn attachSharedBorrowBinding(
    self: *Analyzer,
    vb: *Binding,
    root_name: []const u8,
    span: ast.Span,
) std.mem.Allocator.Error!void {
    _ = span;
    const vid = self.next_view_id;
    self.next_view_id += 1;
    try self.active_views.append(self.alloc, .{
        .id = vid,
        .binding_name = vb.name,
        .root_name = root_name,
        .record_idx = null,
        .field_idx = null,
        .index_key = null,
        .perm = .shared,
        .active = true,
        .is_sentinel = false,
        .in_trace = false,
    });
    vb.view_id = vid;
    vb.view_root = root_name;
}


pub fn checkDynamicContainerMut(
    self: *Analyzer,
    span: ast.Span,
    recv_expr: *const ast.Expr,
    allow_active_views: bool,
) std.mem.Allocator.Error!bool {
    const resolved = self.resolveAccessRoot(recv_expr);
    const rn = resolved.root_name orelse {
        self.addError(.mutability_error, span, "dynamic container mutation requires a mutable binding or Exclusive View");
        return false;
    };
    const vb = self.lookupVar(rn) orelse return false;
    if (vb.moved) {
        self.addError(.use_after_move, recv_expr.getSpan(), "use of moved dynamic container");
        return false;
    }
    const is_excl_view = vb.ty.* == .view and vb.ty.view.mode == .exclusive;
    const is_shared_view = vb.ty.* == .view and vb.ty.view.mode == .shared;
    if (is_shared_view) {
        self.addError(.borrow_conflict, span, "cannot mutate or reallocate dynamic container through a shared View");
        return false;
    }
    if (!vb.mutable and !is_excl_view) {
        self.addError(.mutability_error, span, "cannot mutate immutable dynamic container; mark binding 'mut'");
        return false;
    }
    if (!allow_active_views) {
        for (self.active_views.items) |av| {
            if (!av.active) continue;
            if (std.mem.eql(u8, av.root_name, rn)) {
                self.addError(.borrow_conflict, span, "cannot grow, shrink, or reallocate dynamic container while an active view borrows from it");
                return false;
            }
        }
    }
    const push_idx_key: ?AccessIndex = if (allow_active_views and vb.known_vec_len != null)
        .{ .elem = .{ .base = null, .offset = @intCast(vb.known_vec_len.?) } }
    else
        null;
    try self.recordAccess(rn, recordOfType(vb.ty), null, true, span, push_idx_key, resolved.through_view_id);
    return true;
}


pub fn recordDynamicContainerRead(self: *Analyzer, span: ast.Span, recv_expr: *const ast.Expr) std.mem.Allocator.Error!void {
    const resolved = self.resolveAccessRoot(recv_expr);
    if (resolved.root_name) |rn| {
        if (self.lookupVar(rn)) |vb| {
            try self.recordAccess(rn, recordOfType(vb.ty), null, false, span, null, resolved.through_view_id);
        }
    }
}


pub fn recordBindingRead(self: *Analyzer, span: ast.Span, binding: *const Binding) std.mem.Allocator.Error!void {
    try self.recordAccess(
        binding.view_root orelse span.slice(self.source),
        binding.view_record_idx orelse recordOfType(binding.ty),
        binding.view_field_idx,
        false,
        span,
        binding.view_index_key,
        binding.view_id,
    );
}


pub fn readIntegerOperand(self: *Analyzer, expr: *const ast.Expr, operand: ExprResult) std.mem.Allocator.Error!ExprResult {
    if (operand.ty.* != .view) return operand;
    const target = operand.ty.view.target;
    if (target.isInteger() == null) return operand;
    if (expr.* == .ident) {
        const binding = self.lookupVar(expr.ident.slice(self.source));
        if (binding != null and binding.?.view_id != null) {
            const captured = if (self.active_fork_start) |start|
                !self.in_projection_base and binding.?.decl_span.start < start
            else
                false;
            if (!captured) try self.recordBindingRead(expr.ident, binding.?);
        }
    }
    return .{ .ty = target, .range = target.rangeOf() };
}


pub fn extractPureFieldPath(self: *const Analyzer, expr: *const ast.Expr) ?struct { root: []const u8, field: []const u8 } {
    if (expr.* != .field) return null;
    const fld = expr.field;
    if (fld.target.* != .ident) return null;
    return .{
        .root = fld.target.ident.slice(self.source),
        .field = fld.name.slice(self.source),
    };
}


pub fn lookupFieldRange(self: *const Analyzer, root: []const u8, field: []const u8) ?IntRange {
    var i = self.field_ranges.items.len;
    while (i > 0) {
        i -= 1;
        const entry = self.field_ranges.items[i];
        if (std.mem.eql(u8, entry.root, root) and std.mem.eql(u8, entry.field, field)) {
            return entry.range;
        }
    }
    return null;
}


pub fn setFieldRange(self: *Analyzer, root: []const u8, field: []const u8, rng: IntRange) std.mem.Allocator.Error!void {
    for (self.field_ranges.items) |*entry| {
        if (std.mem.eql(u8, entry.root, root) and std.mem.eql(u8, entry.field, field)) {
            entry.range = rng;
            return;
        }
    }
    try self.field_ranges.append(self.alloc, .{ .root = root, .field = field, .range = rng });
}


pub fn removeFieldRange(self: *Analyzer, root: []const u8, field: []const u8) void {
    var i = self.field_ranges.items.len;
    while (i > 0) {
        i -= 1;
        const entry = self.field_ranges.items[i];
        if (std.mem.eql(u8, entry.root, root) and std.mem.eql(u8, entry.field, field)) {
            _ = self.field_ranges.swapRemove(i);
        }
    }
}


pub fn invalidateRootFieldRanges(self: *Analyzer, root: []const u8) void {
    var i = self.field_ranges.items.len;
    while (i > 0) {
        i -= 1;
        if (std.mem.eql(u8, self.field_ranges.items[i].root, root)) {
            _ = self.field_ranges.swapRemove(i);
        }
    }
}


pub fn resolveFieldBaseRange(self: *Analyzer, root: []const u8, field: []const u8) ?IntRange {
    if (self.lookupFieldRange(root, field)) |fr| return fr;
    const vb = self.lookupVar(root) orelse return null;
    const ridx = recordOfType(vb.ty) orelse return null;
    const fidx = self.findRecordField(ridx, field) orelse return null;
    return self.record_defs.items[ridx].fields[fidx].ty.rangeOf();
}


pub fn applyBranchGuard(self: *Analyzer, cond: *const ast.Expr, truthy: bool) std.mem.Allocator.Error!void {
    switch (cond.*) {
        .unary => |u| {
            if (u.op == .not) {
                try self.applyBranchGuard(u.operand, !truthy);
            }
        },
        .binary => |b| {
            if (b.op == .and_op and truthy) {
                try self.applyBranchGuard(b.left, true);
                try self.applyBranchGuard(b.right, true);
                return;
            }
            if (b.op == .or_op and !truthy) {
                try self.applyBranchGuard(b.left, false);
                try self.applyBranchGuard(b.right, false);
                return;
            }
            if (b.left.* == .ident) {
                if (knownBoundValue(self, b.right)) |bound| {
                    const vname = b.left.ident.slice(self.source);
                    if (self.lookupVar(vname)) |vb| {
                        if (vb.range orelse vb.ty.rangeOf()) |cur| {
                            if (if (truthy) b.op else invertCmpOp(b.op)) |effective_op| {
                                vb.range = narrowByCmp(cur, effective_op, bound) orelse cur;
                            }
                        }
                    }
                }
            } else if (b.right.* == .ident) {
                if (knownBoundValue(self, b.left)) |bound| {
                    const vname = b.right.ident.slice(self.source);
                    if (self.lookupVar(vname)) |vb| {
                        if (vb.range orelse vb.ty.rangeOf()) |cur| {
                            if (flipCmpOp(b.op)) |flipped| {
                                if (if (truthy) flipped else invertCmpOp(flipped)) |effective_op| {
                                    vb.range = narrowByCmp(cur, effective_op, bound) orelse cur;
                                }
                            }
                        }
                    }
                }
            } else if (self.extractPureFieldPath(b.left)) |fp| {
                if (knownBoundValue(self, b.right)) |bound| {
                    if (self.resolveFieldBaseRange(fp.root, fp.field)) |cur| {
                        if (if (truthy) b.op else invertCmpOp(b.op)) |effective_op| {
                            if (narrowByCmp(cur, effective_op, bound)) |nr| {
                                try self.setFieldRange(fp.root, fp.field, nr);
                            }
                        }
                    }
                }
            } else if (self.extractPureFieldPath(b.right)) |fp| {
                if (knownBoundValue(self, b.left)) |bound| {
                    if (self.resolveFieldBaseRange(fp.root, fp.field)) |cur| {
                        if (flipCmpOp(b.op)) |flipped| {
                            if (if (truthy) flipped else invertCmpOp(flipped)) |effective_op| {
                                if (narrowByCmp(cur, effective_op, bound)) |nr| {
                                    try self.setFieldRange(fp.root, fp.field, nr);
                                }
                            }
                        }
                    }
                }
            }

            // Record affine order/disequality facts for `AffineIndex` array/slice disjointness.
            const eff_op = if (truthy) b.op else invertCmpOp(b.op) orelse return;
            if (self.extractAffineForm(b.left)) |lf| {
                if (self.extractAffineForm(b.right)) |rf| {
                    try self.recordRelationalFact(eff_op, lf, rf);
                }
            }
        },
        else => {},
    }
}


pub fn recordRelationalFact(self: *Analyzer, op: ast.BinaryOp, lf: AffineForm, rf: AffineForm) std.mem.Allocator.Error!void {
    switch (op) {
        .ne => try self.order_facts.append(self.alloc, .{ .lhs = lf, .rhs = rf, .kind = .ne }),
        .lt => {
            try self.order_facts.append(self.alloc, .{ .lhs = lf, .rhs = rf, .kind = .lt });
            if (lf.base != null and rf.base != null and lf.offset >= rf.offset and (lf.offset != 0 or rf.offset != 0)) {
                try self.order_facts.append(self.alloc, .{
                    .lhs = .{ .base = lf.base, .base_version = lf.base_version, .base_nonneg = lf.base_nonneg, .offset = 0 },
                    .rhs = .{ .base = rf.base, .base_version = rf.base_version, .base_nonneg = rf.base_nonneg, .offset = 0 },
                    .kind = .lt,
                });
            }
        },
        .le => {
            try self.order_facts.append(self.alloc, .{ .lhs = lf, .rhs = rf, .kind = .le });
            if (lf.base != null and rf.base != null and (lf.offset != 0 or rf.offset != 0)) {
                if (lf.offset > rf.offset) {
                    try self.order_facts.append(self.alloc, .{
                        .lhs = .{ .base = lf.base, .base_version = lf.base_version, .base_nonneg = lf.base_nonneg, .offset = 0 },
                        .rhs = .{ .base = rf.base, .base_version = rf.base_version, .base_nonneg = rf.base_nonneg, .offset = 0 },
                        .kind = .lt,
                    });
                } else if (lf.offset == rf.offset) {
                    try self.order_facts.append(self.alloc, .{
                        .lhs = .{ .base = lf.base, .base_version = lf.base_version, .base_nonneg = lf.base_nonneg, .offset = 0 },
                        .rhs = .{ .base = rf.base, .base_version = rf.base_version, .base_nonneg = rf.base_nonneg, .offset = 0 },
                        .kind = .le,
                    });
                }
            }
        },
        .gt => try self.recordRelationalFact(.lt, rf, lf),
        .ge => try self.recordRelationalFact(.le, rf, lf),
        else => {},
    }
}


pub fn extractAffineForm(self: *Analyzer, expr: *const ast.Expr) ?AffineForm {
    switch (expr.*) {
        .int_lit => |sp| {
            const parsed = int_range.parseIntLiteral(sp.slice(self.source)) orelse return null;
            if (parsed.value > @as(u128, @intCast(std.math.maxInt(i64)))) return null;
            return .{ .base = null, .offset = @intCast(parsed.value) };
        },
        .unary => |u| {
            if (u.op == .neg) {
                const inner = self.extractAffineForm(u.operand) orelse return null;
                if (inner.base == null) {
                    return .{ .base = null, .offset = -inner.offset };
                }
            }
            return null;
        },
        .ident => |sp| {
            const name = sp.slice(self.source);
            if (self.const_map.get(name)) |ce| {
                if (ce.range) |rng| {
                    if (rng == .bounded and rng.bounded.lo == rng.bounded.hi) {
                        const v = rng.bounded.lo;
                        if (v >= std.math.minInt(i64) and v <= std.math.maxInt(i64)) {
                            return .{ .base = null, .offset = @intCast(v) };
                        }
                    }
                }
            }
            if (self.lookupVar(name)) |vb| {
                const nonneg = (if (vb.range) |r| (r == .bounded and r.bounded.lo >= 0) else false) or
                    (if (vb.ty.isInteger()) |it| !it.signed else false);
                return .{
                    .base = vb.name,
                    .base_version = vb.ssa_version,
                    .base_nonneg = nonneg,
                    .offset = 0,
                };
            }
            return null;
        },
        .binary => |b| {
            if (b.op == .add or b.op == .add_wrap) {
                const lf = self.extractAffineForm(b.left) orelse return null;
                const rf = self.extractAffineForm(b.right) orelse return null;
                const sum = @addWithOverflow(lf.offset, rf.offset);
                if (sum[1] != 0) return null;
                if (lf.base == null) {
                    return .{
                        .base = rf.base,
                        .base_version = rf.base_version,
                        .base_nonneg = rf.base_nonneg,
                        .offset = sum[0],
                    };
                }
                if (rf.base == null) {
                    return .{
                        .base = lf.base,
                        .base_version = lf.base_version,
                        .base_nonneg = lf.base_nonneg,
                        .offset = sum[0],
                    };
                }
            } else if (b.op == .sub or b.op == .sub_wrap) {
                const lf = self.extractAffineForm(b.left) orelse return null;
                const rf = self.extractAffineForm(b.right) orelse return null;
                if (rf.base == null) {
                    const diff = @subWithOverflow(lf.offset, rf.offset);
                    if (diff[1] != 0) return null;
                    return .{
                        .base = lf.base,
                        .base_version = lf.base_version,
                        .base_nonneg = lf.base_nonneg,
                        .offset = diff[0],
                    };
                }
            }
            return null;
        },
        .field => |fld| {
            if (fld.target.* == .ident and std.mem.eql(u8, fld.name.slice(self.source), "len")) {
                const rname = fld.target.ident.slice(self.source);
                if (self.lookupVar(rname)) |vb| {
                    const len_name = std.fmt.allocPrint(self.alloc, "{s}.len", .{rname}) catch return null;
                    return .{
                        .base = len_name,
                        .base_version = vb.ssa_version,
                        .base_nonneg = true,
                        .offset = 0,
                    };
                }
            }
            return null;
        },
        else => return null,
    }
}


pub fn extractAccessIndex(self: *Analyzer, idx_expr: *const ast.Expr) AccessIndex {
    if (idx_expr.* == .binary and idx_expr.binary.op == .range) {
        if (self.extractAffineForm(idx_expr.binary.left)) |lo| {
            if (self.extractAffineForm(idx_expr.binary.right)) |hi| {
                return .{ .slice = .{ .lo = lo, .hi = hi } };
            }
        }
        return .unknown;
    }
    if (self.extractAffineForm(idx_expr)) |af| {
        return .{ .elem = af };
    }
    return .unknown;
}


pub fn provesLe(self: *const Analyzer, a: AffineForm, b: AffineForm) bool {
    if (a.base == null and b.base == null) return a.offset <= b.offset;
    if (a.base == null and b.base != null) {
        return b.base_nonneg and a.offset <= b.offset;
    }
    if (a.base == null or b.base == null) return false;
    if (a.eqlVar(b)) return a.offset <= b.offset;
    for (self.order_facts.items) |fact| {
        if (fact.kind == .le and fact.lhs.eqlVar(a) and fact.rhs.eqlVar(b)) {
            const adj_a = a.offset -| fact.lhs.offset;
            const adj_b = b.offset -| fact.rhs.offset;
            if (adj_a <= adj_b) return true;
        } else if (fact.kind == .lt and fact.lhs.eqlVar(a) and fact.rhs.eqlVar(b)) {
            const adj_a = (a.offset -| fact.lhs.offset) -| 1;
            const adj_b = b.offset -| fact.rhs.offset;
            if (adj_a <= adj_b) return true;
        }
    }
    return false;
}


pub fn provesLt(self: *const Analyzer, a: AffineForm, b: AffineForm) bool {
    if (a.base == null and b.base == null) return a.offset < b.offset;
    if (a.base == null and b.base != null) {
        return b.base_nonneg and a.offset < b.offset;
    }
    if (a.base == null or b.base == null) return false;
    if (a.eqlVar(b)) return a.offset < b.offset;
    for (self.order_facts.items) |fact| {
        if (fact.kind == .lt and fact.lhs.eqlVar(a) and fact.rhs.eqlVar(b)) {
            if (a.offset - fact.lhs.offset <= b.offset - fact.rhs.offset) return true;
        } else if (fact.kind == .le and fact.lhs.eqlVar(a) and fact.rhs.eqlVar(b)) {
            if (a.offset - fact.lhs.offset < b.offset - fact.rhs.offset) return true;
        }
    }
    return false;
}


pub fn provesNe(self: *const Analyzer, a: AffineForm, b: AffineForm) bool {
    if (self.provesLt(a, b) or self.provesLt(b, a)) return true;
    for (self.order_facts.items) |fact| {
        if (fact.kind != .ne) continue;
        if (fact.lhs.eqlVar(a) and fact.rhs.eqlVar(b) and (a.offset - fact.lhs.offset == b.offset - fact.rhs.offset)) {
            return true;
        }
        if (fact.lhs.eqlVar(b) and fact.rhs.eqlVar(a) and (b.offset - fact.lhs.offset == a.offset - fact.rhs.offset)) {
            return true;
        }
    }
    return false;
}


pub fn slicesDisjoint(self: *const Analyzer, s1: SymbolicSlice, s2: SymbolicSlice) bool {
    return self.provesLe(s1.hi, s2.lo) or
        self.provesLe(s2.hi, s1.lo) or
        self.provesLe(s1.hi, s1.lo) or
        self.provesLe(s2.hi, s2.lo);
}


pub fn elemDisjointFromSlice(self: *const Analyzer, idx: AffineForm, s: SymbolicSlice) bool {
    return self.provesLt(idx, s.lo) or self.provesLe(s.hi, idx) or self.provesLe(s.hi, s.lo);
}


pub fn accessIndicesDisjoint(self: *Analyzer, a: AccessIndex, b: AccessIndex, record_cert: bool) bool {
    if ((a == .slice and a.slice.hi.eqlVar(a.slice.lo) and a.slice.hi.offset == a.slice.lo.offset) or
        (b == .slice and b.slice.hi.eqlVar(b.slice.lo) and b.slice.hi.offset == b.slice.lo.offset)) return true;
    switch (a) {
        .unknown => return false,
        .elem => |ea| switch (b) {
            .unknown => return false,
            .elem => |eb| {
                if (!self.provesNe(ea, eb)) return false;
                if (record_cert) self.emitDisjointCert(.{ .idx_ne = .{ .a = ea, .b = eb } });
                return true;
            },
            .slice => |sb| {
                if (!self.elemDisjointFromSlice(ea, sb)) return false;
                if (record_cert) {
                    const s1 = SymbolicSlice{
                        .lo = ea,
                        .hi = .{ .base = ea.base, .base_version = ea.base_version, .base_nonneg = ea.base_nonneg, .offset = ea.offset + 1 },
                    };
                    self.emitDisjointCert(.{ .slice_disjoint = .{ .s1 = s1, .s2 = sb } });
                }
                return true;
            },
        },
        .slice => |sa| switch (b) {
            .unknown => return false,
            .elem => |eb| {
                if (!self.elemDisjointFromSlice(eb, sa)) return false;
                if (record_cert) {
                    const s2 = SymbolicSlice{
                        .lo = eb,
                        .hi = .{ .base = eb.base, .base_version = eb.base_version, .base_nonneg = eb.base_nonneg, .offset = eb.offset + 1 },
                    };
                    self.emitDisjointCert(.{ .slice_disjoint = .{ .s1 = sa, .s2 = s2 } });
                }
                return true;
            },
            .slice => |sb| {
                if (!self.slicesDisjoint(sa, sb)) return false;
                if (record_cert) self.emitDisjointCert(.{ .slice_disjoint = .{ .s1 = sa, .s2 = sb } });
                return true;
            },
        },
    }
}


pub fn emitDisjointCert(self: *Analyzer, kind: DisjointCertEmit.Kind) void {
    if (self.current_disjoint_certs) |list| {
        const snap = self.alloc.dupe(OrderFact, self.order_facts.items) catch return;
        list.append(self.alloc, .{
            .facts = snap,
            .kind = kind,
        }) catch {};
    }
}


pub fn verifyReturnedViewOrigin(self: *Analyzer, span: ast.Span, expr: *const ast.Expr, req_mode: ast.BorrowMode) std.mem.Allocator.Error!void {
    switch (expr.*) {
        .if_expr => |ie| {
            if (ie.then_block.tail) |tt| {
                try self.verifyReturnedViewOrigin(span, tt, req_mode);
            } else {
                self.addError(.borrow_conflict, span, "returned View must be rooted in a caller-borrowed parameter");
            }
            if (ie.else_branch) |eb| {
                try self.verifyReturnedViewOrigin(span, eb, req_mode);
            }
            return;
        },
        .block => |blk| {
            if (blk.tail) |tt| {
                try self.verifyReturnedViewOrigin(span, tt, req_mode);
            } else {
                self.addError(.borrow_conflict, span, "returned View must be rooted in a caller-borrowed parameter");
            }
            return;
        },
        else => {},
    }
    const rn = self.extractRootIdent(expr) orelse {
        self.addError(.borrow_conflict, span, "returned View must be rooted in a caller-borrowed parameter");
        return;
    };
    const vb = self.lookupVar(rn) orelse {
        self.addError(.borrow_conflict, span, "returned View references unknown binding");
        return;
    };
    const is_caller_param_borrow = vb.view_is_caller_rooted or
        (vb.is_param and (vb.ty.* == .path_borrow or vb.ty.* == .view or vb.ty.* == .slice or vb.ty.* == .collection));
    if (!is_caller_param_borrow) {
        self.addError(.borrow_conflict, span, "cannot return View to stack-local variable or by-value parameter (dangling view)");
        return;
    }
    if (req_mode == .exclusive) {
        if ((vb.ty.* == .view and vb.ty.view.mode == .shared) or
            (vb.ty.* == .path_borrow and vb.ty.path_borrow.mode != null and vb.ty.path_borrow.mode.? == .shared) or
            (vb.ty.* == .slice and !vb.ty.slice.mutable))
        {
            self.addError(.borrow_conflict, span, "cannot return Exclusive View derived from a shared parameter");
            return;
        }
    }
    if (self.inferred_return_origin == null) {
        self.inferred_return_origin = vb.param_index;
    }
    if (vb.param_index) |pidx| {
        if (pidx < 64) {
            self.inferred_return_origins_mask |= (@as(u64, 1) << @intCast(pidx));
        }
    }
    if (self.directReturnedByteField(expr, vb)) |field| {
        if (!containsParamFieldEffect(self.inferred_return_fields.items, field))
            try self.inferred_return_fields.append(self.alloc, field);
    } else {
        self.inferred_return_fields_complete = false;
    }
}


pub fn directReturnedByteField(self: *Analyzer, expr: *const ast.Expr, binding: *const Binding) ?ParamFieldEffect {
    if (!binding.is_param or expr.* != .field or expr.field.target.* != .ident) return null;
    const param = binding.param_index orelse return null;
    const record = recordOfType(binding.ty) orelse return null;
    const field = self.findRecordField(record, expr.field.name.slice(self.source)) orelse return null;
    const ty = self.record_defs.items[record].fields[field].ty;
    if (ty.* != .int or ty.int.signed or ty.int.bits != 8) return null;
    if (binding.authorized_paths) |paths| {
        if (std.mem.indexOfScalar(usize, paths, field) == null) {
            self.addError(.unauthorized_field_access, expr.field.name, "returned field is outside the parameter path borrow contract");
            return null;
        }
    }
    return .{ .param_idx = param, .record_idx = record, .field_idx = field };
}


pub fn returnedFieldOnArgument(self: *Analyzer, field: ?ParamFieldEffect, arg: *const ast.Expr) ?ParamFieldEffect {
    const precise = field orelse return null;
    if (arg.* != .ident) return null;
    const binding = self.lookupVar(arg.ident.slice(self.source)) orelse return null;
    if (binding.view_root != null or recordOfType(binding.ty) != precise.record_idx) return null;
    return precise;
}


pub fn attachReturnedViewBinding(
    self: *Analyzer,
    vb: *Binding,
    val_expr: *const ast.Expr,
    vty: anytype,
    span: ast.Span,
) std.mem.Allocator.Error!void {
    const prior_bindings = self.scopes.items[0 .. self.scopes.items.len - 1];
    const moved_expr = if (val_expr.* == .unary and val_expr.unary.op == .move_op)
        val_expr.unary.operand
    else
        val_expr;
    if (moved_expr.* == .ident) {
        const name = moved_expr.ident.slice(self.source);
        const scope_start = self.scope_marks.getLast();
        var index = prior_bindings.len;
        while (index > scope_start) {
            index -= 1;
            const source = prior_bindings[index];
            if (!std.mem.eql(u8, source.name, name)) continue;
            if (source.ty.eql(vb.ty.*) and self.hasAlternativeViewFootprint(source.view_id)) {
                // Views are affine. Keep the existing group and its reborrow
                // relationships while the new binding takes over its last use.
                vb.view_id = source.view_id;
                vb.view_root = source.view_root;
                vb.view_record_idx = source.view_record_idx;
                vb.view_field_idx = source.view_field_idx;
                vb.view_index_key = source.view_index_key;
                for (self.active_views.items) |*view| {
                    if (view.returned_group == source.view_id) view.binding_name = vb.name;
                }
                return;
            }
            break;
        }
    }

    for (self.active_views.items) |view| {
        if (!view.active or view.returned_group != view.id or !hasAlternativeViewFootprint(self, view.id))
            continue;
        if (view.binding_name) |name| {
            if (self.exprMentionsIdent(val_expr, name)) {
                self.addError(.borrow_conflict, span, "a conditional returned view requires a scoped reborrow");
                return;
            }
        }
    }

    const call_info: ?struct {
        callee: *const ast.Expr,
        piped: ?*const ast.Expr,
        args: []const ast.CallArg,
    } = if (val_expr.* == .call)
        .{ .callee = val_expr.call.callee, .piped = null, .args = val_expr.call.args }
    else if (val_expr.* == .binary and val_expr.binary.op == .pipe and val_expr.binary.right.* == .call)
        .{ .callee = val_expr.binary.right.call.callee, .piped = val_expr.binary.left, .args = val_expr.binary.right.call.args }
    else
        null;

    if (call_info) |ci| {
        if (self.resolveCalleeFnIndex(ci.callee, false)) |fidx| {
            const fsig = self.fn_sigs.items[fidx];
            // Path-borrowed arguments to a multi-origin return represent
            // distinct caller records.
            if (fsig.returned_fields.len > 1 and ci.piped == null) {
                for (ci.args, 0..) |arg, param| {
                    if (param >= fsig.params.len or fsig.params[param].* != .path_borrow or arg.value.* != .ident) continue;
                    for (ci.args[0..param], fsig.params[0..param]) |earlier, parameter| {
                        if (parameter.* == .path_borrow and earlier.value.* == .ident and
                            std.mem.eql(u8, earlier.value.ident.slice(self.source), arg.value.ident.slice(self.source)))
                        {
                            self.addError(.borrow_conflict, arg.span, "record arguments to a multi-origin view return must be distinct");
                            return;
                        }
                    }
                }
            }
            const mask: u64 = if (fsig.returned_origins_mask != 0)
                fsig.returned_origins_mask
            else if (fsig.returned_origin) |oi|
                if (oi < 64) (@as(u64, 1) << @intCast(oi)) else 0
            else
                0;

            const total_args = ci.args.len + (if (ci.piped != null) @as(usize, 1) else 0);
            for (0..@min(total_args, 64)) |orig_idx| {
                if ((mask & (@as(u64, 1) << @intCast(orig_idx))) == 0) continue;
                const arg_expr = if (ci.piped != null and orig_idx == 0)
                    ci.piped.?
                else if (ci.piped != null)
                    ci.args[orig_idx - 1].value
                else
                    ci.args[orig_idx].value;

                const resolved = self.resolveAccessRoot(arg_expr);
                const root_name = resolved.root_name orelse "";
                const idx_key: ?AccessIndex = resolved.view_index_key orelse if (arg_expr.* == .index)
                    self.extractAccessIndex(arg_expr.index.idx)
                else
                    null;
                var added_precise = false;
                for (fsig.returned_fields) |candidate| {
                    if (candidate.param_idx != orig_idx) continue;
                    const field = self.returnedFieldOnArgument(candidate, arg_expr) orelse continue;
                    try reserveReturnedFootprint(self, vb, root_name, idx_key, field.record_idx, field.field_idx, vty, span);
                    added_precise = true;
                }
                if (!added_precise) {
                    try reserveReturnedFootprint(self, vb, root_name, idx_key, vty.target_record, null, vty, span);
                }
            }
        }
    }
}


fn reserveReturnedFootprint(
    self: *Analyzer,
    binding: *Binding,
    root_name: []const u8,
    index_key: ?AccessIndex,
    record_idx: ?usize,
    field_idx: ?usize,
    ty: anytype,
    span: ast.Span,
) std.mem.Allocator.Error!void {
    if (field_idx != null) {
        self.checkAuthorizedPathAccess(root_name, field_idx, false, ty.mode == .exclusive, span);
    }
    const perm: BorrowPerm = if (ty.mode == .shared)
        .shared
    else if (field_idx != null and ty.target.isInteger() != null)
        .active_exclusive
    else
        .reserved;
    for (self.active_views.items) |view| {
        if (!view.active or (view.is_sentinel and view.perm != .shared)) continue;
        if (root_name.len == 0 or !std.mem.eql(u8, view.root_name, root_name)) continue;
        if (view.index_key != null and index_key != null and
            self.accessIndicesDisjoint(view.index_key.?, index_key.?, true)) continue;
        if (binding.view_id != null and view.returned_group == binding.view_id) {
            if (view.field_idx == field_idx and std.meta.eql(view.index_key, index_key)) return;
            continue;
        }
        if (fieldsMayOverlap(view.field_idx, field_idx)) {
            if (!BorrowPerm.compatible(perm, view.perm))
                self.addError(.borrow_conflict, span, "returned View conflicts with active borrow on the same argument");
        } else if (record_idx != null and (perm != .shared or view.perm != .shared)) {
            try self.addConflictEdge(record_idx.?, field_idx.?, view.field_idx.?);
        }
    }

    const id = self.next_view_id;
    self.next_view_id += 1;
    const group = binding.view_id orelse id;
    const in_trace = self.branch_depth == 0 and record_idx != null and index_key == null and self.current_perm_trace != null;
    if (in_trace) {
        try self.current_perm_trace.?.append(self.alloc, .{ .reserve = .{
            .view_id = id,
            .root_name = root_name,
            .record_idx = record_idx.?,
            .field_idx = field_idx,
            .perm = perm,
        } });
    }
    try self.active_views.append(self.alloc, .{
        .id = id,
        .binding_name = binding.name,
        .root_name = root_name,
        .root_decl_start = if (self.lookupVar(root_name)) |owner| owner.decl_span.start else null,
        .record_idx = record_idx,
        .field_idx = field_idx,
        .index_key = index_key,
        .perm = perm,
        .returned_group = group,
        .in_trace = in_trace,
    });
    if (binding.view_id == null) {
        binding.view_id = id;
        binding.view_root = if (root_name.len > 0) root_name else null;
        binding.view_record_idx = record_idx;
        binding.view_field_idx = field_idx;
        binding.view_index_key = index_key;
        if (self.lookupVar(root_name)) |owner| {
            if (owner.view_is_caller_rooted or owner.is_param) {
                binding.view_is_caller_rooted = true;
                binding.param_index = owner.param_index;
            }
        }
    } else {
        // A view whose origin is conditional cannot be summarized as a single
        // caller parameter when returned again.
        binding.view_is_caller_rooted = false;
        binding.param_index = null;
    }
}


pub fn reborrowAlternativeFootprints(self: *Analyzer, parent: usize, child: usize, child_name: ?[]const u8, mode: ast.BorrowMode, span: ast.Span) std.mem.Allocator.Error!void {
    const parent_count = self.active_views.items.len;
    for (0..parent_count) |index| {
        const footprint = self.active_views.items[index];
        if (footprint.returned_group != parent or footprint.id == parent) continue;
        if (!footprint.active or footprint.frozen_by != null or footprint.field_idx == null or
            (mode == .exclusive and footprint.perm != .active_exclusive))
        {
            self.addError(.borrow_conflict, span, "cannot reborrow an unavailable alternative view footprint");
            continue;
        }
        const id = self.next_view_id;
        self.next_view_id += 1;
        var additional = footprint;
        additional.id = id;
        additional.binding_name = child_name;
        additional.returned_group = child;
        additional.parent_view_id = footprint.id;
        additional.perm = if (mode == .shared) .shared else .active_exclusive;
        additional.in_trace = footprint.in_trace and self.branch_depth == 0;
        self.active_views.items[index].frozen_by = child;
        if (additional.in_trace) {
            if (self.current_perm_trace) |trace| {
                try trace.append(self.alloc, .{ .freeze = .{ .view_id = footprint.id } });
                try trace.append(self.alloc, .{ .reserve = .{
                    .view_id = id,
                    .root_name = additional.root_name,
                    .record_idx = additional.record_idx.?,
                    .field_idx = additional.field_idx,
                    .perm = additional.perm,
                } });
            }
        }
        try self.active_views.append(self.alloc, additional);
    }
}


pub fn propagateArgEffect(
    self: *Analyzer,
    arg_expr: *const ast.Expr,
    ridx: usize,
    fidx: usize,
    is_write: bool,
    span: ast.Span,
) std.mem.Allocator.Error!void {
    if (is_write) {
        if (self.extractRootIdent(arg_expr)) |raw_rn| {
            if (self.lookupVar(raw_rn)) |vb| {
                if (vb.authorized_paths) |auths| {
                    var allowed = false;
                    for (auths) |ai| {
                        if (ai == fidx) {
                            allowed = true;
                            break;
                        }
                    }
                    if (!allowed) {
                        self.addError(.unauthorized_field_access, span, "helper call mutates field disallowed by parameter ~>.{...} contract");
                    }
                }
                if (vb.ty.* == .view and vb.ty.view.mode == .shared) {
                    self.addError(.borrow_conflict, span, "cannot pass shared view to function that mutates field");
                }
            }
        }
    }
    const resolved = self.resolveAccessRoot(arg_expr);
    if (resolved.root_name) |rn| {
        if (is_write) self.invalidateRootFieldRanges(rn);
        const idx_key: ?AccessIndex = resolved.view_index_key orelse if (arg_expr.* == .index)
            self.extractAccessIndex(arg_expr.index.idx)
        else
            null;
        try self.recordAccess(rn, ridx, fidx, is_write, span, idx_key, resolved.through_view_id);
    }
}

pub const PreAlias = struct {
    name: []const u8,
    param_idx: usize,
    record_idx: ?usize,
    fixed_field: ?usize,
};


pub fn lookupPreAlias(aliases: []const PreAlias, name: []const u8) ?PreAlias {
    var i = aliases.len;
    while (i > 0) {
        i -= 1;
        if (std.mem.eql(u8, aliases[i].name, name)) return aliases[i];
    }
    return null;
}


pub fn resolvePreExprAlias(self: *const Analyzer, expr: *const ast.Expr, aliases: []const PreAlias) ?PreAlias {
    switch (expr.*) {
        .ident => |sp| return lookupPreAlias(aliases, sp.slice(self.source)),
        .index => |ix| {
            if (self.resolvePreExprAlias(ix.target, aliases)) |pa| {
                return .{ .name = pa.name, .param_idx = pa.param_idx, .record_idx = pa.record_idx, .fixed_field = null };
            }
            return null;
        },
        .field => |fld| {
            if (self.resolvePreExprAlias(fld.target, aliases)) |pa| {
                if (pa.fixed_field != null) return pa;
                if (pa.record_idx) |ri| {
                    const fi = self.findRecordField(ri, fld.name.slice(self.source));
                    return .{ .name = pa.name, .param_idx = pa.param_idx, .record_idx = ri, .fixed_field = fi };
                }
                return pa;
            }
            return null;
        },
        else => return null,
    }
}


pub fn computeTransitiveCallEffects(self: *Analyzer) std.mem.Allocator.Error!void {
    for (self.module.decls) |decl| {
        self.current_module_id = self.moduleIdOfSpan(decl.span);
        if (decl.kind != .fn_decl) continue;
        const fd = decl.kind.fn_decl;
        const fidx = self.findFnInModule(self.current_module_id, fd.name.slice(self.source)) orelse self.findFnIndex(fd.name.slice(self.source)) orelse continue;

        var aliases: std.ArrayList(PreAlias) = .empty;
        for (fd.params, 0..) |p, pi| {
            const pty = self.fn_sigs.items[fidx].params[pi];
            try aliases.append(self.alloc, .{
                .name = p.name.slice(self.source),
                .param_idx = pi,
                .record_idx = recordOfType(pty),
                .fixed_field = null,
            });
        }
        try self.collectPreEffectsBlock(fidx, &fd.body, &aliases, true);
    }

    const n_fns = self.fn_sigs.items.len;
    var iter: usize = 0;
    while (iter <= n_fns + 1) : (iter += 1) {
        var changed = false;
        var ci: usize = 0;
        while (ci < n_fns) : (ci += 1) {
            const links = self.fn_sigs.items[ci].call_links.items;
            for (links) |link| {
                if (link.callee_idx == ci) continue;
                const callee_sig = &self.fn_sigs.items[link.callee_idx];
                for (callee_sig.param_writes.items) |cw| {
                    if (cw.param_idx == link.callee_param) {
                        const new_eff = ParamFieldEffect{
                            .param_idx = link.caller_param,
                            .record_idx = cw.record_idx,
                            .field_idx = cw.field_idx,
                        };
                        if (!containsParamFieldEffect(self.fn_sigs.items[ci].param_writes.items, new_eff)) {
                            try self.fn_sigs.items[ci].param_writes.append(self.alloc, new_eff);
                            changed = true;
                        }
                    }
                }
                for (callee_sig.param_reads.items) |cr| {
                    if (cr.param_idx == link.callee_param) {
                        const new_eff = ParamFieldEffect{
                            .param_idx = link.caller_param,
                            .record_idx = cr.record_idx,
                            .field_idx = cr.field_idx,
                        };
                        if (!containsParamFieldEffect(self.fn_sigs.items[ci].param_reads.items, new_eff)) {
                            try self.fn_sigs.items[ci].param_reads.append(self.alloc, new_eff);
                            changed = true;
                        }
                    }
                }
            }
        }
        if (!changed) break;
    }
}


pub fn containsParamFieldEffect(slice: []const ParamFieldEffect, eff: ParamFieldEffect) bool {
    for (slice) |x| {
        if (x.param_idx == eff.param_idx and x.record_idx == eff.record_idx and x.field_idx == eff.field_idx) return true;
    }
    return false;
}


pub fn addParamEffect(self: *Analyzer, fidx: usize, eff: ParamFieldEffect, is_write: bool) std.mem.Allocator.Error!void {
    const list = if (is_write) &self.fn_sigs.items[fidx].param_writes else &self.fn_sigs.items[fidx].param_reads;
    if (!containsParamFieldEffect(list.items, eff)) {
        try list.append(self.alloc, eff);
    }
}


pub fn collectPreEffectsBlock(self: *Analyzer, fidx: usize, blk: *const ast.Block, aliases: *std.ArrayList(PreAlias), is_fn_tail: bool) std.mem.Allocator.Error!void {
    const mark = aliases.items.len;
    defer aliases.shrinkRetainingCapacity(mark);
    for (blk.stmts) |*st| {
        try self.collectPreEffectsStmt(fidx, st, aliases);
    }
    if (blk.tail) |tail| {
        try self.collectPreEffectsExpr(fidx, tail, aliases);
        if (is_fn_tail and self.fn_sigs.items[fidx].returned_origin == null and self.fn_sigs.items[fidx].ret.* == .view) {
            if (self.resolvePreExprAlias(tail, aliases.items)) |pa| {
                self.fn_sigs.items[fidx].returned_origin = pa.param_idx;
            }
        }
    }
}


pub fn collectPreEffectsStmt(self: *Analyzer, fidx: usize, stmt: *const ast.Stmt, aliases: *std.ArrayList(PreAlias)) std.mem.Allocator.Error!void {
    switch (stmt.*) {
        .proof_stmt => {},
        .let_stmt => |ls| {
            try self.collectPreEffectsExpr(fidx, ls.value, aliases);
            if (ls.pattern.* == .ident) {
                if (self.resolvePreExprAlias(ls.value, aliases.items)) |pa| {
                    try aliases.append(self.alloc, .{
                        .name = ls.pattern.ident.name.slice(self.source),
                        .param_idx = pa.param_idx,
                        .record_idx = pa.record_idx,
                        .fixed_field = pa.fixed_field,
                    });
                }
            }
        },
        .use_stmt => |us| try self.collectPreEffectsExpr(fidx, us.expr, aliases),
        .assign_stmt => |asg| {
            if (asg.target.* == .field) {
                if (self.resolvePreExprAlias(asg.target.field.target, aliases.items)) |pa| {
                    if (pa.record_idx) |ridx| {
                        if (self.findRecordField(ridx, asg.target.field.name.slice(self.source))) |fi| {
                            try self.addParamEffect(fidx, .{ .param_idx = pa.param_idx, .record_idx = ridx, .field_idx = fi }, true);
                        }
                    }
                }
            } else {
                if (self.resolvePreExprAlias(asg.target, aliases.items)) |alias| {
                    if (alias.record_idx) |record| {
                        if (alias.fixed_field) |field| {
                            try self.addParamEffect(fidx, .{ .param_idx = alias.param_idx, .record_idx = record, .field_idx = field }, true);
                        }
                    }
                }
                try self.collectPreEffectsExpr(fidx, asg.target, aliases);
            }
            try self.collectPreEffectsExpr(fidx, asg.value, aliases);
        },
        .return_stmt => |rs| {
            if (rs.value) |v| {
                try self.collectPreEffectsExpr(fidx, v, aliases);
                if (self.fn_sigs.items[fidx].returned_origin == null and self.fn_sigs.items[fidx].ret.* == .view) {
                    if (self.resolvePreExprAlias(v, aliases.items)) |pa| {
                        self.fn_sigs.items[fidx].returned_origin = pa.param_idx;
                    }
                }
            }
        },
        .while_stmt => |ws| {
            try self.collectPreEffectsExpr(fidx, ws.cond, aliases);
            try self.collectPreEffectsBlock(fidx, &ws.body, aliases, false);
        },
        .for_stmt => |fs| {
            try self.collectPreEffectsExpr(fidx, fs.iter, aliases);
            try self.collectPreEffectsBlock(fidx, &fs.body, aliases, false);
        },
        .expr_stmt => |es| try self.collectPreEffectsExpr(fidx, es.expr, aliases),
    }
}


pub fn collectPreEffectsExpr(self: *Analyzer, fidx: usize, expr: *const ast.Expr, aliases: *std.ArrayList(PreAlias)) std.mem.Allocator.Error!void {
    switch (expr.*) {
        .unary => |u| try self.collectPreEffectsExpr(fidx, u.operand, aliases),
        .binary => |b| {
            if (b.op == .pipe and b.right.* == .call and b.right.call.callee.* == .ident) {
                const cname = b.right.call.callee.ident.slice(self.source);
                if (std.mem.eql(u8, cname, "map_in_place") and b.right.call.args.len == 1 and b.right.call.args[0].value.* == .lambda) {
                    const lam = b.right.call.args[0].value.lambda;
                    if (self.resolvePreExprAlias(b.left, aliases.items)) |pa| {
                        const mark = aliases.items.len;
                        defer aliases.shrinkRetainingCapacity(mark);
                        if (lam.params.len > 0) {
                            try aliases.append(self.alloc, .{
                                .name = lam.params[0].name.slice(self.source),
                                .param_idx = pa.param_idx,
                                .record_idx = pa.record_idx,
                                .fixed_field = null,
                            });
                        }
                        try self.collectPreEffectsBlock(fidx, &lam.body, aliases, false);
                        return;
                    }
                } else if (self.findFnIndex(cname)) |callee_idx| {
                    if (self.resolvePreExprAlias(b.left, aliases.items)) |pa| {
                        try self.fn_sigs.items[fidx].call_links.append(self.alloc, .{
                            .caller_param = pa.param_idx,
                            .callee_idx = callee_idx,
                            .callee_param = 0,
                        });
                    }
                    for (b.right.call.args, 0..) |arg, ai| {
                        if (self.resolvePreExprAlias(arg.value, aliases.items)) |pa| {
                            try self.fn_sigs.items[fidx].call_links.append(self.alloc, .{
                                .caller_param = pa.param_idx,
                                .callee_idx = callee_idx,
                                .callee_param = ai + 1,
                            });
                        }
                        try self.collectPreEffectsExpr(fidx, arg.value, aliases);
                    }
                    try self.collectPreEffectsExpr(fidx, b.left, aliases);
                    return;
                }
            }
            try self.collectPreEffectsExpr(fidx, b.left, aliases);
            try self.collectPreEffectsExpr(fidx, b.right, aliases);
        },
        .cast => |c| try self.collectPreEffectsExpr(fidx, c.expr, aliases),
        .call => |c| {
            if (self.resolveCalleeFnIndex(c.callee, false)) |callee_idx| {
                for (c.args, 0..) |arg, ai| {
                    if (self.resolvePreExprAlias(arg.value, aliases.items)) |pa| {
                        try self.fn_sigs.items[fidx].call_links.append(self.alloc, .{
                            .caller_param = pa.param_idx,
                            .callee_idx = callee_idx,
                            .callee_param = ai,
                        });
                    }
                }
            }
            for (c.args) |arg| try self.collectPreEffectsExpr(fidx, arg.value, aliases);
        },
        .field => |fld| {
            if (self.resolvePreExprAlias(fld.target, aliases.items)) |pa| {
                if (pa.record_idx) |ridx| {
                    if (self.findRecordField(ridx, fld.name.slice(self.source))) |fi| {
                        try self.addParamEffect(fidx, .{ .param_idx = pa.param_idx, .record_idx = ridx, .field_idx = fi }, false);
                    }
                }
            }
            try self.collectPreEffectsExpr(fidx, fld.target, aliases);
        },
        .index => |ix| {
            try self.collectPreEffectsExpr(fidx, ix.target, aliases);
            try self.collectPreEffectsExpr(fidx, ix.idx, aliases);
        },
        .block => |*blk| try self.collectPreEffectsBlock(fidx, blk, aliases, false),
        .if_expr => |ie| {
            try self.collectPreEffectsExpr(fidx, ie.cond, aliases);
            try self.collectPreEffectsBlock(fidx, &ie.then_block, aliases, false);
            if (ie.else_branch) |eb| try self.collectPreEffectsExpr(fidx, eb, aliases);
        },
        .case_expr => |ce| {
            for (ce.subjects) |s| try self.collectPreEffectsExpr(fidx, s, aliases);
            for (ce.arms) |arm| try self.collectPreEffectsExpr(fidx, arm.body, aliases);
        },
        .view_expr => |vw| {
            try self.collectPreEffectsExpr(fidx, vw.target, aliases);
            const mark = aliases.items.len;
            defer aliases.shrinkRetainingCapacity(mark);
            if (vw.binding) |bspan| {
                if (self.resolvePreExprAlias(vw.target, aliases.items)) |pa| {
                    try aliases.append(self.alloc, .{
                        .name = bspan.slice(self.source),
                        .param_idx = pa.param_idx,
                        .record_idx = pa.record_idx,
                        .fixed_field = pa.fixed_field,
                    });
                }
            }
            try self.collectPreEffectsBlock(fidx, &vw.body, aliases, false);
        },
        .fork_expr => |fk| {
            for (fk.branches) |*br| try self.collectPreEffectsBlock(fidx, br, aliases, false);
        },
        else => {},
    }
}


pub fn blockMentionsIdent(self: *const Analyzer, blk: *const ast.Block, name: []const u8) bool {
    if (blk.tail) |t| {
        if (self.exprMentionsIdent(t, name)) return true;
    }
    for (blk.stmts) |*st| {
        if (self.stmtMentionsIdent(st, name)) return true;
    }
    return false;
}


pub fn assignTargetRootIdent(self: *const Analyzer, target: *const ast.Expr) ?[]const u8 {
    return switch (target.*) {
        .ident => |sp| sp.slice(self.source),
        .field => |fld| self.assignTargetRootIdent(fld.target),
        .index => |ix| self.assignTargetRootIdent(ix.target),
        else => null,
    };
}


pub fn exprMutatesIdent(self: *const Analyzer, expr: *const ast.Expr, name: []const u8) bool {
    return switch (expr.*) {
        .block => |b| self.blockMutatesIdent(&b, name),
        .if_expr => |ie| self.blockMutatesIdent(&ie.then_block, name) or
            (if (ie.else_branch) |eb| self.exprMutatesIdent(eb, name) else false),
        .case_expr => |ce| blk: {
            for (ce.arms) |arm| {
                if (self.exprMutatesIdent(arm.body, name)) break :blk true;
            }
            break :blk false;
        },
        .view_expr => |vw| self.blockMutatesIdent(&vw.body, name),
        .fork_expr => |fk| blk: {
            for (fk.branches) |*br| {
                if (self.blockMutatesIdent(br, name)) break :blk true;
            }
            break :blk false;
        },
        .using_expr => |ue| self.exprMutatesIdent(ue.target, name),
        else => false,
    };
}


pub fn stmtMutatesIdent(self: *const Analyzer, stmt: *const ast.Stmt, name: []const u8) bool {
    return switch (stmt.*) {
        .proof_stmt => false,
        .let_stmt => |ls| self.exprMutatesIdent(ls.value, name),
        .use_stmt => |us| self.exprMutatesIdent(us.expr, name),
        .assign_stmt => |asg| blk: {
            if (self.assignTargetRootIdent(asg.target)) |root| {
                if (std.mem.eql(u8, root, name)) break :blk true;
            }
            break :blk self.exprMutatesIdent(asg.value, name);
        },
        .return_stmt => |rs| if (rs.value) |v| self.exprMutatesIdent(v, name) else false,
        .while_stmt => |ws| self.blockMutatesIdent(&ws.body, name),
        .for_stmt => |fs| self.blockMutatesIdent(&fs.body, name),
        .expr_stmt => |es| self.exprMutatesIdent(es.expr, name),
    };
}


pub fn blockMutatesIdent(self: *const Analyzer, blk: *const ast.Block, name: []const u8) bool {
    for (blk.stmts) |*st| {
        if (self.stmtMutatesIdent(st, name)) return true;
    }
    if (blk.tail) |t| {
        if (self.exprMutatesIdent(t, name)) return true;
    }
    return false;
}


pub fn lastUseStmtInBlock(self: *const Analyzer, blk: *const ast.Block, name: []const u8) ?usize {
    if (blk.tail) |t| {
        if (self.exprMentionsIdent(t, name)) return null;
    }
    var last: ?usize = null;
    for (blk.stmts, 0..) |*st, idx| {
        if (self.stmtMentionsIdent(st, name)) last = idx;
        if (st.* == .let_stmt and st.let_stmt.pattern.* == .ident) {
            if (std.mem.eql(u8, st.let_stmt.pattern.ident.name.slice(self.source), name)) break;
        }
    }
    return last;
}


pub fn lastUseStmtAfter(self: *const Analyzer, blk: *const ast.Block, decl_idx: usize, name: []const u8) ?usize {
    if (blk.tail) |t| {
        if (self.exprMentionsIdent(t, name)) return null;
    }
    var last: ?usize = null;
    var idx = decl_idx + 1;
    while (idx < blk.stmts.len) : (idx += 1) {
        const st = &blk.stmts[idx];
        if (self.stmtMentionsIdent(st, name)) last = idx;
        if (st.* == .let_stmt and st.let_stmt.pattern.* == .ident) {
            if (std.mem.eql(u8, st.let_stmt.pattern.ident.name.slice(self.source), name)) break;
        }
    }
    return last;
}


pub fn stmtMentionsIdent(self: *const Analyzer, stmt: *const ast.Stmt, name: []const u8) bool {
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


pub fn exprMentionsIdent(self: *const Analyzer, expr: *const ast.Expr, name: []const u8) bool {
    return switch (expr.*) {
        .ident => |sp| std.mem.eql(u8, sp.slice(self.source), name),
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
                } else if (std.mem.eql(u8, rf.name.slice(self.source), name)) {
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
        .using_expr => |ue| self.exprMentionsIdent(ue.target, name),
        .fork_expr => |fk| blk: {
            for (fk.branches) |*br| if (self.blockMentionsIdent(br, name)) break :blk true;
            break :blk false;
        },
        .todo_expr => |td| if (td.message) |m| self.exprMentionsIdent(m, name) else false,
        .panic_expr => |pn| if (pn.message) |m| self.exprMentionsIdent(m, name) else false,
        else => false,
    };
}


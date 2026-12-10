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
const ffi_mod = @import("ffi.zig");
const borrow_mod = @import("borrow.zig");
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
const ResolvedRoot = borrow_mod.ResolvedRoot;
const PreAlias = borrow_mod.PreAlias;

pub fn resolveTypeWithHKT(self: *Analyzer, ty_ast: *const ast.TypeExpr) std.mem.Allocator.Error!*const Ty {
    return try self.resolveType(ty_ast);
}


pub fn hktArgNameFromTypeExpr(self: *Analyzer, ty_ast: *const ast.TypeExpr) ?[]const u8 {
    return switch (ty_ast.*) {
        .named => |n| if (n.path.len > 0) blk: {
            const head = n.path[n.path.len - 1].slice(self.source);
            if (std.mem.eql(u8, head, "Option")) break :blk "Option";
            if (self.findRecordInModule(self.current_module_id, head)) |ri| break :blk self.record_defs.items[ri].name;
            if (self.findADTInModule(self.current_module_id, head)) |ai| break :blk self.adt_defs.items[ai].name;
            if (self.findRecordIndex(head)) |ri| break :blk self.record_defs.items[ri].name;
            if (self.findADTIndex(head)) |ai| break :blk self.adt_defs.items[ai].name;
            break :blk head;
        } else null,
        .type_var => |tv| tv.name.slice(self.source),
        else => null,
    };
}


pub fn resolveTraitConstraint(self: *Analyzer, tc: ast.TraitConstraint) std.mem.Allocator.Error!?ResolvedConstraint {
    if (tc.path.len == 0) return null;
    const tname = tc.path[tc.path.len - 1].slice(self.source);
    const ti = self.resolveVisibleTraitIndex(tname, tc.span) orelse {
        self.addError(.unknown_type, tc.span, "unknown trait in constraint");
        return null;
    };
    const tr = self.trait_defs.items[ti];
    const args = try self.alloc.alloc(*const Ty, tc.args.len);
    const hkts = try self.alloc.alloc(?[]const u8, tc.args.len);
    for (tc.args, 0..) |a, ai| {
        const is_hkt = ai < tr.params.len and tr.params[ai].arity >= 1;
        if (is_hkt) {
            const hname = self.hktArgNameFromTypeExpr(a);
            hkts[ai] = hname;
            args[ai] = try self.allocTy(.{ .type_var = hname orelse "_" });
        } else {
            hkts[ai] = null;
            args[ai] = try self.resolveType(a);
        }
    }
    return .{ .trait_idx = ti, .args = args, .hkt_arg_names = hkts };
}


pub fn traitHasSuper(self: *const Analyzer, sub_idx: usize, target_idx: usize) bool {
    if (sub_idx == target_idx) return true;
    if (sub_idx >= self.trait_defs.items.len) return false;
    for (self.trait_defs.items[sub_idx].supers) |sup| {
        if (self.traitHasSuper(sup.trait_idx, target_idx)) return true;
    }
    return false;
}

pub const RequiredTraitMethod = struct {
    owner_trait_idx: usize,
    def: TraitMethodDef,
};


pub fn collectTraitAndSuperMethods(
    self: *const Analyzer,
    trait_idx: usize,
    out: *std.ArrayList(RequiredTraitMethod),
) std.mem.Allocator.Error!void {
    if (trait_idx >= self.trait_defs.items.len) return;
    const tr = self.trait_defs.items[trait_idx];
    for (tr.supers) |sup| {
        try self.collectTraitAndSuperMethods(sup.trait_idx, out);
    }
    for (tr.methods) |m| {
        var exists = false;
        for (out.items) |prev| {
            if (std.mem.eql(u8, prev.def.name, m.name)) {
                exists = true;
                break;
            }
        }
        if (!exists) try out.append(self.alloc, .{ .owner_trait_idx = trait_idx, .def = m });
    }
}


pub fn collectTraitAndSuperLaws(
    self: *const Analyzer,
    trait_idx: usize,
    out: *std.ArrayList(TraitLawDef),
) std.mem.Allocator.Error!void {
    if (trait_idx >= self.trait_defs.items.len) return;
    const tr = self.trait_defs.items[trait_idx];
    for (tr.supers) |sup| {
        try self.collectTraitAndSuperLaws(sup.trait_idx, out);
    }
    for (tr.laws) |lw| {
        try out.append(self.alloc, .{ .law = lw, .owner_trait_idx = trait_idx });
    }
}


pub fn buildTraitSubstMap(
    self: *Analyzer,
    trait_idx: usize,
    target_tys: []const *const Ty,
    target_hkts: []const ?[]const u8,
) std.mem.Allocator.Error!std.StringHashMapUnmanaged(*const Ty) {
    var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
    if (trait_idx >= self.trait_defs.items.len) return subst;
    const tr = self.trait_defs.items[trait_idx];
    for (tr.params, 0..) |tp, pi| {
        if (tp.arity == 0) {
            if (pi < target_tys.len) {
                try subst.put(self.alloc, tp.name, target_tys[pi]);
            }
        } else {
            const hn = if (pi < target_hkts.len) target_hkts[pi] else null;
            if (hn) |cname| {
                const hkey = try std.fmt.allocPrint(self.alloc, "__hkt__{s}", .{tp.name});
                if (std.mem.eql(u8, cname, "Option")) {
                    try subst.put(self.alloc, hkey, try self.allocTy(.{ .option = try self.allocTy(.err) }));
                } else if (self.findRecordIndex(cname)) |ri| {
                    try subst.put(self.alloc, hkey, try self.allocTy(.{ .applied = .{ .kind = .record, .decl_idx = ri, .args = &.{} } }));
                } else if (self.findADTIndex(cname)) |ai| {
                    try subst.put(self.alloc, hkey, try self.allocTy(.{ .applied = .{ .kind = .adt, .decl_idx = ai, .args = &.{} } }));
                } else {
                    try subst.put(self.alloc, hkey, try self.allocTy(.{ .hkt_app = .{ .ctor = cname, .arg = try self.allocTy(.err) } }));
                }
            }
        }
    }
    return subst;
}


pub fn instanceTargetsOverlap(self: *Analyzer, prev: InstanceDef, target_tys: []const *const Ty, target_hkts: []const ?[]const u8) bool {
    if (prev.target_tys.len != target_tys.len) return false;
    var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
    for (prev.target_tys, target_tys, 0..) |pt, nt, i| {
        const ph = if (i < prev.target_hkt_names.len) prev.target_hkt_names[i] else null;
        const nh = if (i < target_hkts.len) target_hkts[i] else null;
        if (ph != null or nh != null) {
            if (ph == null or nh == null) return false;
            if (!std.mem.eql(u8, ph.?, nh.?)) return false;
        } else {
            if (!(self.unifyType(pt, nt, &subst) catch false)) return false;
        }
    }
    return true;
}


pub fn registerInstanceDecl(
    self: *Analyzer,
    decl: ast.Decl,
    decl_idx: usize,
    inst: anytype,
) std.mem.Allocator.Error!void {
    _ = decl_idx;
    var inst_cs: std.ArrayList(ResolvedConstraint) = .empty;
    const hkt_mark = self.active_hkt_params.items.len;
    defer self.active_hkt_params.shrinkRetainingCapacity(hkt_mark);
    var inst_hkts: std.ArrayList([]const u8) = .empty;

    for (inst.constraints) |tc| {
        if (try self.resolveTraitConstraint(tc)) |rc| {
            try inst_cs.append(self.alloc, rc);
            const tr = self.trait_defs.items[rc.trait_idx];
            for (rc.hkt_arg_names, 0..) |hn_opt, hi| {
                if (hi < tr.params.len and tr.params[hi].arity >= 1) {
                    if (hn_opt) |hn| {
                        var is_concrete = std.mem.eql(u8, hn, "Option") or std.mem.eql(u8, hn, "Result");
                        if (!is_concrete and hn.len > 0 and hn[0] >= 'A' and hn[0] <= 'Z') is_concrete = true;
                        if (!is_concrete) {
                            try inst_hkts.append(self.alloc, hn);
                            try self.active_hkt_params.append(self.alloc, hn);
                        }
                    }
                }
            }
        }
    }

    const tref = (try self.resolveTraitConstraint(inst.trait_ref)) orelse return;
    const tr = self.trait_defs.items[tref.trait_idx];
    const raw_local = if (inst.name) |nm|
        nm.slice(self.source)
    else
        try std.fmt.allocPrint(self.alloc, "__default_{s}_{d}", .{ tr.local_name, self.instance_defs.items.len });
    const cname = try self.canonicalName(self.current_module_id, raw_local, false);
    try self.decl_canonical_names.put(self.alloc, decl.span.start, cname);
    if (self.findInstanceIndex(cname) != null) {
        self.addError(.duplicate_decl, decl.span, "duplicate instance declaration name");
        return;
    }

    if (inst.is_default) {
        for (self.instance_defs.items) |prev| {
            if (prev.is_default and prev.trait_idx == tref.trait_idx and self.instanceTargetsOverlap(prev, tref.args, tref.hkt_arg_names)) {
                self.addError(.duplicate_decl, decl.span, "ambiguous default instances for trait; only one default instance is permitted per type");
                break;
            }
        }
    }

    const ext_spec = self.parseExternalRustAttr(decl.attrs, raw_local);
    if (ext_spec) |es| {
        try self.foreign_contracts.append(self.alloc, .{
            .aethel_name = cname,
            .rust_target = es.target orelse tref.hkt_arg_names[0],
            .rust_sym = es.sym,
            .trait_name = tr.name,
            .span = es.span,
        });
    }

    var tparams: std.ArrayList([]const u8) = .empty;
    for (tref.args, 0..) |ta, ti| {
        if (ti < tr.params.len and tr.params[ti].arity == 0) {
            try self.collectTypeVars(ta, &tparams);
        }
    }
    for (inst_cs.items) |rc| {
        const ctr = self.trait_defs.items[rc.trait_idx];
        for (rc.args, 0..) |ca, ci| {
            if (ci < ctr.params.len and ctr.params[ci].arity == 0) {
                try self.collectTypeVars(ca, &tparams);
            }
        }
    }

    var trait_subst = try self.buildTraitSubstMap(tref.trait_idx, tref.args, tref.hkt_arg_names);
    var req_methods: std.ArrayList(RequiredTraitMethod) = .empty;
    try self.collectTraitAndSuperMethods(tref.trait_idx, &req_methods);

    var has_pure = false;
    var has_bind = false;
    for (inst.methods) |im| {
        const mname = im.name.slice(self.source);
        if (std.mem.eql(u8, mname, "pure")) has_pure = true;
        if (std.mem.eql(u8, mname, "bind")) has_bind = true;
    }

    var checked_methods: std.ArrayList(CheckedInstanceMethod) = .empty;
    for (req_methods.items) |req| {
        var matched_ast: ?ast.InstanceMethod = null;
        for (inst.methods) |im| {
            if (std.mem.eql(u8, im.name.slice(self.source), req.def.name)) {
                matched_ast = im;
                break;
            }
        }

        const ptypes = try self.alloc.alloc(*const Ty, req.def.params.len);
        for (req.def.params, 0..) |rp, pi| {
            ptypes[pi] = try self.substituteType(rp, &trait_subst);
        }
        const rty = try self.substituteType(req.def.ret, &trait_subst);

        if (matched_ast) |im| {
            const esym: ?[]const u8 = if (ext_spec != null)
                try std.fmt.allocPrint(self.alloc, "__aethel_ext_{s}_{s}", .{ cname, req.def.name })
            else
                null;
            if (ext_spec != null) {
                for (ptypes, im.params) |pt, ip| self.validateRustFFIType(ip.span, pt, false);
                self.validateRustFFIType(im.span, rty, true);
            }
            try checked_methods.append(self.alloc, .{
                .local_name = req.def.name,
                .params = ptypes,
                .ret = rty,
                .type_params = req.def.type_params,
                .ast_method = im,
                .synth = .none,
                .ext_sym = esym,
            });
        } else if (ext_spec != null) {
            const esym = try std.fmt.allocPrint(self.alloc, "__aethel_ext_{s}_{s}", .{ cname, req.def.name });
            for (ptypes) |pt| self.validateRustFFIType(decl.span, pt, false);
            self.validateRustFFIType(decl.span, rty, true);
            try checked_methods.append(self.alloc, .{
                .local_name = req.def.name,
                .params = ptypes,
                .ret = rty,
                .type_params = req.def.type_params,
                .ast_method = null,
                .synth = .none,
                .ext_sym = esym,
            });
        } else if (has_pure and has_bind and (std.mem.eql(u8, req.def.name, "fmap") or std.mem.eql(u8, req.def.name, "map"))) {
            try checked_methods.append(self.alloc, .{
                .local_name = req.def.name,
                .params = ptypes,
                .ret = rty,
                .type_params = req.def.type_params,
                .ast_method = null,
                .synth = .monad_map,
            });
        } else if (has_pure and has_bind and std.mem.eql(u8, req.def.name, "ap")) {
            try checked_methods.append(self.alloc, .{
                .local_name = req.def.name,
                .params = ptypes,
                .ret = rty,
                .type_params = req.def.type_params,
                .ast_method = null,
                .synth = .monad_ap,
            });
        } else {
            // Delegate supertrait method from a unique default instance of owner_trait_idx if present.
            var found_super: ?CheckedInstanceMethod = null;
            for (self.instance_defs.items) |prev| {
                if (prev.is_default and prev.trait_idx == req.owner_trait_idx and self.instanceTargetsOverlap(prev, tref.args, tref.hkt_arg_names)) {
                    for (prev.methods) |pm| {
                        if (std.mem.eql(u8, pm.local_name, req.def.name)) {
                            found_super = pm;
                            break;
                        }
                    }
                }
                if (found_super != null) break;
            }
            if (found_super) |sm| {
                try checked_methods.append(self.alloc, sm);
            } else {
                const msg = try std.fmt.allocPrint(self.alloc, "instance '{s}' is missing required method '{s}'", .{ raw_local, req.def.name });
                self.addError(.type_mismatch, decl.span, msg);
            }
        }
    }

    try self.instance_defs.append(self.alloc, .{
        .name = cname,
        .local_name = raw_local,
        .module_id = self.current_module_id,
        .is_pub = decl.is_pub,
        .is_default = inst.is_default,
        .is_external_rust = ext_spec != null,
        .rust_target = if (ext_spec) |es| (es.target orelse tref.hkt_arg_names[0]) else null,
        .rust_sym = if (ext_spec) |es| es.sym else null,
        .span = decl.span,
        .decl_ast = decl.kind,
        .trait_idx = tref.trait_idx,
        .target_tys = tref.args,
        .target_hkt_names = tref.hkt_arg_names,
        .type_params = try tparams.toOwnedSlice(self.alloc),
        .hkt_params = try inst_hkts.toOwnedSlice(self.alloc),
        .constraints = try inst_cs.toOwnedSlice(self.alloc),
        .methods = try checked_methods.toOwnedSlice(self.alloc),
    });
}


pub fn instanceMatchesRequirement(
    self: *Analyzer,
    inst_idx: usize,
    req_trait_idx: usize,
    target_tys: []const *const Ty,
    target_hkts: []const ?[]const u8,
    out_subst: *std.StringHashMapUnmanaged(*const Ty),
) bool {
    const inst = self.instance_defs.items[inst_idx];
    if (!self.traitHasSuper(inst.trait_idx, req_trait_idx)) return false;
    if (inst.target_tys.len != target_tys.len) return false;
    for (inst.target_tys, target_tys, 0..) |pat, actual, i| {
        const ih = if (i < inst.target_hkt_names.len) inst.target_hkt_names[i] else null;
        const th = if (i < target_hkts.len) target_hkts[i] else null;
        if (ih != null or th != null) {
            if (ih == null or th == null) return false;
            if (!std.mem.eql(u8, ih.?, th.?)) return false;
        } else {
            if (!(self.unifyType(pat, actual, out_subst) catch false)) return false;
        }
    }
    return true;
}


pub fn instantiateConstraintWitness(
    self: *Analyzer,
    inst_idx: usize,
    subst: *const std.StringHashMapUnmanaged(*const Ty),
    span: ast.Span,
    emit_error: bool,
) ?ResolvedWitness {
    const inst = self.instance_defs.items[inst_idx];
    var targs = self.alloc.alloc(*const Ty, inst.type_params.len) catch return null;
    for (inst.type_params, 0..) |tp, ti| {
        targs[ti] = subst.get(tp) orelse (self.allocTy(.{ .type_var = tp }) catch return null);
    }
    var subs = self.alloc.alloc(ResolvedWitness, inst.constraints.len) catch return null;
    for (inst.constraints, 0..) |c, ci| {
        var sargs = self.alloc.alloc(*const Ty, c.args.len) catch return null;
        for (c.args, 0..) |a, ai| {
            sargs[ai] = self.substituteType(a, subst) catch a;
        }
        subs[ci] = self.resolveTraitWitness(c.trait_idx, sargs, c.hkt_arg_names, span, emit_error) orelse return null;
    }
    return .{ .concrete = .{
        .inst_idx = inst_idx,
        .type_args = targs,
        .hkt_args = inst.target_hkt_names,
        .sub_witnesses = subs,
    } };
}


pub fn resolveTraitWitness(
    self: *Analyzer,
    trait_idx: usize,
    target_tys: []const *const Ty,
    target_hkts: []const ?[]const u8,
    span: ast.Span,
    emit_error: bool,
) ?ResolvedWitness {
    if (self.trait_resolution_depth >= 128) {
        if (emit_error) self.addError(.type_mismatch, span, "trait resolution exceeded its recursion limit");
        return null;
    }
    self.trait_resolution_depth += 1;
    defer self.trait_resolution_depth -= 1;

    // 1. Explicit `using` overrides in lexical stack (supports direct + supertrait forgetful functor).
    var ui = self.active_using_stack.items.len;
    while (ui > 0) {
        ui -= 1;
        for (self.active_using_stack.items[ui]) |u_inst_idx| {
            var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
            if (self.instanceMatchesRequirement(u_inst_idx, trait_idx, target_tys, target_hkts, &subst)) {
                return self.instantiateConstraintWitness(u_inst_idx, &subst, span, emit_error);
            }
        }
    }

    // 2. Active `with` dictionary parameters in the current generic fn/instance.
    for (self.active_constraints, 0..) |ac, pi| {
        if (!self.traitHasSuper(ac.trait_idx, trait_idx)) continue;
        if (ac.args.len != target_tys.len) continue;
        var all_match = true;
        for (ac.args, target_tys, 0..) |aa, ta, ai| {
            const ah = if (ai < ac.hkt_arg_names.len) ac.hkt_arg_names[ai] else null;
            const th = if (ai < target_hkts.len) target_hkts[ai] else null;
            if (ah != null or th != null) {
                if (ah == null or th == null or !std.mem.eql(u8, ah.?, th.?)) {
                    all_match = false;
                    break;
                }
            } else if (!aa.eql(ta.*)) {
                all_match = false;
                break;
            }
        }
        if (all_match) return .{ .param = pi };
    }

    // 3. Open-universe visible `default instance` (exact trait first, then forgetful subtraits `<=`).
    const MatchItem = struct { idx: usize, subst: std.StringHashMapUnmanaged(*const Ty) };
    var matches: std.ArrayList(MatchItem) = .empty;
    for (self.instance_defs.items, 0..) |inst, idx| {
        if (!inst.is_default or inst.trait_idx != trait_idx) continue;
        var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
        if (self.instanceMatchesRequirement(idx, trait_idx, target_tys, target_hkts, &subst)) {
            matches.append(self.alloc, .{ .idx = idx, .subst = subst }) catch {};
        }
    }
    if (matches.items.len > 1) {
        var filtered: std.ArrayList(MatchItem) = .empty;
        for (matches.items) |m| {
            var subst_copy = m.subst.clone(self.alloc) catch continue;
            if (self.instantiateConstraintWitness(m.idx, &subst_copy, span, false) != null) {
                filtered.append(self.alloc, m) catch {};
            }
        }
        if (filtered.items.len > 0) matches = filtered;
    }
    if (matches.items.len == 0) {
        for (self.instance_defs.items, 0..) |inst, idx| {
            if (!inst.is_default or inst.trait_idx == trait_idx) continue;
            var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
            if (self.instanceMatchesRequirement(idx, trait_idx, target_tys, target_hkts, &subst)) {
                var subst_copy = subst.clone(self.alloc) catch continue;
                if (self.instantiateConstraintWitness(idx, &subst_copy, span, false) != null) {
                    matches.append(self.alloc, .{ .idx = idx, .subst = subst }) catch {};
                }
            }
        }
        // Prefer the most general supertrait when multiple subtraits implement the same target
        // (e.g. Ring(Complex(a)) over Field(Complex(a)) when resolving Semiring(Complex(f64))).
        if (matches.items.len > 1) {
            var best: std.ArrayList(MatchItem) = .empty;
            for (matches.items, 0..) |mi, i| {
                const ti = self.instance_defs.items[mi.idx].trait_idx;
                var has_super_candidate = false;
                for (matches.items, 0..) |mj, j| {
                    if (i == j) continue;
                    const tj = self.instance_defs.items[mj.idx].trait_idx;
                    if (ti != tj and self.traitHasSuper(ti, tj)) {
                        has_super_candidate = true;
                        break;
                    }
                }
                if (!has_super_candidate) {
                    best.append(self.alloc, mi) catch {};
                }
            }
            if (best.items.len > 0) matches = best;
        }
    }
    if (matches.items.len == 1) {
        return self.instantiateConstraintWitness(matches.items[0].idx, &matches.items[0].subst, span, emit_error);
    }
    if (matches.items.len > 1) {
        if (emit_error) self.addError(.borrow_conflict, span, "ambiguous default instances satisfy trait constraint; use 'using' to select one");
        return null;
    }
    if (emit_error) self.addError(.type_mismatch, span, "no matching default instance found for trait constraint");
    return null;
}


pub fn checkTraitLawsWellTyped(self: *Analyzer, span: ast.Span, tr: anytype) std.mem.Allocator.Error!void {
    _ = span;
    const tidx = self.findTraitInModule(self.current_module_id, tr.name.slice(self.source)) orelse return;
    const tdef = self.trait_defs.items[tidx];
    const prev_constraints = self.active_constraints;
    const hkt_mark = self.active_hkt_params.items.len;
    for (tdef.params) |tp| {
        if (tp.arity >= 1) try self.active_hkt_params.append(self.alloc, tp.name);
    }
    var cs_buf: [1]ResolvedConstraint = undefined;
    const p_args = try self.alloc.alloc(*const Ty, tdef.params.len);
    const p_hkts = try self.alloc.alloc(?[]const u8, tdef.params.len);
    for (tdef.params, 0..) |tp, pi| {
        p_args[pi] = try self.allocTy(.{ .type_var = tp.name });
        p_hkts[pi] = if (tp.arity >= 1) tp.name else null;
    }
    cs_buf[0] = .{ .trait_idx = tidx, .args = p_args, .hkt_arg_names = p_hkts };
    self.active_constraints = &cs_buf;
    defer {
        self.active_constraints = prev_constraints;
        self.active_hkt_params.shrinkRetainingCapacity(hkt_mark);
    }

    for (tr.laws) |lw| {
        try self.pushScope();
        defer self.popScope();
        for (lw.params) |p| {
            const pty = if (p.ty) |t| try self.resolveType(t) else try self.allocTy(.err);
            try self.scopes.append(self.alloc, .{
                .name = p.name.slice(self.source),
                .ty = pty,
                .range = pty.rangeOf(),
                .mutable = p.mutable,
                .moved = false,
                .authorized_paths = null,
                .decl_span = p.span,
            });
        }
        for (lw.clauses) |cl| {
            switch (cl) {
                .when => |wh| _ = try self.checkExpr(wh.expr, try self.allocTy(.bool)),
                .always => |a| _ = try self.checkExpr(a.expr, try self.allocTy(.bool)),
                .never => |n| _ = try self.checkExpr(n.expr, try self.allocTy(.bool)),
                .expr => |e| _ = try self.checkExpr(e.expr, try self.allocTy(.bool)),
                .preserves => {},
            }
        }
    }
}


pub fn checkInstanceBodies(self: *Analyzer, span: ast.Span, inst_ast: anytype) std.mem.Allocator.Error!void {
    _ = span;
    var matched_inst: ?*const InstanceDef = null;
    for (self.instance_defs.items) |*id| {
        if (id.module_id == self.current_module_id and id.decl_ast == .instance_decl and id.span.start == self.findDeclStartByAst(inst_ast)) {
            matched_inst = id;
            break;
        }
    }
    const idef = matched_inst orelse return;
    if (idef.is_external_rust) return;

    const prev_constraints = self.active_constraints;
    const hkt_mark = self.active_hkt_params.items.len;
    self.active_constraints = idef.constraints;
    for (idef.hkt_params) |hp| try self.active_hkt_params.append(self.alloc, hp);
    defer {
        self.active_constraints = prev_constraints;
        self.active_hkt_params.shrinkRetainingCapacity(hkt_mark);
    }

    for (idef.methods) |cm| {
        const im = cm.ast_method orelse continue;
        try self.pushScope();
        defer self.popScope();

        for (im.params, 0..) |p, pi| {
            const pty = if (pi < cm.params.len) cm.params[pi] else try self.allocTy(.err);
            try self.scopes.append(self.alloc, .{
                .name = p.name.slice(self.source),
                .ty = pty,
                .range = pty.rangeOf(),
                .mutable = p.mutable,
                .moved = false,
                .authorized_paths = null,
                .decl_span = p.span,
                .is_param = true,
                .param_index = pi,
            });
        }

        const prev_ret = self.current_fn_ret;
        self.current_fn_ret = cm.ret;
        defer self.current_fn_ret = prev_ret;

        const body_res = try self.checkBlock(&im.body, cm.ret, im.ret != null);
        if (!cm.ret.eql(.unit) and (im.body.tail != null or im.body.stmts.len == 0)) {
            try self.checkAssignmentValue(im.body.span, cm.ret, body_res);
        }
    }
}


pub fn isHKTActive(self: *const Analyzer, name: []const u8) bool {
    for (self.active_hkt_params.items) |h| {
        if (std.mem.eql(u8, h, name)) return true;
    }
    return false;
}


pub fn resolveBrandForConstraints(self: *Analyzer, cs: []const ResolvedConstraint, subst: *const std.StringHashMapUnmanaged(*const Ty), span: ast.Span) ?[]const u8 {
    if (cs.len == 0) return null;
    const c = cs[0];
    var sub_args = self.alloc.alloc(*const Ty, c.args.len) catch return null;
    for (c.args, 0..) |a, i| {
        sub_args[i] = self.substituteType(a, subst) catch a;
    }
    const w = self.resolveTraitWitness(c.trait_idx, sub_args, c.hkt_arg_names, span, false) orelse return null;
    return switch (w) {
        .concrete => |cw| self.instance_defs.items[cw.inst_idx].name,
        .param => |pidx| std.fmt.allocPrint(self.alloc, "__param_{d}", .{pidx}) catch null,
    };
}


pub fn makeAppliedOrNominal(
    self: *Analyzer,
    kind: @TypeOf(@as(Ty, undefined).applied).AppliedKind,
    idx: usize,
    raw_args: []const *const ast.TypeExpr,
    tparams: []const []const u8,
    cs: []const ResolvedConstraint,
    span: ast.Span,
) std.mem.Allocator.Error!*const Ty {
    if (raw_args.len == 0 and tparams.len == 0 and cs.len == 0) {
        return switch (kind) {
            .record => try self.allocTy(.{ .record = idx }),
            .adt => try self.allocTy(.{ .adt = idx }),
            .opaque_ty => try self.allocTy(.{ .opaque_ty = idx }),
        };
    }
    const args = try self.alloc.alloc(*const Ty, raw_args.len);
    var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
    for (raw_args, 0..) |ra, i| {
        args[i] = try self.resolveType(ra);
        if (i < tparams.len) try subst.put(self.alloc, tparams[i], args[i]);
    }
    const brand = self.resolveBrandForConstraints(cs, &subst, span);
    return try self.allocTy(.{ .applied = .{
        .kind = kind,
        .decl_idx = idx,
        .args = args,
        .brand_inst = brand,
    } });
}


pub fn pushUsingInstances(self: *Analyzer, span: ast.Span, inst_paths: []const []const ast.Span) std.mem.Allocator.Error!bool {
    var resolved: std.ArrayList(usize) = .empty;
    for (inst_paths) |path| {
        if (path.len == 0) continue;
        const tail_name = path[path.len - 1].slice(self.source);
        var found: ?usize = null;
        if (path.len >= 2) {
            const qual = path[0].slice(self.source);
            if (self.resolveImportedModule(self.current_module_id, qual)) |tmod| {
                for (self.instance_defs.items, 0..) |id, ii| {
                    if (id.module_id == tmod and std.mem.eql(u8, id.local_name, tail_name)) {
                        if (!id.is_pub and tmod != self.current_module_id) {
                            self.addError(.visibility_error, path[path.len - 1], "cannot use private instance from imported module");
                        }
                        found = ii;
                        break;
                    }
                }
            }
        } else {
            for (self.instance_defs.items, 0..) |id, ii| {
                if (id.module_id == self.current_module_id and std.mem.eql(u8, id.local_name, tail_name)) {
                    found = ii;
                    break;
                }
            }
            if (found == null) {
                if (self.memberImportTarget(self.current_module_id, tail_name)) |tmod| {
                    for (self.instance_defs.items, 0..) |id, ii| {
                        if (id.module_id == tmod and std.mem.eql(u8, id.local_name, tail_name)) {
                            if (!id.is_pub and tmod != self.current_module_id) {
                                self.addError(.visibility_error, path[0], "cannot use private instance from imported module");
                            }
                            found = ii;
                            break;
                        }
                    }
                }
            }
            if (found == null and self.module_slices.len == 0) {
                found = self.findInstanceIndex(tail_name);
            }
        }
        if (found) |ii| {
            try resolved.append(self.alloc, ii);
        } else {
            self.addError(.unknown_ident, span, "unknown trait instance in 'using' clause");
        }
    }
    try self.active_using_stack.append(self.alloc, try resolved.toOwnedSlice(self.alloc));
    return true;
}


pub fn checkPipeline(
    self: *Analyzer,
    full_expr: *const ast.Expr,
    left: *const ast.Expr,
    right: *const ast.Expr,
    expected: ?*const Ty,
) std.mem.Allocator.Error!ExprResult {
    _ = full_expr;
    const left_res = try self.checkExpr(left, null);
    if (right.* == .using_expr) {
        const ue = right.using_expr;
        const pushed = try self.pushUsingInstances(ue.span, ue.instances);
        defer if (pushed) {
            _ = self.active_using_stack.pop();
        };
        if (ue.target.* == .call) {
            const cr = try self.checkCall(ue.target, ue.target.call.span, ue.target.call.callee, ue.target.call.args, left_res, left, expected);
            try self.expr_types.put(self.alloc, ue.target, cr.ty);
            try self.expr_types.put(self.alloc, right, cr.ty);
            return cr;
        }
        const ur = try self.checkExpr(ue.target, expected);
        try self.expr_types.put(self.alloc, right, ur.ty);
        return ur;
    }
    if (right.* == .call) {
        const call_res = try self.checkCall(right, right.call.span, right.call.callee, right.call.args, left_res, left, expected);
        try self.expr_types.put(self.alloc, right, call_res.ty);
        return call_res;
    }
    return try self.checkExpr(right, expected);
}


pub fn checkMapperFnArg(
    self: *Analyzer,
    span: ast.Span,
    arg_expr: *const ast.Expr,
    in_ty: *const Ty,
    expected_out: ?*const Ty,
) std.mem.Allocator.Error!*const Ty {
    if (arg_expr.* == .lambda) {
        const lam = arg_expr.lambda;
        const res = try self.checkExprInnerLambdaWithHint(&lam, in_ty, expected_out);
        try self.expr_types.put(self.alloc, arg_expr, res.ty);
        return res.ty.fn_ty.ret;
    }
    const res = try self.checkExpr(arg_expr, null);
    if (res.ty.* == .fn_ty) {
        if (arg_expr.* == .ident and res.ty.fn_ty.is_once) {
            if (self.lookupVar(arg_expr.ident.slice(self.source))) |vb| {
                vb.moved = true;
            }
        }
        if (res.ty.fn_ty.params.len >= 1) {
            try self.checkAssignmentValue(span, res.ty.fn_ty.params[0], .{ .ty = in_ty, .range = in_ty.rangeOf() });
        }
        return res.ty.fn_ty.ret;
    }
    if (res.ty.* != .err) {
        self.addError(.type_mismatch, span, "combinator expected a function or lambda argument");
    }
    return try self.allocTy(.err);
}


pub fn checkExprInnerLambdaWithHint(
    self: *Analyzer,
    lam: anytype,
    param0_ty: *const Ty,
    ret_hint: ?*const Ty,
) std.mem.Allocator.Error!ExprResult {
    const outer_scope_end = self.scopes.items.len;
    var free_refs: std.ArrayList(FreeVarRef) = .empty;
    try self.collectFreeRefsBlock(&lam.body, &free_refs);
    var captured_indices: std.ArrayList(usize) = .empty;
    var seen_outer = std.AutoHashMapUnmanaged(usize, void).empty;
    for (free_refs.items) |fref| {
        var is_param_shadow = false;
        for (lam.params) |lp| {
            if (std.mem.eql(u8, lp.name.slice(self.source), fref.name)) {
                is_param_shadow = true;
                break;
            }
        }
        if (is_param_shadow) continue;
        var si = outer_scope_end;
        while (si > 0) {
            si -= 1;
            const ob = &self.scopes.items[si];
            if (std.mem.eql(u8, ob.name, fref.name)) {
                if (!seen_outer.contains(si)) {
                    try seen_outer.put(self.alloc, si, {});
                    if (!ob.ty.isCopyable()) {
                        if (ob.moved) {
                            self.addError(.use_after_move, fref.span, "use of moved affine resource in closure capture");
                        } else if (!lam.is_once and !(self.in_scoped_callback_arg and (ob.ty.* == .view or ob.ty.* == .slice or ob.ty.* == .path_borrow or ob.ty.* == .collection or ob.ty.* == .vec))) {
                            self.addError(.affine_capture, fref.span, "reusable 'fn' closure cannot capture affine resource; use 'once fn'");
                        }
                        try captured_indices.append(self.alloc, si);
                    }
                }
                break;
            }
        }
    }
    try self.pushScope();
    defer self.popScope();
    const ps = try self.alloc.alloc(*const Ty, lam.params.len);
    for (lam.params, 0..) |p, pi| {
        const pty = if (p.ty) |t|
            try self.resolveType(t)
        else if (pi == 0)
            param0_ty
        else
            try self.allocTy(.err);
        ps[pi] = pty;
        try self.scopes.append(self.alloc, .{
            .name = p.name.slice(self.source),
            .ty = pty,
            .range = pty.rangeOf(),
            .mutable = p.mutable,
            .moved = false,
            .authorized_paths = null,
            .decl_span = p.span,
        });
    }
    const ret_exp: ?*const Ty = if (lam.ret) |rt| try self.resolveType(rt) else ret_hint;
    const saved_lam_dec = self.current_fn_decreases;
    self.current_fn_decreases = null;
    defer self.current_fn_decreases = saved_lam_dec;
    const body_res = try self.checkBlock(&lam.body, ret_exp, ret_exp != null);
    if (ret_exp) |re| {
        if (re.* != .unit or lam.body.tail != null) {
            try self.checkAssignmentValue(lam.body.span, re, body_res);
        }
    }
    const ret = ret_exp orelse try self.finalizeInferredType(lam.body.span, body_res);
    if (lam.is_once) {
        for (captured_indices.items) |idx| self.scopes.items[idx].moved = true;
    }
    return .{ .ty = try self.allocTy(.{ .fn_ty = .{ .params = ps, .ret = ret, .is_once = lam.is_once } }), .range = null };
}


pub fn hktNameFromTy(self: *const Analyzer, ty: *const Ty) ?[]const u8 {
    return switch (ty.*) {
        .option => "Option",
        .applied => |ap| switch (ap.kind) {
            .record => self.record_defs.items[ap.decl_idx].name,
            .adt => self.adt_defs.items[ap.decl_idx].name,
            .opaque_ty => self.opaque_defs.items[ap.decl_idx].name,
        },
        .hkt_app => |ha| ha.ctor,
        else => null,
    };
}


pub fn instantiateReturnBrand(self: *Analyzer, ty: *const Ty, witnesses: []const ResolvedWitness) std.mem.Allocator.Error!*const Ty {
    if (witnesses.len == 0) return ty;
    if (ty.* == .applied) {
        const ap = ty.applied;
        var new_brand = ap.brand_inst;
        var changed = false;
        if (ap.brand_inst) |b| {
            if (std.mem.startsWith(u8, b, "__param_")) {
                const pidx = std.fmt.parseInt(usize, b["__param_".len..], 10) catch null;
                if (pidx) |pi| {
                    if (pi < witnesses.len) {
                        new_brand = switch (witnesses[pi]) {
                            .concrete => |cw| self.instance_defs.items[cw.inst_idx].name,
                            .param => |op| try std.fmt.allocPrint(self.alloc, "__param_{d}", .{op}),
                        };
                        changed = true;
                    }
                }
            }
        }
        if (changed) {
            return try self.allocTy(.{ .applied = .{
                .kind = ap.kind,
                .decl_idx = ap.decl_idx,
                .args = ap.args,
                .brand_inst = new_brand,
            } });
        }
    }
    return ty;
}


pub fn resolveConstraintsList(
    self: *Analyzer,
    cs: []const ResolvedConstraint,
    subst: *const std.StringHashMapUnmanaged(*const Ty),
    span: ast.Span,
) std.mem.Allocator.Error![]const ResolvedWitness {
    var out: std.ArrayList(ResolvedWitness) = .empty;
    for (cs) |rc| {
        const tr = self.trait_defs.items[rc.trait_idx];
        var sub_args = try self.alloc.alloc(*const Ty, rc.args.len);
        var sub_hkts = try self.alloc.alloc(?[]const u8, rc.args.len);
        for (rc.args, 0..) |ca, ci| {
            sub_args[ci] = try self.substituteType(ca, subst);
            const raw_h = if (ci < rc.hkt_arg_names.len) rc.hkt_arg_names[ci] else null;
            if (ci < tr.params.len and tr.params[ci].arity >= 1 and raw_h != null) {
                const hkey = try std.fmt.allocPrint(self.alloc, "__hkt__{s}", .{raw_h.?});
                if (subst.get(hkey)) |bound_ty| {
                    sub_hkts[ci] = self.hktNameFromTy(bound_ty) orelse raw_h.?;
                } else {
                    sub_hkts[ci] = raw_h.?;
                }
            } else {
                sub_hkts[ci] = raw_h;
            }
        }
        if (self.resolveTraitWitness(rc.trait_idx, sub_args, sub_hkts, span, true)) |w| {
            try out.append(self.alloc, w);
        }
    }
    return try out.toOwnedSlice(self.alloc);
}


pub fn findTraitMethodCandidate(self: *const Analyzer, cname: []const u8, total_args: usize) ?struct { trait_idx: usize, method: TraitMethodDef } {
    for (self.trait_defs.items, 0..) |tr, ti| {
        if (self.module_slices.len > 0 and tr.module_id != self.current_module_id and !tr.is_pub) {
            if (self.memberImportTarget(self.current_module_id, tr.local_name) == null) continue;
        }
        for (tr.methods) |m| {
            if (std.mem.eql(u8, m.name, cname) and m.params.len == total_args) {
                return .{ .trait_idx = ti, .method = m };
            }
        }
    }
    return null;
}


pub fn tryCheckTraitMethodCall(
    self: *Analyzer,
    call_expr: *const ast.Expr,
    span: ast.Span,
    cname: []const u8,
    args: []const ast.CallArg,
    piped_recv: ?ExprResult,
    expected: ?*const Ty,
) std.mem.Allocator.Error!?ExprResult {
    const recv_off: usize = if (piped_recv != null) 1 else 0;
    const cand = self.findTraitMethodCandidate(cname, args.len + recv_off) orelse return null;
    const tr = self.trait_defs.items[cand.trait_idx];
    const m = cand.method;

    var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
    if (expected) |exp| {
        if (exp.* != .err) {
            _ = self.unifyType(m.ret, exp, &subst) catch false;
        }
    }
    if (piped_recv) |pr| {
        if (m.params.len > 0) {
            if (!try self.unifyType(m.params[0], pr.ty, &subst)) {
                self.addError(.type_mismatch, span, "trait method receiver type mismatch");
            }
        }
    }
    for (args, 0..) |arg, ai| {
        const pidx = ai + recv_off;
        const raw_p = m.params[pidx];
        const ep_sub = try self.substituteType(raw_p, &subst);
        const has_free = containsUnresolvedTypeVar(ep_sub, &subst);
        const ar = try self.checkExpr(arg.value, if (has_free) null else ep_sub);
        const final_ar_ty = if (has_free) try self.finalizeInferredType(arg.value.getSpan(), ar) else ar.ty;
        if (!try self.unifyType(raw_p, final_ar_ty, &subst)) {
            self.addError(.type_mismatch, arg.span, "trait method argument type mismatch");
        }
    }

    const t_args = try self.alloc.alloc(*const Ty, tr.params.len);
    const t_hkts = try self.alloc.alloc(?[]const u8, tr.params.len);
    for (tr.params, 0..) |tp, pi| {
        if (tp.arity >= 1) {
            const hkey = try std.fmt.allocPrint(self.alloc, "__hkt__{s}", .{tp.name});
            if (subst.get(hkey)) |hty| {
                t_hkts[pi] = self.hktNameFromTy(hty);
            } else {
                t_hkts[pi] = if (self.isHKTActive(tp.name)) tp.name else null;
            }
            t_args[pi] = try self.allocTy(.{ .type_var = tp.name });
        } else {
            t_hkts[pi] = null;
            t_args[pi] = subst.get(tp.name) orelse try self.allocTy(.{ .type_var = tp.name });
        }
    }

    const witness_opt = self.resolveTraitWitness(cand.trait_idx, t_args, t_hkts, span, true);
    if (witness_opt) |w| {
        const m_targs = try self.alloc.alloc(*const Ty, m.type_params.len);
        for (m.type_params, 0..) |tp, ti| {
            m_targs[ti] = subst.get(tp) orelse try self.allocTy(.{ .type_var = tp });
        }
        const empty_ws: []const ResolvedWitness = &.{};
        try self.call_trait_resolutions.put(self.alloc, call_expr, .{
            .kind = .{ .trait_method = .{ .method_name = m.name, .witness = w } },
            .witnesses = empty_ws,
            .type_args = m_targs,
        });
    }
    const ret_ty = try self.substituteType(m.ret, &subst);
    return .{ .ty = ret_ty, .range = ret_ty.rangeOf() };
}


pub fn checkInstanceLaws(
    self: *Analyzer,
    mod_fns: []const law_verifier.FnAstEntry,
    rec_infos: []const law_verifier.RecordAstInfo,
) std.mem.Allocator.Error!void {
    const dummy2 = try self.alloc.alloc(ast.Param, 2);
    @memset(dummy2, ast.Param{ .span = .{ .start = 0, .end = 0 }, .label = null, .mutable = false, .name = .{ .start = 0, .end = 0 }, .ty = null });
    const empty_blk = ast.Block{ .span = .{ .start = 0, .end = 0 }, .attrs = &.{}, .stmts = &.{}, .tail = null };

    for (self.instance_defs.items) |inst| {
        if (inst.is_external_rust or inst.type_params.len > 0) {
            var required: std.ArrayList(TraitLawDef) = .empty;
            try self.collectTraitAndSuperLaws(inst.trait_idx, &required);
            for (required.items) |entry| {
                const name = try std.fmt.allocPrint(self.alloc, "{s}.{s}", .{ inst.name, entry.law.name.slice(self.source) });
                const clauses = try self.alloc.alloc(CheckedLawClause, entry.law.clauses.len);
                for (entry.law.clauses, clauses) |clause, *evidence| evidence.* = CheckedLawClause.init(clause);
                try self.finishLaw(name, inst.span, clauses, &.{});
            }
            continue;
        }

        var inst_fns: std.ArrayList(law_verifier.FnAstEntry) = .empty;
        for (inst.methods) |cm| {
            if (cm.ast_method) |im| {
                try inst_fns.append(self.alloc, .{
                    .name = cm.local_name,
                    .params = im.params,
                    .body = im.body,
                    .synth = cm.synth,
                });
            } else if (cm.synth != .none) {
                try inst_fns.append(self.alloc, .{
                    .name = cm.local_name,
                    .params = dummy2,
                    .body = empty_blk,
                    .synth = cm.synth,
                });
            }
        }
        for (mod_fns) |mf| try inst_fns.append(self.alloc, mf);
        const all_fns = try inst_fns.toOwnedSlice(self.alloc);

        var all_laws: std.ArrayList(TraitLawDef) = .empty;
        try self.collectTraitAndSuperLaws(inst.trait_idx, &all_laws);
        const subst = try self.buildTraitSubstMap(inst.trait_idx, inst.target_tys, inst.target_hkt_names);

        const tdef_main = self.trait_defs.items[inst.trait_idx];
        const hkt_mark = self.active_hkt_params.items.len;
        for (tdef_main.params) |tp| {
            if (tp.arity >= 1) try self.active_hkt_params.append(self.alloc, tp.name);
        }
        defer self.active_hkt_params.shrinkRetainingCapacity(hkt_mark);

        for (all_laws.items) |tlw| {
            const lw = tlw.law;
            const lname = try std.fmt.allocPrint(self.alloc, "{s}.{s}", .{ inst.name, lw.name.slice(self.source) });
            var param_domains = try self.alloc.alloc(law_verifier.LawParamDomain, lw.params.len);
            var sym_ctx = law_verifier.SymCtx{
                .alloc = self.alloc,
                .source = self.source,
                .fns = all_fns,
                .resolved_calls = null,
            };
            for (lw.params, 0..) |p, pi| {
                const raw_pty = if (p.ty) |t| try self.resolveType(t) else try self.allocTy(.err);
                const sub_pty = try self.substituteType(raw_pty, &subst);
                const pname = p.name.slice(self.source);
                param_domains[pi] = try self.tyToParamDomain(pname, sub_pty);
                const nn = if (isTyNonNegativeNat(sub_pty)) |nni| nni.non_neg else false;
                _ = sym_ctx.bindVar(pname, nn);
            }

            var guards_ast: std.ArrayList(*const ast.Expr) = .empty;
            var sym_certs: std.ArrayList(law_verifier.SymbolicLawCert) = .empty;
            const clauses = try self.alloc.alloc(CheckedLawClause, lw.clauses.len);

            for (lw.clauses, 0..) |cl, ci| {
                const evidence = &clauses[ci];
                evidence.* = CheckedLawClause.init(cl);
                switch (cl) {
                    .when => |wh| try guards_ast.append(self.alloc, wh.expr),
                    .always, .never, .expr => {
                        const is_never = (cl == .never);
                        const cl_span = switch (cl) {
                            .always => |a| a.span,
                            .never => |n| n.span,
                            .expr => |e| e.span,
                            else => unreachable,
                        };
                        const goal_expr = switch (cl) {
                            .always => |a| a.expr,
                            .never => |n| n.expr,
                            .expr => |e| e.expr,
                            else => unreachable,
                        };
                        if (law_verifier.tryProveSymbolicClause(self.alloc, &sym_ctx, guards_ast.items, goal_expr, is_never)) |sym_ok| {
                            evidence.verdict = .proved_tier2_symbolic;
                            evidence.detail = "Tier 2 (symbolic auto-prover)";
                            const cert_name = if (lw.clauses.len <= 1)
                                lname
                            else
                                try std.fmt.allocPrint(self.alloc, "{s}__c{d}", .{ lname, ci });
                            evidence.certificate = cert_name;
                            try sym_certs.append(self.alloc, .{
                                .name = cert_name,
                                .kind = if (is_never) .never else .always,
                                .hyps = sym_ok.hyps,
                                .goal = sym_ok.goal,
                                .is_trait_law = true,
                            });
                            continue;
                        }
                        switch (law_verifier.runTier1ClauseResolved(self.alloc, self.source, all_fns, rec_infos, null, param_domains, guards_ast.items, goal_expr, is_never, &self.expr_types)) {
                            .proved_exhaustive => |states| {
                                evidence.verdict = .proved_tier1_exhaustive;
                                evidence.detail = try std.fmt.allocPrint(self.alloc, "Tier 1 (exhaustive, {d} states)", .{states});
                            },
                            .falsified => |witness| {
                                evidence.verdict = .falsified;
                                evidence.counterexample = witness;
                                evidence.detail = witness;
                                const msg = try std.fmt.allocPrint(self.alloc, "instance '{s}' violates trait law '{s}' at {s}", .{ inst.local_name, lw.name.slice(self.source), witness });
                                self.addError(.law_violation, inst.span, msg);
                                _ = cl_span;
                            },
                            .inconclusive => {},
                        }
                    },
                    .preserves => {
                        evidence.detail = "trait instance preserves checking is unsupported";
                    },
                }
            }

            try self.finishLaw(lname, inst.span, clauses, try sym_certs.toOwnedSlice(self.alloc));
        }
    }
}

pub const IntervalTruth = enum {
    always_true,
    always_false,
    can_fail,
    unknown,
};


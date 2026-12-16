const std = @import("std");
const lexer = @import("../frontend/lexer.zig");
const ast = @import("../frontend/ast.zig");
const int_range = @import("int_range.zig");
const layout = @import("layout.zig");
const law_verifier = @import("../verify/law_verifier.zig");
const rust_lift = @import("../interop/rust_lift.zig");
const types = @import("types.zig");
const traits_mod = @import("traits.zig");
const ffi_mod = @import("ffi.zig");
const borrow_mod = @import("borrow.zig");
const expr_mod = @import("expr.zig");
const recursion = @import("recursion.zig");

const IntType = types.IntType;
const IntRange = types.IntRange;
const ModuleSliceInfo = types.ModuleSliceInfo;
const SemaDiagnostic = types.SemaDiagnostic;
const FnTy = types.FnTy;
const Ty = types.Ty;
const CheckedField = types.CheckedField;
const CheckedRecord = types.CheckedRecord;
const CheckedADTVariant = types.CheckedADTVariant;
const CheckedADT = types.CheckedADT;
const CheckedCollection = types.CheckedCollection;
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
const CheckedFunction = types.CheckedFunction;
const CheckedTraitParam = types.CheckedTraitParam;
const ResolvedConstraint = types.ResolvedConstraint;
const CheckedTraitMethod = types.CheckedTraitMethod;
const CheckedTraitLaw = types.CheckedTraitLaw;
const CheckedTrait = types.CheckedTrait;
const CheckedInstanceMethod = types.CheckedInstanceMethod;
const CheckedInstance = types.CheckedInstance;
const ForeignContract = types.ForeignContract;
const ResolvedWitness = types.ResolvedWitness;
const CallTraitResolution = types.CallTraitResolution;
const LawVerdict = types.LawVerdict;
const CheckedLawClause = types.CheckedLawClause;
const CheckedLaw = types.CheckedLaw;
const StdIntrinsicKind = types.StdIntrinsicKind;
const StdIntrinsicCall = types.StdIntrinsicCall;
const PoolIntrinsicCall = types.PoolIntrinsicCall;
const CheckedModule = types.CheckedModule;

pub const ParamFieldEffect = struct {
    param_idx: usize,
    record_idx: usize,
    field_idx: usize,
};

pub const CallLink = struct {
    caller_param: usize,
    callee_idx: usize,
    callee_param: usize,
};

pub const FnSig = struct {
    name: []const u8,
    local_name: []const u8,
    module_id: usize = 0,
    is_pub: bool = true,
    span: ast.Span,
    type_params: []const []const u8 = &.{},
    hkt_params: []const []const u8 = &.{},
    constraints: []const ResolvedConstraint = &.{},
    params: []const *const Ty,
    param_auths: []const ?[]const usize,
    ret: *const Ty,
    target_record: ?usize,
    is_extern: bool,
    has_body: bool = true,
    rust_target: ?[]const u8 = null,
    rust_sym: ?[]const u8 = null,
    decl_index: ?usize,
    param_reads: std.ArrayList(ParamFieldEffect) = .empty,
    param_writes: std.ArrayList(ParamFieldEffect) = .empty,
    call_links: std.ArrayList(CallLink) = .empty,
    measured_byte_body: bool = false,
    recursive_byte_needs_finite: bool = false,
    has_recursive_forward_call: bool = false,
    recursive_byte_edges: std.ArrayList(recursion.Edge) = .empty,
    returned_origin: ?usize = null,
    returned_origins_mask: u64 = 0,
    returned_fields: []const ParamFieldEffect = &.{},
};

pub const TraitMethodDef = struct {
    name: []const u8,
    sig: ast.TraitMethodSig,
    param_names: []const []const u8,
    params: []const *const Ty,
    ret: *const Ty,
    type_params: []const []const u8,
};

pub const TraitLawDef = struct {
    law: ast.TraitLaw,
    owner_trait_idx: usize,
};

pub const TraitDef = struct {
    name: []const u8,
    local_name: []const u8,
    module_id: usize = 0,
    is_pub: bool = true,
    span: ast.Span,
    decl_ast: ast.Decl.Kind,
    params: []const CheckedTraitParam,
    supers: []const ResolvedConstraint,
    methods: []const TraitMethodDef,
    laws: []const ast.TraitLaw,
};

pub const InstanceDef = struct {
    name: []const u8,
    local_name: []const u8,
    module_id: usize = 0,
    is_pub: bool = true,
    is_default: bool = false,
    is_external_rust: bool = false,
    rust_target: ?[]const u8 = null,
    rust_sym: ?[]const u8 = null,
    span: ast.Span,
    decl_ast: ast.Decl.Kind,
    trait_idx: usize,
    target_tys: []const *const Ty,
    target_hkt_names: []const ?[]const u8,
    type_params: []const []const u8,
    hkt_params: []const []const u8,
    constraints: []const ResolvedConstraint,
    methods: []const CheckedInstanceMethod,
};

pub const ConstEntry = struct {
    name: []const u8,
    local_name: []const u8,
    module_id: usize = 0,
    is_pub: bool = true,
    ty: *const Ty,
    range: ?IntRange,
};

pub const OpaqueDef = struct {
    name: []const u8,
    local_name: []const u8,
    module_id: usize = 0,
    is_pub: bool = true,
};

pub const TypeAliasEntry = struct {
    name: []const u8,
    local_name: []const u8,
    module_id: usize = 0,
    is_pub: bool = true,
    ty: *const Ty,
};

pub const ModuleAliasImport = struct {
    importer_mod: usize,
    alias: []const u8,
    target_mod: usize,
};

pub const MemberImport = struct {
    importer_mod: usize,
    member_name: []const u8,
    target_mod: usize,
    span: ast.Span,
};

pub const Binding = struct {
    name: []const u8,
    ty: *const Ty,
    range: ?IntRange,
    mutable: bool,
    moved: bool,
    explicitly_moved: bool = false,
    authorized_paths: ?[]const usize,
    decl_span: ast.Span,
    ssa_version: u32 = 0,
    is_param: bool = false,
    param_index: ?usize = null,
    view_id: ?usize = null,
    view_root: ?[]const u8 = null,
    view_record_idx: ?usize = null,
    view_field_idx: ?usize = null,
    view_index_key: ?AccessIndex = null,
    view_is_caller_rooted: bool = false,
    known_variant: ?[]const u8 = null,
    known_collection_len: ?usize = null,
    known_vec_len: ?usize = null,
    known_vec_cap: ?usize = null,
};

pub const CaseCaptureCheck = struct {
    first_arm_binding: usize,
    capture: ?ast.Span = null,
    parent: ?*CaseCaptureCheck,
};

pub const ActiveView = struct {
    id: usize,
    binding_name: ?[]const u8,
    root_name: []const u8,
    root_decl_start: ?usize = null,
    record_idx: ?usize,
    field_idx: ?usize,
    index_key: ?AccessIndex,
    perm: BorrowPerm,
    active: bool = true,
    is_sentinel: bool = false,
    in_trace: bool = false,
    frozen_by: ?usize = null,
    parent_view_id: ?usize = null,
    // Alternate roots of the same returned scalar view share its lifetime.
    returned_group: ?usize = null,
};

pub const AccessRecord = struct {
    root_name: []const u8,
    root_decl_start: ?usize = null,
    record_idx: ?usize,
    field_idx: ?usize,
    index_key: ?AccessIndex = null,
    is_write: bool,
    write_val: u8 = 1,
    span: ast.Span,
};

pub const ExprResult = struct {
    ty: *const Ty,
    range: ?IntRange,
    unsized_literal: ?struct { negative: bool, mag: u128 } = null,
};


pub const Analyzer = struct {
    alloc: std.mem.Allocator,
    source: [:0]const u8,
    module: *const ast.Module,
    diagnostics: *std.ArrayList(SemaDiagnostic),

    record_defs: std.ArrayList(RecordDef),
    adt_defs: std.ArrayList(ADTDef),
    opaque_defs: std.ArrayList(OpaqueDef),
    type_alias_entries: std.ArrayList(TypeAliasEntry),
    type_aliases: std.StringHashMapUnmanaged(*const Ty),
    fn_sigs: std.ArrayList(FnSig),
    const_map: std.StringHashMapUnmanaged(ConstEntry),
    const_list: std.ArrayList(ConstEntry) = .empty,
    module_slices: []const ModuleSliceInfo = &.{},
    entry_module_id: usize = 0,
    current_module_id: usize = 0,
    alias_imports: std.ArrayList(ModuleAliasImport) = .empty,
    member_imports: std.ArrayList(MemberImport) = .empty,
    namespace_modules: std.AutoHashMapUnmanaged(usize, []const u8) = .empty,
    use_law_selectors: std.ArrayList(UseLawSelector) = .empty,
    use_laws_linked: bool = false,
    decl_canonical_names: std.AutoHashMapUnmanaged(usize, []const u8) = .empty,
    resolved_fn_calls: std.AutoHashMapUnmanaged(*const ast.Expr, []const u8) = .empty,
    resolved_idents: std.AutoHashMapUnmanaged(*const ast.Expr, []const u8) = .empty,
    resolved_records: std.AutoHashMapUnmanaged(*const ast.Expr, usize) = .empty,

    scopes: std.ArrayList(Binding),
    field_ranges: std.ArrayListUnmanaged(FieldRangeEntry) = .empty,
    scope_marks: std.ArrayList(usize),
    active_views: std.ArrayList(ActiveView),
    view_marks: std.ArrayList(usize),
    order_facts: std.ArrayList(OrderFact),
    order_fact_marks: std.ArrayList(usize),
    current_accesses: ?*std.ArrayList(AccessRecord),
    current_perm_trace: ?*std.ArrayList(PermTraceOp),
    current_disjoint_certs: ?*std.ArrayList(DisjointCertEmit),
    current_fork_certs: ?*std.ArrayList(ForkCertEmit) = null,
    next_view_id: usize = 0,
    next_ssa_version: u32 = 1,
    inferred_return_origins_mask: u64 = 0,
    branch_depth: usize = 0,
    suppress_index_access: bool = false,
    user_rust_source: ?[]const u8 = null,
    in_projection_base: bool = false,
    in_dead_branch: bool = false,
    in_scoped_callback_arg: bool = false,
    case_capture_check: ?*CaseCaptureCheck = null,
    pending_write_val: u8 = 1,
    active_fork_start: ?usize = null,

    checked_collections: std.ArrayList(CheckedCollection),
    checked_dyn_vecs: std.ArrayList(CheckedCollection) = .empty,
    checked_functions: std.ArrayList(CheckedFunction),
    checked_laws: std.ArrayList(CheckedLaw),

    expr_types: std.AutoHashMapUnmanaged(*const ast.Expr, *const Ty),
    let_types: std.AutoHashMapUnmanaged(usize, *const Ty),
    const_types: std.StringHashMapUnmanaged(*const Ty),
    call_type_args: std.AutoHashMapUnmanaged(*const ast.Expr, []const *const Ty) = .empty,
    std_intrinsic_calls: std.AutoHashMapUnmanaged(*const ast.Expr, StdIntrinsicCall) = .empty,
    pool_intrinsic_calls: std.AutoHashMapUnmanaged(*const ast.Expr, PoolIntrinsicCall) = .empty,
    pool_projections: std.AutoHashMapUnmanaged(*const ast.Expr, types.PoolProjection) = .empty,
    inlined_rust_cbs: []const rust_lift.InlinedRustCbSpec = &.{},
    utf8_rust_strs: []const rust_lift.Utf8VerifiedStrSpec = &.{},
    trait_defs: std.ArrayList(TraitDef) = .empty,
    instance_defs: std.ArrayList(InstanceDef) = .empty,
    container_dictionary_checks: std.ArrayList(struct {
        name: []const u8,
        key: *const Ty,
        span: ast.Span,
    }) = .empty,
    container_dictionaries: std.ArrayList(types.ContainerDictionary) = .empty,
    trait_resolution_depth: usize = 0,
    foreign_contracts: std.ArrayList(ForeignContract) = .empty,
    type_decl_params: std.AutoHashMapUnmanaged(usize, []const []const u8) = .empty,
    call_trait_resolutions: std.AutoHashMapUnmanaged(*const ast.Expr, CallTraitResolution) = .empty,
    numeral_trait_resolutions: std.AutoHashMapUnmanaged(*const ast.Expr, ResolvedWitness) = .empty,
    assign_trait_resolutions: std.AutoHashMapUnmanaged(*const ast.Stmt, CallTraitResolution) = .empty,
    use_desugared_calls: std.AutoHashMapUnmanaged(*const ast.Stmt, *const ast.Expr) = .empty,
    use_bind_resolutions: std.AutoHashMapUnmanaged(*const ast.Stmt, CallTraitResolution) = .empty,
    use_bind_lambdas: std.AutoHashMapUnmanaged(*const ast.Stmt, *const ast.Expr) = .empty,
    use_result_types: std.AutoHashMapUnmanaged(*const ast.Stmt, *const Ty) = .empty,
    active_hkt_params: std.ArrayList([]const u8) = .empty,
    active_constraints: []const ResolvedConstraint = &.{},
    active_using_stack: std.ArrayList([]const usize) = .empty,
    current_fn_ret: ?*const Ty,
    inferred_return_origin: ?usize = null,
    inferred_return_fields: std.ArrayList(ParamFieldEffect) = .empty,
    inferred_return_fields_complete: bool = true,
    current_decreases_certs: ?*std.ArrayList(law_verifier.DecreasesCertEmit) = null,
    current_fn_name: ?[]const u8 = null,
    current_fn_params: []const []const u8 = &.{},
    project_pkg_name: ?[]const u8 = null,
    declared_rust_crates: ?[]const []const u8 = null,
    current_fn_decreases: ?*const ast.Expr = null,
    current_fn_idx: ?usize = null,
    current_fn_decl_index: ?usize = null,
    current_sym_guards: std.ArrayList(*const ast.Expr) = .empty,

    pub const FieldRangeEntry = struct {
        root: []const u8,
        field: []const u8,
        range: IntRange,
    };

    pub const UseLawSelector = struct {
        mod_id: usize,
        selector: []const u8,
        span: ast.Span,
    };

    pub const RecordInvariant = struct {
        name: []const u8,
        param_name: []const u8,
        clauses: []const ast.LawClause,
        span: ast.Span,
    };

    pub const RecordDef = struct {
        name: []const u8,
        local_name: []const u8,
        module_id: usize = 0,
        is_pub: bool = true,
        span: ast.Span,
        fields: []CheckedField,
        conflicts: std.ArrayList(layout.ConflictPair),
        collection_layout: ?layout.CollectionLayout,
        decl_ast: ast.Decl.Kind,
        auto_layout_requested: bool = false,
        simd_loop_seen: bool = false,
        hot_fields: []bool = &.{},
        address_taken_fields: []bool = &.{},
        observed_collection_len: ?usize = null,
        is_flat_c: bool = false,
        is_packed_attr: bool = false,
        participates_in_rust: bool = false,
        has_rust_soa_query: bool = false,
        rust_derives: []const []const u8 = &.{},
        rust_attrs: []const []const u8 = &.{},
        has_pod_derive: bool = false,
        fields_resolved: bool = false,
        used_in_dyn_vec: bool = false,
        type_params: []const []const u8 = &.{},
        constraints: []const ResolvedConstraint = &.{},
        invariants: std.ArrayList(RecordInvariant) = .empty,
    };

    pub const ADTDef = struct {
        name: []const u8,
        local_name: []const u8,
        module_id: usize = 0,
        is_pub: bool = true,
        span: ast.Span,
        variants: []VariantInfo,
        max_payload_bits: u16,
        type_params: []const []const u8 = &.{},
        constraints: []const ResolvedConstraint = &.{},
        invariants: std.ArrayList(RecordInvariant) = .empty,
    };

    pub const VariantInfo = struct {
        name: []const u8,
        field_types: []*const Ty,
        field_labels: []?[]const u8,
    };

    pub fn addError(self: *Analyzer, kind: SemaDiagnostic.Kind, span: ast.Span, msg: []const u8) void {
        self.diagnostics.append(self.alloc, .{
            .span = span,
            .kind = kind,
            .message = msg,
        }) catch {};
    }

    pub fn allocTy(self: *Analyzer, ty: Ty) std.mem.Allocator.Error!*const Ty {
        const ptr = try self.alloc.create(Ty);
        ptr.* = ty;
        return ptr;
    }

    pub fn moduleIdOfSpan(self: *const Analyzer, span: ast.Span) usize {
        if (self.module_slices.len == 0) return 0;
        for (self.module_slices) |sl| {
            if (span.start >= sl.start and span.start < sl.end) return sl.module_id;
        }
        return self.entry_module_id;
    }

    pub fn canonicalName(self: *Analyzer, mod_id: usize, local_name: []const u8, no_mangle: bool) std.mem.Allocator.Error![]const u8 {
        if (no_mangle or self.module_slices.len <= 1 or mod_id == self.entry_module_id) {
            return local_name;
        }
        var mkey: []const u8 = "";
        for (self.module_slices) |sl| {
            if (sl.module_id == mod_id) {
                mkey = sl.module_key;
                break;
            }
        }
        if (mkey.len == 0) return local_name;
        var buf: std.ArrayList(u8) = .empty;
        try buf.appendSlice(self.alloc, "mod__");
        for (mkey) |ch| {
            if ((ch >= 'a' and ch <= 'z') or (ch >= 'A' and ch <= 'Z') or (ch >= '0' and ch <= '9')) {
                try buf.append(self.alloc, ch);
            } else {
                try buf.append(self.alloc, '_');
            }
        }
        try buf.appendSlice(self.alloc, "__");
        try buf.appendSlice(self.alloc, local_name);
        return try buf.toOwnedSlice(self.alloc);
    }

    pub fn resolveImportedModule(self: *const Analyzer, from_mod: usize, qualifier: []const u8) ?usize {
        for (self.alias_imports.items) |ai| {
            if (ai.importer_mod == from_mod and std.mem.eql(u8, ai.alias, qualifier)) {
                return ai.target_mod;
            }
        }
        return null;
    }

    pub fn memberImportTarget(self: *const Analyzer, from_mod: usize, member: []const u8) ?usize {
        for (self.member_imports.items) |mi| {
            if (mi.importer_mod == from_mod and std.mem.eql(u8, mi.member_name, member)) {
                return mi.target_mod;
            }
        }
        return null;
    }

    pub fn registerImports(self: *Analyzer) std.mem.Allocator.Error!void {
        if (self.module_slices.len == 0) return;
        for (self.module.decls) |decl| {
            if (decl.kind != .import_decl) continue;
            const imp = decl.kind.import_decl;
            if (imp.path.len == 0) continue;
            const from_mod = self.moduleIdOfSpan(decl.span);

            var key_buf: std.ArrayList(u8) = .empty;
            for (imp.path, 0..) |seg, i| {
                if (i > 0) try key_buf.append(self.alloc, '/');
                try key_buf.appendSlice(self.alloc, seg.slice(self.source));
            }
            const imp_key = try key_buf.toOwnedSlice(self.alloc);

            var target_mod_opt: ?usize = null;
            for (self.module_slices) |sl| {
                if (std.mem.eql(u8, sl.module_key, imp_key)) {
                    target_mod_opt = sl.module_id;
                    break;
                }
            }
            if (target_mod_opt == null) {
                // Relative lookup inside subdirectory if importing sibling file.
                var from_key: []const u8 = "";
                for (self.module_slices) |sl| {
                    if (sl.module_id == from_mod) {
                        from_key = sl.module_key;
                        break;
                    }
                }
                if (std.fs.path.dirname(from_key)) |fdir| {
                    const rel_key = try std.fmt.allocPrint(self.alloc, "{s}/{s}", .{ fdir, imp_key });
                    for (self.module_slices) |sl| {
                        if (std.mem.eql(u8, sl.module_key, rel_key)) {
                            target_mod_opt = sl.module_id;
                            break;
                        }
                    }
                }
            }
            const target_mod = target_mod_opt orelse continue;
            const alias_name = if (imp.alias) |a|
                a.slice(self.source)
            else
                imp.path[imp.path.len - 1].slice(self.source);
            try self.alias_imports.append(self.alloc, .{
                .importer_mod = from_mod,
                .alias = alias_name,
                .target_mod = target_mod,
            });
            for (imp.members) |m| {
                try self.member_imports.append(self.alloc, .{
                    .importer_mod = from_mod,
                    .member_name = m.slice(self.source),
                    .target_mod = target_mod,
                    .span = m,
                });
            }
        }
    }

    pub fn findRecordIndex(self: *const Analyzer, name: []const u8) ?usize {
        for (self.record_defs.items, 0..) |r, idx| {
            if (std.mem.eql(u8, r.name, name)) return idx;
        }
        return null;
    }

    pub fn findRecordInModule(self: *const Analyzer, mod_id: usize, local_name: []const u8) ?usize {
        for (self.record_defs.items, 0..) |r, idx| {
            if (r.module_id == mod_id and std.mem.eql(u8, r.local_name, local_name)) return idx;
        }
        return null;
    }

    pub fn findADTIndex(self: *const Analyzer, name: []const u8) ?usize {
        for (self.adt_defs.items, 0..) |a, idx| {
            if (std.mem.eql(u8, a.name, name)) return idx;
        }
        return null;
    }

    pub fn findADTInModule(self: *const Analyzer, mod_id: usize, local_name: []const u8) ?usize {
        for (self.adt_defs.items, 0..) |a, idx| {
            if (a.module_id == mod_id and std.mem.eql(u8, a.local_name, local_name)) return idx;
        }
        return null;
    }

    pub fn findOpaqueIndex(self: *const Analyzer, name: []const u8) ?usize {
        for (self.opaque_defs.items, 0..) |n, idx| {
            if (std.mem.eql(u8, n.name, name)) return idx;
        }
        return null;
    }

    pub fn findTraitInModule(self: *const Analyzer, mod_id: usize, local_name: []const u8) ?usize {
        for (self.trait_defs.items, 0..) |t, idx| {
            if (t.module_id == mod_id and std.mem.eql(u8, t.local_name, local_name)) return idx;
        }
        return null;
    }

    pub fn findTraitIndex(self: *const Analyzer, name: []const u8) ?usize {
        for (self.trait_defs.items, 0..) |t, idx| {
            if (std.mem.eql(u8, t.name, name) or std.mem.eql(u8, t.local_name, name)) return idx;
        }
        return null;
    }

    pub fn findInstanceIndex(self: *const Analyzer, name: []const u8) ?usize {
        for (self.instance_defs.items, 0..) |inst, idx| {
            if (std.mem.eql(u8, inst.name, name) or std.mem.eql(u8, inst.local_name, name)) return idx;
        }
        return null;
    }

    pub fn resolveVisibleTraitIndex(self: *Analyzer, name: []const u8, err_span: ast.Span) ?usize {
        if (self.findTraitInModule(self.current_module_id, name)) |ti| return ti;
        if (self.memberImportTarget(self.current_module_id, name)) |target_mod| {
            if (self.findTraitInModule(target_mod, name)) |ti| {
                if (!self.trait_defs.items[ti].is_pub and target_mod != self.current_module_id) {
                    self.addError(.visibility_error, err_span, "cannot access private trait from imported module");
                }
                return ti;
            }
        }
        if (self.findTraitIndex(name)) |ti| {
            if (self.module_slices.len > 0 and self.trait_defs.items[ti].module_id != self.current_module_id and !self.trait_defs.items[ti].is_pub) {
                self.addError(.visibility_error, err_span, "cannot access private trait");
            }
            return ti;
        }
        return null;
    }

    pub fn findOpaqueInModule(self: *const Analyzer, mod_id: usize, local_name: []const u8) ?usize {
        for (self.opaque_defs.items, 0..) |o, idx| {
            if (o.module_id == mod_id and std.mem.eql(u8, o.local_name, local_name)) return idx;
        }
        return null;
    }

    pub fn findTypeAliasInModule(self: *const Analyzer, mod_id: usize, local_name: []const u8) ?*const TypeAliasEntry {
        for (self.type_alias_entries.items) |*ta| {
            if (ta.module_id == mod_id and std.mem.eql(u8, ta.local_name, local_name)) return ta;
        }
        return null;
    }

    pub fn findFnIndex(self: *const Analyzer, name: []const u8) ?usize {
        for (self.fn_sigs.items, 0..) |f, idx| {
            if (std.mem.eql(u8, f.name, name)) return idx;
        }
        return null;
    }

    pub fn findFnInModule(self: *const Analyzer, mod_id: usize, local_name: []const u8) ?usize {
        for (self.fn_sigs.items, 0..) |f, idx| {
            if (f.module_id == mod_id and std.mem.eql(u8, f.local_name, local_name)) return idx;
        }
        return null;
    }

    pub fn findConstInModule(self: *const Analyzer, mod_id: usize, local_name: []const u8) ?*const ConstEntry {
        for (self.const_list.items) |*c| {
            if (c.module_id == mod_id and std.mem.eql(u8, c.local_name, local_name)) return c;
        }
        return null;
    }

    pub fn resolveVisibleFnIndex(self: *Analyzer, local_name: []const u8, err_span: ?ast.Span) ?usize {
        if (self.findFnInModule(self.current_module_id, local_name)) |fidx| return fidx;
        if (self.memberImportTarget(self.current_module_id, local_name)) |target_mod| {
            if (self.findFnInModule(target_mod, local_name)) |fidx| {
                if (!self.fn_sigs.items[fidx].is_pub and target_mod != self.current_module_id) {
                    if (err_span) |sp| self.addError(.visibility_error, sp, "cannot access private function from imported module");
                }
                return fidx;
            }
        }
        if (self.module_slices.len == 0) return self.findFnIndex(local_name);
        return null;
    }

    pub fn resolveQualifiedFnIndex(self: *Analyzer, qualifier: []const u8, fn_name: []const u8, err_span: ?ast.Span) ?usize {
        const target_mod = self.resolveImportedModule(self.current_module_id, qualifier) orelse return null;
        const fidx = self.findFnInModule(target_mod, fn_name) orelse return null;
        if (!self.fn_sigs.items[fidx].is_pub and target_mod != self.current_module_id) {
            if (err_span) |sp| self.addError(.visibility_error, sp, "function is private in imported module");
        }
        return fidx;
    }

    pub fn resolveCalleeFnIndex(self: *Analyzer, callee: *const ast.Expr, report_visibility: bool) ?usize {
        if (callee.* == .ident) {
            const name = callee.ident.slice(self.source);
            if (self.lookupVar(name) != null) return null;
            return self.resolveVisibleFnIndex(name, if (report_visibility) callee.ident else null);
        }
        if (callee.* == .field and callee.field.target.* == .ident) {
            const qual = callee.field.target.ident.slice(self.source);
            if (self.lookupVar(qual) == null) {
                return self.resolveQualifiedFnIndex(qual, callee.field.name.slice(self.source), if (report_visibility) callee.field.name else null);
            }
        }
        return null;
    }

    pub fn lookupVar(self: *Analyzer, name: []const u8) ?*Binding {
        var i = self.scopes.items.len;
        while (i > 0) {
            i -= 1;
            if (std.mem.eql(u8, self.scopes.items[i].name, name)) {
                return &self.scopes.items[i];
            }
        }
        return null;
    }

    pub fn pushScope(self: *Analyzer) std.mem.Allocator.Error!void {
        try self.scope_marks.append(self.alloc, self.scopes.items.len);
        try self.view_marks.append(self.alloc, self.active_views.items.len);
        try self.order_fact_marks.append(self.alloc, self.order_facts.items.len);
    }

    pub fn popScope(self: *Analyzer) void {
        if (self.scope_marks.pop()) |mark| {
            self.scopes.shrinkRetainingCapacity(mark);
        }
        if (self.view_marks.pop()) |vmark| {
            var index = self.active_views.items.len;
            while (index > vmark) {
                index -= 1;
                const view = self.active_views.items[index];
                if (view.active) self.releaseActiveViewById(view.id);
            }
            self.active_views.shrinkRetainingCapacity(vmark);
        }
        if (self.order_fact_marks.pop()) |fmark| {
            self.order_facts.shrinkRetainingCapacity(fmark);
        }
    }

    pub fn registerTypeNames(self: *Analyzer) std.mem.Allocator.Error!void {
        for (self.module.decls) |decl| {
            const mod_id = self.moduleIdOfSpan(decl.span);
            switch (decl.kind) {
                .namespace_decl => |ns| {
                    const ns_mod = self.moduleIdOfSpan(decl.span);
                    var nbuf: std.ArrayList(u8) = .empty;
                    for (ns.path, 0..) |seg, i| {
                        if (i > 0) try nbuf.append(self.alloc, '.');
                        try nbuf.appendSlice(self.alloc, seg.slice(self.source));
                    }
                    try self.namespace_modules.put(self.alloc, ns_mod, try nbuf.toOwnedSlice(self.alloc));
                },
                .use_law_decl => |ul| {
                    const ul_mod = self.moduleIdOfSpan(decl.span);
                    var sbuf: std.ArrayList(u8) = .empty;
                    for (ul.path, 0..) |seg, i| {
                        if (i > 0) try sbuf.append(self.alloc, '.');
                        try sbuf.appendSlice(self.alloc, seg.slice(self.source));
                    }
                    try self.use_law_selectors.append(self.alloc, .{
                        .mod_id = ul_mod,
                        .selector = try sbuf.toOwnedSlice(self.alloc),
                        .span = decl.span,
                    });
                },
                .type_decl => |td| {
                    const local_name = td.name.slice(self.source);
                    if (self.findRecordInModule(mod_id, local_name) != null or
                        self.findADTInModule(mod_id, local_name) != null or
                        self.findOpaqueInModule(mod_id, local_name) != null or
                        self.findTypeAliasInModule(mod_id, local_name) != null)
                    {
                        self.addError(.duplicate_decl, td.name, "duplicate type declaration");
                        continue;
                    }
                    const cname = try self.canonicalName(mod_id, local_name, false);
                    try self.decl_canonical_names.put(self.alloc, decl.span.start, cname);
                    switch (td.body) {
                        .empty => {
                            try self.opaque_defs.append(self.alloc, .{
                                .name = cname,
                                .local_name = local_name,
                                .module_id = mod_id,
                                .is_pub = decl.is_pub,
                            });
                        },
                        .alias => {
                            const err_ty = try self.allocTy(.err);
                            try self.type_aliases.put(self.alloc, cname, err_ty);
                            try self.type_alias_entries.append(self.alloc, .{
                                .name = cname,
                                .local_name = local_name,
                                .module_id = mod_id,
                                .is_pub = decl.is_pub,
                                .ty = err_ty,
                            });
                        },
                        .record => |fields| {
                            var col_lay: ?layout.CollectionLayout = null;
                            var auto_req = false;
                            var is_flat = false;
                            var is_packed = false;
                            for (decl.attrs) |attr| {
                                if (attr.payload == .layout) {
                                    switch (attr.payload.layout) {
                                        .auto => auto_req = true,
                                        .flat => is_flat = true,
                                        .@"packed" => is_packed = true,
                                        else => col_lay = try self.resolveLayoutAttr(attr.span, attr.payload.layout),
                                    }
                                }
                            }
                            const allows_rust_attrs = is_flat or (col_lay == null and !is_packed);
                            const rec_rust = try self.parseRustRecordAttrs(decl.attrs, allows_rust_attrs);
                            var tps = try self.alloc.alloc([]const u8, td.type_params.len);
                            for (td.type_params, 0..) |tp, ti| tps[ti] = tp.slice(self.source);
                            if (tps.len > 0) try self.type_decl_params.put(self.alloc, self.record_defs.items.len, tps);
                            const fslice = try self.alloc.alloc(CheckedField, fields.len);
                            const hslice = try self.alloc.alloc(bool, fields.len);
                            @memset(hslice, false);
                            const aslice = try self.alloc.alloc(bool, fields.len);
                            @memset(aslice, false);
                            var invs: std.ArrayList(RecordInvariant) = .empty;
                            for (td.laws) |tl| {
                                const pname = if (tl.params.len > 0) tl.params[0].name.slice(self.source) else "self";
                                try invs.append(self.alloc, .{
                                    .name = try std.fmt.allocPrint(self.alloc, "{s}.{s}", .{ local_name, tl.name.slice(self.source) }),
                                    .param_name = pname,
                                    .clauses = tl.clauses,
                                    .span = tl.span,
                                });
                            }
                            try self.record_defs.append(self.alloc, .{
                                .name = cname,
                                .local_name = local_name,
                                .module_id = mod_id,
                                .is_pub = decl.is_pub,
                                .span = decl.span,
                                .fields = fslice,
                                .conflicts = .empty,
                                .collection_layout = col_lay,
                                .decl_ast = decl.kind,
                                .auto_layout_requested = auto_req,
                                .hot_fields = hslice,
                                .address_taken_fields = aslice,
                                .is_flat_c = is_flat,
                                .is_packed_attr = is_packed,
                                .participates_in_rust = is_flat or rec_rust.derives.len > 0 or rec_rust.attrs.len > 0,
                                .rust_derives = rec_rust.derives,
                                .rust_attrs = rec_rust.attrs,
                                .has_pod_derive = rec_rust.has_pod_derive,
                                .type_params = tps,
                                .invariants = invs,
                            });
                        },
                        .variants => |variants| {
                            var tps = try self.alloc.alloc([]const u8, td.type_params.len);
                            for (td.type_params, 0..) |tp, ti| tps[ti] = tp.slice(self.source);
                            const vslice = try self.alloc.alloc(VariantInfo, variants.len);
                            try self.adt_defs.append(self.alloc, .{
                                .name = cname,
                                .local_name = local_name,
                                .module_id = mod_id,
                                .is_pub = decl.is_pub,
                                .span = decl.span,
                                .variants = vslice,
                                .max_payload_bits = 0,
                                .type_params = tps,
                            });
                        },
                    }
                },
                .trait_decl => |tr| {
                    const local_name = tr.name.slice(self.source);
                    if (self.findTraitInModule(mod_id, local_name) != null) {
                        self.addError(.duplicate_decl, tr.name, "duplicate trait declaration");
                        continue;
                    }
                    const cname = try self.canonicalName(mod_id, local_name, false);
                    try self.decl_canonical_names.put(self.alloc, decl.span.start, cname);
                    var tparams = try self.alloc.alloc(CheckedTraitParam, tr.params.len);
                    for (tr.params, 0..) |tp, ti| {
                        tparams[ti] = .{ .name = tp.name.slice(self.source), .arity = tp.arity };
                    }
                    try self.trait_defs.append(self.alloc, .{
                        .name = cname,
                        .local_name = local_name,
                        .module_id = mod_id,
                        .is_pub = decl.is_pub,
                        .span = decl.span,
                        .decl_ast = decl.kind,
                        .params = tparams,
                        .supers = &.{},
                        .methods = &.{},
                        .laws = tr.laws,
                    });
                },
                else => {},
            }
        }
    }

    pub fn resolveLayoutAttr(self: *Analyzer, span: ast.Span, spec: ast.LayoutSpec) std.mem.Allocator.Error!?layout.CollectionLayout {
        return switch (spec) {
            .aos => .aos,
            .soa => .soa,
            .auto, .@"packed", .flat => null,
            .aosoa => |tile_expr| blk: {
                var width: usize = 8;
                if (tile_expr) |te| {
                    if (evalConstInt(self.source, te)) |v| {
                        if (v <= 0) {
                            self.addError(.invalid_layout, span, "@layout(aosoa) tile width must be positive (> 0)");
                            break :blk null;
                        }
                        width = @intCast(v);
                    } else {
                        self.addError(.invalid_layout, span, "@layout(aosoa) requires a constant positive integer tile width");
                        break :blk null;
                    }
                }
                break :blk .{ .aosoa = width };
            },
        };
    }

    pub fn collectTypeVars(self: *Analyzer, ty: *const Ty, list: *std.ArrayList([]const u8)) std.mem.Allocator.Error!void {
        switch (ty.*) {
            .type_var => |tv| {
                for (list.items) |existing| {
                    if (std.mem.eql(u8, existing, tv)) return;
                }
                try list.append(self.alloc, tv);
            },
            .option => |inner| try self.collectTypeVars(inner, list),
            .result => |res| {
                try self.collectTypeVars(res.ok, list);
                try self.collectTypeVars(res.err, list);
            },
            .slice => |sl| try self.collectTypeVars(sl.elem, list),
            .collection => |c| try self.collectTypeVars(c.elem_ty, list),
            .vec => |v| try self.collectTypeVars(v.elem_ty, list),
            .pool => |v| try self.collectTypeVars(v.elem_ty, list),
            .map => |m| {
                try self.collectTypeVars(m.key_ty, list);
                try self.collectTypeVars(m.val_ty, list);
            },
            .set => |s| try self.collectTypeVars(s.elem_ty, list),
            .deque => |d| try self.collectTypeVars(d.elem_ty, list),
            .view => |v| try self.collectTypeVars(v.target, list),
            .path_borrow => |pb| try self.collectTypeVars(pb.base, list),
            .tuple => |elems| for (elems) |el| try self.collectTypeVars(el, list),
            .fn_ty => |ft| {
                for (ft.params) |pt| try self.collectTypeVars(pt, list);
                try self.collectTypeVars(ft.ret, list);
            },
            .applied => |ap| {
                for (ap.args) |el| try self.collectTypeVars(el, list);
            },
            .hkt_app => |ha| {
                try self.collectTypeVars(ha.arg, list);
            },
            else => {},
        }
    }

    pub fn containsUnresolvedTypeVar(ty: *const Ty, subst: *const std.StringHashMapUnmanaged(*const Ty)) bool {
        return switch (ty.*) {
            .type_var => |tv| subst.get(tv) == null,
            .option => |inner| containsUnresolvedTypeVar(inner, subst),
            .result => |res| containsUnresolvedTypeVar(res.ok, subst) or containsUnresolvedTypeVar(res.err, subst),
            .slice => |sl| containsUnresolvedTypeVar(sl.elem, subst),
            .collection => |c| containsUnresolvedTypeVar(c.elem_ty, subst),
            .vec => |v| containsUnresolvedTypeVar(v.elem_ty, subst),
        .pool => |v| containsUnresolvedTypeVar(v.elem_ty, subst),
            .map => |m| containsUnresolvedTypeVar(m.key_ty, subst) or containsUnresolvedTypeVar(m.val_ty, subst),
            .set => |s| containsUnresolvedTypeVar(s.elem_ty, subst),
            .deque => |d| containsUnresolvedTypeVar(d.elem_ty, subst),
            .view => |v| containsUnresolvedTypeVar(v.target, subst),
            .path_borrow => |pb| containsUnresolvedTypeVar(pb.base, subst),
            .tuple => |elems| blk: {
                for (elems) |el| if (containsUnresolvedTypeVar(el, subst)) break :blk true;
                break :blk false;
            },
            .fn_ty => |ft| blk: {
                for (ft.params) |pt| if (containsUnresolvedTypeVar(pt, subst)) break :blk true;
                break :blk containsUnresolvedTypeVar(ft.ret, subst);
            },
            .applied => |ap| blk: {
                for (ap.args) |el| if (containsUnresolvedTypeVar(el, subst)) break :blk true;
                break :blk false;
            },
            .hkt_app => |ha| containsUnresolvedTypeVar(ha.arg, subst),
            else => false,
        };
    }

    pub fn unifyType(
        self: *Analyzer,
        formal: *const Ty,
        actual: *const Ty,
        subst: *std.StringHashMapUnmanaged(*const Ty),
    ) std.mem.Allocator.Error!bool {
        if (formal.* == .err or actual.* == .err) return true;
        switch (formal.*) {
            .type_var => |tv| {
                if (subst.get(tv)) |bound| {
                    if (bound.* == .err) {
                        try subst.put(self.alloc, tv, actual);
                        return true;
                    }
                    return bound.eql(actual.*);
                }
                try subst.put(self.alloc, tv, actual);
                return true;
            },
            .option => |fi| {
                if (actual.* != .option) return false;
                if (actual.option.* == .err) return true;
                return try self.unifyType(fi, actual.option, subst);
            },
            .result => |fr| {
                if (actual.* != .result) return false;
                const ok_match = actual.result.ok.* == .err or try self.unifyType(fr.ok, actual.result.ok, subst);
                const err_match = actual.result.err.* == .err or try self.unifyType(fr.err, actual.result.err, subst);
                return ok_match and err_match;
            },
            .slice => |fs| {
                if (actual.* != .slice or fs.mutable != actual.slice.mutable) return false;
                return try self.unifyType(fs.elem, actual.slice.elem, subst);
            },
            .collection => |fc| {
                if (actual.* == .collection) {
                    return try self.unifyType(fc.elem_ty, actual.collection.elem_ty, subst);
                }
                if (actual.* == .vec) {
                    return try self.unifyType(fc.elem_ty, actual.vec.elem_ty, subst);
                }
                return false;
            },
            .vec => |fv| {
                if (actual.* != .vec) return false;
                return try self.unifyType(fv.elem_ty, actual.vec.elem_ty, subst);
            },
            .pool => |fv| {
                if (actual.* != .pool) return false;
                return try self.unifyType(fv.elem_ty, actual.pool.elem_ty, subst);
            },
            .map => |fm| {
                if (actual.* != .map or !std.mem.eql(u8, fm.key_dictionary, actual.map.key_dictionary)) return false;
                return (try self.unifyType(fm.key_ty, actual.map.key_ty, subst)) and
                    (try self.unifyType(fm.val_ty, actual.map.val_ty, subst));
            },
            .set => |fs| {
                if (actual.* != .set or !std.mem.eql(u8, fs.key_dictionary, actual.set.key_dictionary)) return false;
                return try self.unifyType(fs.elem_ty, actual.set.elem_ty, subst);
            },
            .deque => |fd| {
                if (actual.* != .deque) return false;
                return try self.unifyType(fd.elem_ty, actual.deque.elem_ty, subst);
            },
            .view => |fv| {
                if (actual.* == .view) {
                    if (fv.mode == .exclusive and actual.view.mode == .shared) return false;
                    return try self.unifyType(fv.target, actual.view.target, subst);
                }
                if (actual.* == .path_borrow) {
                    return try self.unifyType(fv.target, actual.path_borrow.base, subst);
                }
                return try self.unifyType(fv.target, actual, subst);
            },
            .path_borrow => |fpb| {
                if (actual.* == .path_borrow) {
                    return try self.unifyType(fpb.base, actual.path_borrow.base, subst);
                }
                return try self.unifyType(fpb.base, actual, subst);
            },
            .tuple => |ft| {
                if (actual.* != .tuple or ft.len != actual.tuple.len) return false;
                for (ft, actual.tuple) |fe, ae| {
                    if (!try self.unifyType(fe, ae, subst)) return false;
                }
                return true;
            },
            .fn_ty => |ff| {
                if (actual.* != .fn_ty or ff.params.len != actual.fn_ty.params.len) return false;
                if (actual.fn_ty.is_once and !ff.is_once) return false;
                for (ff.params, actual.fn_ty.params) |fp, ap| {
                    if (!try self.unifyType(fp, ap, subst)) return false;
                }
                return try self.unifyType(ff.ret, actual.fn_ty.ret, subst);
            },
            .applied => |fa| {
                if (actual.* != .applied or fa.kind != actual.applied.kind or fa.decl_idx != actual.applied.decl_idx or fa.args.len != actual.applied.args.len) return false;
                for (fa.args, actual.applied.args) |fe, ae| {
                    if (!try self.unifyType(fe, ae, subst)) return false;
                }
                return true;
            },
            .hkt_app => |fha| {
                const hkt_key = try std.fmt.allocPrint(self.alloc, "__hkt__{s}", .{fha.ctor});
                switch (actual.*) {
                    .option => |ai| {
                        if (subst.get(hkt_key)) |prev| {
                            if (prev.* != .option) return false;
                        } else {
                            try subst.put(self.alloc, hkt_key, try self.allocTy(.{ .option = try self.allocTy(.err) }));
                        }
                        if (ai.* == .err) return true;
                        return try self.unifyType(fha.arg, ai, subst);
                    },
                    .applied => |ap| {
                        if (ap.args.len != 1) return false;
                        if (subst.get(hkt_key)) |prev| {
                            if (prev.* != .applied or prev.applied.kind != ap.kind or prev.applied.decl_idx != ap.decl_idx) return false;
                        } else {
                            try subst.put(self.alloc, hkt_key, try self.allocTy(.{ .applied = .{
                                .kind = ap.kind,
                                .decl_idx = ap.decl_idx,
                                .args = &.{},
                                .brand_inst = ap.brand_inst,
                            } }));
                        }
                        return try self.unifyType(fha.arg, ap.args[0], subst);
                    },
                    .hkt_app => |aha| {
                        if (subst.get(hkt_key)) |prev| {
                            if (prev.* != .hkt_app or !std.mem.eql(u8, prev.hkt_app.ctor, aha.ctor)) return false;
                        } else {
                            try subst.put(self.alloc, hkt_key, try self.allocTy(.{ .hkt_app = .{
                                .ctor = aha.ctor,
                                .arg = try self.allocTy(.err),
                            } }));
                        }
                        return try self.unifyType(fha.arg, aha.arg, subst);
                    },
                    else => return false,
                }
            },
            else => return formal.eql(actual.*),
        }
    }

    pub fn substituteType(
        self: *Analyzer,
        ty: *const Ty,
        subst: *const std.StringHashMapUnmanaged(*const Ty),
    ) std.mem.Allocator.Error!*const Ty {
        if (subst.count() == 0) return ty;
        switch (ty.*) {
            .type_var => |tv| return subst.get(tv) orelse ty,
            .option => |inner| {
                const sub = try self.substituteType(inner, subst);
                return if (sub == inner) ty else try self.allocTy(.{ .option = sub });
            },
            .result => |res| {
                const sok = try self.substituteType(res.ok, subst);
                const serr = try self.substituteType(res.err, subst);
                return if (sok == res.ok and serr == res.err) ty else try self.allocTy(.{ .result = .{ .ok = sok, .err = serr } });
            },
            .slice => |sl| {
                const sub = try self.substituteType(sl.elem, subst);
                return if (sub == sl.elem) ty else try self.allocTy(.{ .slice = .{ .mutable = sl.mutable, .elem = sub } });
            },
            .collection => |c| {
                const sub = try self.substituteType(c.elem_ty, subst);
                return if (sub == c.elem_ty) ty else try self.allocTy(.{ .collection = .{
                    .elem_record = recordOfType(sub),
                    .elem_ty = sub,
                } });
            },
            .vec => |v| {
                const sub = try self.substituteType(v.elem_ty, subst);
                return if (sub == v.elem_ty) ty else try self.allocTy(.{ .vec = .{
                    .elem_record = recordOfType(sub),
                    .elem_ty = sub,
                } });
            },
            .pool => |v| {
                const sub = try self.substituteType(v.elem_ty, subst);
                return if (sub == v.elem_ty) ty else try self.allocTy(.{ .pool = .{ .elem_record = recordOfType(sub), .elem_ty = sub } });
            },
            .map => |m| {
                const sk = try self.substituteType(m.key_ty, subst);
                const sv = try self.substituteType(m.val_ty, subst);
                return if (sk == m.key_ty and sv == m.val_ty) ty else try self.allocTy(.{ .map = .{
                    .key_ty = sk,
                    .val_ty = sv,
                    .key_dictionary = m.key_dictionary,
                } });
            },
            .set => |s| {
                const sub = try self.substituteType(s.elem_ty, subst);
                return if (sub == s.elem_ty) ty else try self.allocTy(.{ .set = .{ .elem_ty = sub, .key_dictionary = s.key_dictionary } });
            },
            .deque => |d| {
                const sub = try self.substituteType(d.elem_ty, subst);
                return if (sub == d.elem_ty) ty else try self.allocTy(.{ .deque = .{ .elem_ty = sub } });
            },
            .view => |v| {
                const sub = try self.substituteType(v.target, subst);
                return if (sub == v.target) ty else try self.allocTy(.{ .view = .{
                    .mode = v.mode,
                    .target = sub,
                    .target_record = recordOfType(sub),
                } });
            },
            .path_borrow => |pb| {
                const sub = try self.substituteType(pb.base, subst);
                return if (sub == pb.base) ty else try self.allocTy(.{ .path_borrow = .{
                    .base = sub,
                    .mode = pb.mode,
                    .paths = pb.paths,
                } });
            },
            .tuple => |elems| {
                const out = try self.alloc.alloc(*const Ty, elems.len);
                var changed = false;
                for (elems, 0..) |el, i| {
                    out[i] = try self.substituteType(el, subst);
                    if (out[i] != el) changed = true;
                }
                return if (!changed) ty else try self.allocTy(.{ .tuple = out });
            },
            .fn_ty => |ft| {
                const ps = try self.alloc.alloc(*const Ty, ft.params.len);
                var changed = false;
                for (ft.params, 0..) |p, i| {
                    ps[i] = try self.substituteType(p, subst);
                    if (ps[i] != p) changed = true;
                }
                const sret = try self.substituteType(ft.ret, subst);
                if (sret != ft.ret) changed = true;
                return if (!changed) ty else try self.allocTy(.{ .fn_ty = .{ .params = ps, .ret = sret, .is_once = ft.is_once } });
            },
            .applied => |ap| {
                const out = try self.alloc.alloc(*const Ty, ap.args.len);
                var changed = false;
                for (ap.args, 0..) |el, i| {
                    out[i] = try self.substituteType(el, subst);
                    if (out[i] != el) changed = true;
                }
                return if (!changed) ty else try self.allocTy(.{ .applied = .{
                    .kind = ap.kind,
                    .decl_idx = ap.decl_idx,
                    .args = out,
                    .brand_inst = ap.brand_inst,
                } });
            },
            .hkt_app => |ha| {
                const sarg = try self.substituteType(ha.arg, subst);
                const hkt_key = std.fmt.allocPrint(self.alloc, "__hkt__{s}", .{ha.ctor}) catch return ty;
                if (subst.get(hkt_key)) |ctor_ty| {
                    switch (ctor_ty.*) {
                        .option => return try self.allocTy(.{ .option = sarg }),
                        .applied => |ap| return try self.allocTy(.{ .applied = .{
                            .kind = ap.kind,
                            .decl_idx = ap.decl_idx,
                            .args = try self.alloc.dupe(*const Ty, &.{sarg}),
                            .brand_inst = ap.brand_inst,
                        } }),
                        .hkt_app => |nha| return try self.allocTy(.{ .hkt_app = .{ .ctor = nha.ctor, .arg = sarg } }),
                        else => {},
                    }
                }
                return if (sarg == ha.arg) ty else try self.allocTy(.{ .hkt_app = .{ .ctor = ha.ctor, .arg = sarg } });
            },
            else => return ty,
        }
    }

    pub const ExternalRustSpec = struct {
        target: ?[]const u8 = null,
        sym: []const u8,
        span: ast.Span,
    };

    pub fn stripStringQuotes(s: []const u8) []const u8 {
        if (s.len >= 2 and s[0] == '"' and s[s.len - 1] == '"') {
            return s[1 .. s.len - 1];
        }
        return s;
    }

    pub fn parseExternalRustAttr(self: *Analyzer, attrs: []const ast.Attribute, fallback_name: []const u8) ?ExternalRustSpec {
        for (attrs) |attr| {
            const aname = attr.name.slice(self.source);
            if (!std.mem.eql(u8, aname, "external")) continue;
            if (attr.payload != .args or attr.payload.args.len == 0) {
                self.addError(.invalid_ffi_type, attr.span, "@external requires target language, e.g. @external(rust, \"symbol\")");
                return null;
            }
            const lang_expr = attr.payload.args[0];
            const lang = switch (lang_expr.*) {
                .ident => |sp| sp.slice(self.source),
                .string_lit => |sp| stripStringQuotes(sp.slice(self.source)),
                else => "",
            };
            if (!std.mem.eql(u8, lang, "rust")) {
                self.addError(.invalid_ffi_type, attr.span, "unsupported @external target (strictly Rust -> Aethel interop via @external(rust, ...))");
                return null;
            }
            if (attr.payload.args.len == 1) {
                return .{ .target = null, .sym = fallback_name, .span = attr.span };
            }
            if (attr.payload.args.len == 2) {
                const sym = switch (attr.payload.args[1].*) {
                    .string_lit => |sp| stripStringQuotes(sp.slice(self.source)),
                    .ident => |sp| sp.slice(self.source),
                    else => fallback_name,
                };
                return .{ .target = null, .sym = sym, .span = attr.span };
            }
            const tgt = switch (attr.payload.args[1].*) {
                .string_lit => |sp| stripStringQuotes(sp.slice(self.source)),
                .ident, .upper_ident => |sp| sp.slice(self.source),
                else => "",
            };
            const sym = switch (attr.payload.args[2].*) {
                .string_lit => |sp| stripStringQuotes(sp.slice(self.source)),
                .ident => |sp| sp.slice(self.source),
                else => fallback_name,
            };
            return .{ .target = tgt, .sym = sym, .span = attr.span };
        }
        return null;
    }

    pub fn findDeclStartByAst(self: *const Analyzer, inst_ast: anytype) usize {
        for (self.module.decls) |decl| {
            if (decl.kind == .instance_decl and decl.kind.instance_decl.trait_ref.span.start == inst_ast.trait_ref.span.start) {
                return decl.span.start;
            }
        }
        return 0;
    }

    pub fn resolveAllTypeSignatures(self: *Analyzer) std.mem.Allocator.Error!void {
        // Resolve type aliases first so records/functions/traits can reference aliases in any order.
        for (self.module.decls) |decl| {
            self.current_module_id = self.moduleIdOfSpan(decl.span);
            if (decl.kind == .type_decl and decl.kind.type_decl.body == .alias) {
                const td = decl.kind.type_decl;
                const local_name = td.name.slice(self.source);
                const resolved = try self.resolveType(td.body.alias);
                const cname = self.decl_canonical_names.get(decl.span.start) orelse local_name;
                try self.type_aliases.put(self.alloc, cname, resolved);
                for (self.type_alias_entries.items) |*ta| {
                    if (ta.module_id == self.current_module_id and std.mem.eql(u8, ta.local_name, local_name)) {
                        ta.ty = resolved;
                        break;
                    }
                }
            }
        }

        // Resolve trait supertraits & method signatures before instances and functions.
        for (self.module.decls) |decl| {
            self.current_module_id = self.moduleIdOfSpan(decl.span);
            if (decl.kind != .trait_decl) continue;
            const tr = decl.kind.trait_decl;
            const local_name = tr.name.slice(self.source);
            const tidx = self.findTraitInModule(self.current_module_id, local_name) orelse continue;

            const hkt_mark = self.active_hkt_params.items.len;
            defer self.active_hkt_params.shrinkRetainingCapacity(hkt_mark);
            for (self.trait_defs.items[tidx].params) |tp| {
                if (tp.arity >= 1) try self.active_hkt_params.append(self.alloc, tp.name);
            }

            var sups: std.ArrayList(ResolvedConstraint) = .empty;
            for (tr.supers) |sc| {
                if (try self.resolveTraitConstraint(sc)) |rc| {
                    try sups.append(self.alloc, rc);
                }
            }
            var mdefs: std.ArrayList(TraitMethodDef) = .empty;
            for (tr.methods) |msig| {
                const mname = msig.name.slice(self.source);
                const ptypes = try self.alloc.alloc(*const Ty, msig.params.len);
                const pnames = try self.alloc.alloc([]const u8, msig.params.len);
                var tparams: std.ArrayList([]const u8) = .empty;
                for (msig.params, 0..) |p, pi| {
                    pnames[pi] = p.name.slice(self.source);
                    ptypes[pi] = if (p.ty) |t| try self.resolveType(t) else try self.allocTy(.err);
                    try self.collectTypeVars(ptypes[pi], &tparams);
                }
                const rty = if (msig.ret) |rt| try self.resolveType(rt) else try self.allocTy(.unit);
                try self.collectTypeVars(rty, &tparams);
                // Filter out trait-level parameters (they are fixed by the trait instance itself).
                var extra_tparams: std.ArrayList([]const u8) = .empty;
                for (tparams.items) |tv| {
                    var is_trait_param = false;
                    for (self.trait_defs.items[tidx].params) |tp| {
                        if (std.mem.eql(u8, tp.name, tv)) {
                            is_trait_param = true;
                            break;
                        }
                    }
                    if (!is_trait_param) try extra_tparams.append(self.alloc, tv);
                }
                try mdefs.append(self.alloc, .{
                    .name = mname,
                    .sig = msig,
                    .param_names = pnames,
                    .params = ptypes,
                    .ret = rty,
                    .type_params = try extra_tparams.toOwnedSlice(self.alloc),
                });
            }
            self.trait_defs.items[tidx].supers = try sups.toOwnedSlice(self.alloc);
            self.trait_defs.items[tidx].methods = try mdefs.toOwnedSlice(self.alloc);
        }

        // Resolve record fields, ADT variants, and type_decl constraints.
        for (self.module.decls) |decl| {
            self.current_module_id = self.moduleIdOfSpan(decl.span);
            switch (decl.kind) {
                .type_decl => |td| {
                    const name = td.name.slice(self.source);
                    var cs_list: std.ArrayList(ResolvedConstraint) = .empty;
                    for (td.constraints) |tc| {
                        if (try self.resolveTraitConstraint(tc)) |rc| {
                            try cs_list.append(self.alloc, rc);
                        }
                    }
                    const cs_slice = try cs_list.toOwnedSlice(self.alloc);
                    switch (td.body) {
                        .alias => {},
                        .record => |fields| {
                            if (self.findRecordInModule(self.current_module_id, name)) |ridx| {
                                self.record_defs.items[ridx].constraints = cs_slice;
                                const rdef_ptr = &self.record_defs.items[ridx];
                                const allows_rust_attrs = rdef_ptr.is_flat_c or (rdef_ptr.collection_layout == null and !rdef_ptr.is_packed_attr);
                                for (fields, 0..) |rf, fi| {
                                    const field_name = rf.name.slice(self.source);
                                    for (rdef_ptr.fields[0..fi]) |previous| {
                                        if (std.mem.eql(u8, previous.name, field_name)) {
                                            self.addError(.duplicate_decl, rf.name, "duplicate record field");
                                            break;
                                        }
                                    }
                                    const fty = try self.resolveType(rf.ty);
                                    const info = self.typeBitInfo(fty);
                                    const fattrs = try self.parseRustHelperAttrs(rf.attrs, allows_rust_attrs);
                                    if (fattrs.len > 0) rdef_ptr.participates_in_rust = true;
                                    self.record_defs.items[ridx].fields[fi] = .{
                                        .name = field_name,
                                        .ty = fty,
                                        .bits = info.bits,
                                        .signed = info.signed,
                                        .mutable = rf.mutable,
                                        .rust_attrs = fattrs,
                                    };
                                }
                                self.record_defs.items[ridx].fields_resolved = true;
                            }
                        },
                        .variants => |variants| {
                            if (self.findADTInModule(self.current_module_id, name)) |aidx| {
                                self.adt_defs.items[aidx].constraints = cs_slice;
                                var max_pay: u16 = 0;
                                for (variants, 0..) |v, vi| {
                                    const fts = try self.alloc.alloc(*const Ty, v.fields.len);
                                    const flbls = try self.alloc.alloc(?[]const u8, v.fields.len);
                                    var vbits: u16 = 0;
                                    for (v.fields, 0..) |vf, fi| {
                                        const rty = try self.resolveType(vf.ty);
                                        fts[fi] = rty;
                                        flbls[fi] = if (vf.label) |lbl| lbl.slice(self.source) else null;
                                        vbits +|= self.typeBitInfo(rty).bits;
                                    }
                                    if (vbits > max_pay) max_pay = vbits;
                                    self.adt_defs.items[aidx].variants[vi] = .{
                                        .name = v.name.slice(self.source),
                                        .field_types = fts,
                                        .field_labels = flbls,
                                    };
                                }
                                self.adt_defs.items[aidx].max_payload_bits = max_pay;
                            }
                        },
                        .empty => {},
                    }
                },
                else => {},
            }
        }

        // Resolve function, extern, and instance signatures.
        for (self.module.decls, 0..) |decl, decl_idx| {
            self.current_module_id = self.moduleIdOfSpan(decl.span);
            switch (decl.kind) {
                .fn_decl => |fd| {
                    const local_name = fd.name.slice(self.source);
                    if (self.findFnInModule(self.current_module_id, local_name) != null) {
                        self.addError(.duplicate_decl, fd.name, "duplicate function declaration");
                        continue;
                    }
                    const cname = try self.canonicalName(self.current_module_id, local_name, false);
                    try self.decl_canonical_names.put(self.alloc, decl.span.start, cname);

                    var fn_cs: std.ArrayList(ResolvedConstraint) = .empty;
                    const hkt_mark = self.active_hkt_params.items.len;
                    defer self.active_hkt_params.shrinkRetainingCapacity(hkt_mark);
                    var fn_hkts: std.ArrayList([]const u8) = .empty;
                    for (fd.constraints) |tc| {
                        if (try self.resolveTraitConstraint(tc)) |rc| {
                            try fn_cs.append(self.alloc, rc);
                            const tr = self.trait_defs.items[rc.trait_idx];
                            for (rc.hkt_arg_names, 0..) |hn_opt, hi| {
                                if (hi < tr.params.len and tr.params[hi].arity >= 1) {
                                    if (hn_opt) |hn| {
                                        var is_concrete_ctor = std.mem.eql(u8, hn, "Option") or std.mem.eql(u8, hn, "Result");
                                        if (!is_concrete_ctor and hn.len > 0 and hn[0] >= 'A' and hn[0] <= 'Z') is_concrete_ctor = true;
                                        if (!is_concrete_ctor) {
                                            var seen_h = false;
                                            for (fn_hkts.items) |prev| if (std.mem.eql(u8, prev, hn)) {
                                                seen_h = true;
                                            };
                                            if (!seen_h) {
                                                try fn_hkts.append(self.alloc, hn);
                                                try self.active_hkt_params.append(self.alloc, hn);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    const ext_spec = self.parseExternalRustAttr(decl.attrs, local_name);
                    if (!fd.has_body and ext_spec == null) {
                        self.addError(.invalid_ffi_type, fd.name, "bodyless function requires @external(rust, ...) attribute");
                    }

                    const prev_c_fn = self.active_constraints;
                    self.active_constraints = fn_cs.items;
                    defer self.active_constraints = prev_c_fn;

                    const ptypes = try self.alloc.alloc(*const Ty, fd.params.len);
                    const pauths = try self.alloc.alloc(?[]const usize, fd.params.len);
                    var target_rec: ?usize = null;
                    for (fd.params, 0..) |p, pi| {
                        const rty = if (p.ty) |t| try self.resolveType(t) else try self.allocTy(.err);
                        ptypes[pi] = rty;
                        pauths[pi] = try self.extractAuthorizedPaths(p.span, rty);
                        if (target_rec == null) target_rec = recordOfType(rty);
                        if (ext_spec != null) self.validateRustFFIType(p.span, rty, false);
                    }
                    const rty = if (fd.ret) |rt| try self.resolveType(rt) else try self.allocTy(.unit);
                    if (ext_spec != null) self.validateRustFFIType(fd.name, rty, true);

                    var tparams: std.ArrayList([]const u8) = .empty;
                    for (ptypes) |pt| try self.collectTypeVars(pt, &tparams);
                    try self.collectTypeVars(rty, &tparams);
                    for (fn_cs.items) |rc| {
                        const tr = self.trait_defs.items[rc.trait_idx];
                        for (rc.args, 0..) |ca, ci| {
                            if (ci < tr.params.len and tr.params[ci].arity == 0) {
                                try self.collectTypeVars(ca, &tparams);
                            }
                        }
                    }

                    var c_abi_sym: ?[]const u8 = if (ext_spec) |es| es.sym else null;
                    if (ext_spec) |es| {
                        if (es.target) |tgt| {
                            if (self.declared_rust_crates) |declared| {
                                if (!self.isDeclaredRustTarget(tgt, declared)) {
                                    const msg = try std.fmt.allocPrint(
                                        self.alloc,
                                        "undeclared Rust crate '{s}' in @external(rust, ...): add it to [rust-dependencies] via 'aethel add --rust {s}'",
                                        .{ tgt, tgt },
                                    );
                                    self.addError(.invalid_ffi_type, es.span, msg);
                                }
                            }
                            c_abi_sym = try self.sanitizeRustExtSym(tgt, es.sym);
                        }
                        try self.foreign_contracts.append(self.alloc, .{
                            .aethel_name = cname,
                            .rust_target = es.target,
                            .rust_sym = es.sym,
                            .span = es.span,
                        });
                    }

                    try self.fn_sigs.append(self.alloc, .{
                        .name = cname,
                        .local_name = local_name,
                        .module_id = self.current_module_id,
                        .is_pub = decl.is_pub,
                        .span = fd.name,
                        .type_params = try tparams.toOwnedSlice(self.alloc),
                        .hkt_params = try fn_hkts.toOwnedSlice(self.alloc),
                        .constraints = try fn_cs.toOwnedSlice(self.alloc),
                        .params = ptypes,
                        .param_auths = pauths,
                        .ret = rty,
                        .target_record = target_rec,
                        .is_extern = ext_spec != null,
                        .has_body = fd.has_body,
                        .rust_target = if (ext_spec) |es| es.target else null,
                        .rust_sym = c_abi_sym,
                        .decl_index = decl_idx,
                    });
                },
                .extern_decl => |ex| {
                    for (ex.fns) |ef| {
                        const name = ef.name.slice(self.source);
                        if (self.findFnIndex(name) != null) {
                            self.addError(.duplicate_decl, ef.name, "duplicate extern function declaration");
                            continue;
                        }
                        const ptypes = try self.alloc.alloc(*const Ty, ef.params.len);
                        const pauths = try self.alloc.alloc(?[]const usize, ef.params.len);
                        for (ef.params, 0..) |p, pi| {
                            const rty = if (p.ty) |t| try self.resolveType(t) else try self.allocTy(.err);
                            ptypes[pi] = rty;
                            pauths[pi] = null;
                            self.validateRustFFIType(p.span, rty, false);
                        }
                        const rty = if (ef.ret) |rt| try self.resolveType(rt) else try self.allocTy(.unit);
                        self.validateRustFFIType(ef.span, rty, true);
                        try self.foreign_contracts.append(self.alloc, .{
                            .aethel_name = name,
                            .rust_target = null,
                            .rust_sym = name,
                            .span = ef.span,
                        });
                        try self.fn_sigs.append(self.alloc, .{
                            .name = name,
                            .local_name = name,
                            .module_id = self.current_module_id,
                            .is_pub = decl.is_pub or ef.is_pub,
                            .span = ef.name,
                            .params = ptypes,
                            .param_auths = pauths,
                            .ret = rty,
                            .target_record = null,
                            .is_extern = true,
                            .has_body = false,
                            .rust_sym = name,
                            .decl_index = null,
                        });
                    }
                },
                .instance_decl => |inst| {
                    try self.registerInstanceDecl(decl, decl_idx, inst);
                },
                else => {},
            }
        }
    }

    fn resolveContainerDictionary(self: *Analyzer, args: []const *const ast.TypeExpr, index: usize, key: *const Ty, span: ast.Span) std.mem.Allocator.Error![]const u8 {
        if (args.len == index) return "";
        if (args.len != index + 1) {
            self.addError(.type_mismatch, span, "invalid container type argument count");
            return "";
        }
        const argument = args[index];
        const path: []const ast.Span = switch (argument.*) {
            .type_var => |v| &.{v.name},
            .named => |n| if (n.args.len == 0) n.path else &.{},
            else => &.{},
        };
        if (path.len == 0 or path.len > 2) {
            self.addError(.type_mismatch, span, "expected a named Hash instance as the last container type argument");
            return "";
        }
        const local = path[path.len - 1].slice(self.source);
        var module_id = self.current_module_id;
        if (path.len == 2) {
            module_id = self.resolveImportedModule(module_id, path[0].slice(self.source)) orelse {
                self.addError(.unknown_ident, span, "unknown module for container Hash instance");
                return "";
            };
        } else {
            for (self.module.decls) |decl| {
                if (self.moduleIdOfSpan(decl.span) != module_id or decl.kind != .instance_decl) continue;
                if (decl.kind.instance_decl.name) |name| {
                    if (std.mem.eql(u8, name.slice(self.source), local)) break;
                }
            } else module_id = self.memberImportTarget(module_id, local) orelse module_id;
        }
        const name = try self.canonicalName(module_id, local, false);
        try self.container_dictionary_checks.append(self.alloc, .{ .name = name, .key = key, .span = span });
        return name;
    }

    pub fn checkContainerDictionaries(self: *Analyzer) std.mem.Allocator.Error!void {
        for (self.container_dictionary_checks.items) |check| {
            const index = for (self.instance_defs.items, 0..) |instance, index| {
                if (std.mem.eql(u8, instance.name, check.name)) break index;
            } else {
                self.addError(.unknown_ident, check.span, "unknown container Hash instance");
                continue;
            };
            const instance = self.instance_defs.items[index];
            if (instance.module_id != self.moduleIdOfSpan(check.span) and !instance.is_pub) {
                self.addError(.visibility_error, check.span, "container Hash instance is private");
                continue;
            }
            var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
            if (!std.mem.eql(u8, self.trait_defs.items[instance.trait_idx].name, "mod__std_cmp__Hash") or
                instance.hkt_params.len != 0 or containsUnresolvedTypeVar(check.key, &subst) or
                !self.instanceMatchesRequirement(index, instance.trait_idx, &.{check.key}, &.{null}, &subst))
            {
                self.addError(.type_mismatch, check.span, "container Hash instance must match the fully applied key type");
                continue;
            }
            const witness = self.instantiateConstraintWitness(index, &subst, check.span, true) orelse continue;
            try self.container_dictionaries.append(self.alloc, .{ .name = check.name, .key = check.key, .witness = witness });
        }
    }

    pub fn recordOfType(ty: *const Ty) ?usize {
        return switch (ty.*) {
            .record => |idx| idx,
            .applied => |ap| if (ap.kind == .record) ap.decl_idx else null,
            .collection => |c| c.elem_record,
            .vec => |v| v.elem_record,
            .view => |v| v.target_record orelse recordOfType(v.target),
            .path_borrow => |pb| recordOfType(pb.base),
            else => null,
        };
    }

    pub fn isHashableEqKey(ty: *const Ty) bool {
        return switch (ty.*) {
            .int, .int_range, .bool, .string, .unit, .type_var, .err => true,
            .record, .adt => true,
            .applied => |ap| blk: {
                if (ap.kind == .opaque_ty) break :blk false;
                for (ap.args) |el| if (!isHashableEqKey(el)) break :blk false;
                break :blk true;
            },
            .option => |inner| isHashableEqKey(inner),
            .result => |res| isHashableEqKey(res.ok) and isHashableEqKey(res.err),
            .tuple => |elems| blk: {
                for (elems) |el| if (!isHashableEqKey(el)) break :blk false;
                break :blk true;
            },
            else => false,
        };
    }

    pub fn extractAuthorizedPaths(self: *Analyzer, span: ast.Span, ty: *const Ty) std.mem.Allocator.Error!?[]const usize {
        switch (ty.*) {
            .path_borrow => |pb| {
                const ridx = recordOfType(pb.base) orelse return null;
                const fields = self.record_defs.items[ridx].fields;
                var list: std.ArrayList(usize) = .empty;
                for (pb.paths) |fp| {
                    if (fp.len == 0) continue;
                    const fname = fp[0].slice(self.source);
                    var found: ?usize = null;
                    for (fields, 0..) |f, i| {
                        if (std.mem.eql(u8, f.name, fname)) {
                            found = i;
                            break;
                        }
                    }
                    if (found) |fi| {
                        try list.append(self.alloc, fi);
                    } else {
                        self.addError(.unauthorized_field_access, fp[0], "unknown field in path borrow contract");
                    }
                }
                _ = span;
                return try list.toOwnedSlice(self.alloc);
            },
            else => return null,
        }
    }

    pub const TypeBitInfo = struct {
        bits: u16,
        signed: bool,
        size: usize,
        alignment: usize,
        packable: bool,
    };

    pub fn recordTypeBitInfo(self: *const Analyzer, ridx: usize, depth: u8) TypeBitInfo {
        if (depth > 8 or ridx >= self.record_defs.items.len) {
            return .{ .bits = 0, .signed = false, .size = 8, .alignment = 8, .packable = false };
        }
        const rdef = &self.record_defs.items[ridx];
        if (!rdef.fields_resolved) {
            return .{ .bits = 0, .signed = false, .size = 8, .alignment = 8, .packable = false };
        }
        if (rdef.fields.len == 0) {
            return .{ .bits = 0, .signed = false, .size = 0, .alignment = 1, .packable = false };
        }
        var cursor: usize = 0;
        var max_align: usize = 1;
        for (rdef.fields) |f| {
            const inner = self.typeBitInfoDepth(f.ty, depth + 1);
            const a = @max(@as(usize, 1), inner.alignment);
            if (a > max_align) max_align = a;
            cursor = layout.alignUp(cursor, a) + inner.size;
        }
        const total = layout.alignUp(cursor, max_align);
        return .{
            .bits = @min(@as(u16, 65535), @as(u16, @intCast(total * 8))),
            .signed = false,
            .size = total,
            .alignment = max_align,
            .packable = false,
        };
    }

    pub fn typeBitInfo(self: *const Analyzer, ty: *const Ty) TypeBitInfo {
        return self.typeBitInfoDepth(ty, 0);
    }

    pub fn typeBitInfoDepth(self: *const Analyzer, ty: *const Ty, depth: u8) TypeBitInfo {
        switch (ty.*) {
            .int => |it| {
                const slot = layout.naturalSlot(it.bits);
                return .{ .bits = it.bits, .signed = it.signed, .size = slot.size, .alignment = slot.alignment, .packable = it.bits > 0 and it.bits % 8 != 0 };
            },
            .int_range => |ir| {
                const slot = layout.naturalSlot(ir.synthesized.bits);
                return .{ .bits = ir.synthesized.bits, .signed = ir.synthesized.signed, .size = slot.size, .alignment = slot.alignment, .packable = ir.synthesized.bits > 0 and ir.synthesized.bits % 8 != 0 };
            },
            .bool => {
                const slot = layout.naturalSlot(1);
                return .{ .bits = 1, .signed = false, .size = slot.size, .alignment = slot.alignment, .packable = true };
            },
            .f32 => return .{ .bits = 32, .signed = false, .size = 4, .alignment = 4, .packable = false },
            .f64 => return .{ .bits = 64, .signed = false, .size = 8, .alignment = 8, .packable = false },
            .adt => |aidx| {
                const adt_def = self.adt_defs.items[aidx];
                const adt_lay = layout.planCompactADT(adt_def.variants.len, adt_def.max_payload_bits);
                return .{
                    .bits = @max(@as(u16, 1), adt_lay.total_bits),
                    .signed = false,
                    .size = adt_lay.total_bytes,
                    .alignment = layout.naturalAlignment(adt_lay.total_bytes),
                    .packable = adt_lay.can_share_byte,
                };
            },
            .opaque_ty => return .{ .bits = 64, .signed = false, .size = 8, .alignment = 8, .packable = false },
            .collection, .slice, .string => {
                const slot = layout.naturalSlot(128);
                return .{ .bits = 128, .signed = false, .size = slot.size, .alignment = slot.alignment, .packable = false };
            },
            .record => |ridx| return self.recordTypeBitInfo(ridx, depth),
            .applied => |ap| switch (ap.kind) {
                .record => return self.recordTypeBitInfo(ap.decl_idx, depth),
                .adt => {
                    const aty = Ty{ .adt = ap.decl_idx };
                    return self.typeBitInfoDepth(&aty, depth);
                },
                .opaque_ty => return .{ .bits = 64, .signed = false, .size = 8, .alignment = 8, .packable = false },
            },
            else => return .{ .bits = 64, .signed = false, .size = 8, .alignment = 8, .packable = false },
        }
    }

    pub fn resolveType(self: *Analyzer, ty_ast: *const ast.TypeExpr) std.mem.Allocator.Error!*const Ty {
        switch (ty_ast.*) {
            .primitive => |p| return switch (p.prim) {
                .unsigned => |bits| try self.allocTy(.{ .int = .{ .signed = false, .bits = bits } }),
                .signed => |bits| try self.allocTy(.{ .int = .{ .signed = true, .bits = bits } }),
                .f32 => try self.allocTy(.f32),
                .f64 => try self.allocTy(.f64),
                .bool => try self.allocTy(.bool),
            },
            .int_range => |ir| {
                const lo_val = evalConstInt(self.source, ir.lo) orelse {
                    self.addError(.invalid_int_range, ir.span, "Int(...) lower bound must be a compile-time constant integer");
                    return try self.allocTy(.err);
                };
                const raw_hi = evalConstInt(self.source, ir.hi) orelse {
                    self.addError(.invalid_int_range, ir.span, "Int(...) upper bound must be a compile-time constant integer");
                    return try self.allocTy(.err);
                };
                const hi_val: i128 = if (ir.inclusive) raw_hi else raw_hi - 1;
                if (lo_val > hi_val) {
                    self.addError(.invalid_int_range, ir.span, "empty or inverted Int(lo..hi) range");
                    return try self.allocTy(.err);
                }
                const range = IntRange{ .bounded = .{ .lo = lo_val, .hi = hi_val } };
                const synth = int_range.inferIntegerType(range) orelse {
                    self.addError(.width_exceeded, ir.span, "Int range exceeds maximum 65535 bits");
                    return try self.allocTy(.err);
                };
                return try self.allocTy(.{ .int_range = .{ .range = range, .synthesized = synth } });
            },
            .named => |n| {
                if (n.path.len == 0) return try self.allocTy(.err);
                const head_name = n.path[n.path.len - 1].slice(self.source);

                if (n.path.len == 1 and n.args.len == 1 and self.isHKTActive(head_name)) {
                    const inner = try self.resolveType(n.args[0]);
                    return try self.allocTy(.{ .hkt_app = .{ .ctor = head_name, .arg = inner } });
                }

                if (std.mem.eql(u8, head_name, "String")) return try self.allocTy(.string);
                if (std.mem.eql(u8, head_name, "Option")) {
                    const elem = if (n.args.len > 0) try self.resolveType(n.args[0]) else try self.allocTy(.err);
                    return try self.allocTy(.{ .option = elem });
                }
                if (std.mem.eql(u8, head_name, "Result")) {
                    const ok_ty = if (n.args.len > 0) try self.resolveType(n.args[0]) else try self.allocTy(.err);
                    const err_ty = if (n.args.len > 1) try self.resolveType(n.args[1]) else try self.allocTy(.err);
                    return try self.allocTy(.{ .result = .{ .ok = ok_ty, .err = err_ty } });
                }
                if (std.mem.eql(u8, head_name, "Collection")) {
                    const elem = if (n.args.len > 0) try self.resolveType(n.args[0]) else try self.allocTy(.err);
                    return try self.allocTy(.{ .collection = .{
                        .elem_record = recordOfType(elem),
                        .elem_ty = elem,
                    } });
                }
                if (std.mem.eql(u8, head_name, "Vec")) {
                    const elem = if (n.args.len > 0) try self.resolveType(n.args[0]) else try self.allocTy(.err);
                    const ridx_opt = recordOfType(elem);
                    if (ridx_opt) |ri| {
                        self.record_defs.items[ri].used_in_dyn_vec = true;
                    }
                    return try self.allocTy(.{ .vec = .{
                        .elem_record = ridx_opt,
                        .elem_ty = elem,
                    } });
                }
                if (std.mem.eql(u8, head_name, "Pool")) {
                    const elem = if (n.args.len == 1) try self.resolveType(n.args[0]) else try self.allocTy(.err);
                    if (n.args.len != 1) self.addError(.type_mismatch, n.span, "Pool(T) requires exactly one payload type");
                    const ridx_opt = recordOfType(elem);
                    if (ridx_opt) |ri| self.record_defs.items[ri].used_in_dyn_vec = true;
                    return try self.allocTy(.{ .pool = .{ .elem_record = ridx_opt, .elem_ty = elem } });
                }
                if (std.mem.eql(u8, head_name, "Map")) {
                    const key_ty = if (n.args.len > 0) try self.resolveType(n.args[0]) else try self.allocTy(.err);
                    const val_ty = if (n.args.len > 1) try self.resolveType(n.args[1]) else try self.allocTy(.err);
                    if (!isHashableEqKey(key_ty)) {
                        self.addError(.type_mismatch, n.span, "Map key type must satisfy deterministic Eq and Hash (floats, views, and mutable handles are not valid keys)");
                    }
                    return try self.allocTy(.{ .map = .{
                        .key_ty = key_ty,
                        .val_ty = val_ty,
                        .key_dictionary = try self.resolveContainerDictionary(n.args, 2, key_ty, n.span),
                    } });
                }
                if (std.mem.eql(u8, head_name, "Set")) {
                    const elem = if (n.args.len > 0) try self.resolveType(n.args[0]) else try self.allocTy(.err);
                    if (!isHashableEqKey(elem)) {
                        self.addError(.type_mismatch, n.span, "Set element type must satisfy deterministic Eq and Hash (floats, views, and mutable handles are not valid elements)");
                    }
                    return try self.allocTy(.{ .set = .{
                        .elem_ty = elem,
                        .key_dictionary = try self.resolveContainerDictionary(n.args, 1, elem, n.span),
                    } });
                }
                if (std.mem.eql(u8, head_name, "Deque")) {
                    const elem = if (n.args.len > 0) try self.resolveType(n.args[0]) else try self.allocTy(.err);
                    return try self.allocTy(.{ .deque = .{
                        .elem_ty = elem,
                    } });
                }
                if (std.mem.eql(u8, head_name, "View")) {
                    const target = if (n.args.len > 0) try self.resolveType(n.args[0]) else try self.allocTy(.err);
                    var mode: ast.BorrowMode = .shared;
                    if (n.args.len > 1 and n.args[1].* == .named and n.args[1].named.path.len > 0) {
                        const mstr = n.args[1].named.path[0].slice(self.source);
                        if (std.mem.eql(u8, mstr, "Exclusive")) mode = .exclusive;
                    }
                    return try self.allocTy(.{ .view = .{
                        .mode = mode,
                        .target = target,
                        .target_record = recordOfType(target),
                    } });
                }

                if (n.path.len >= 2) {
                    const mod_alias = n.path[0].slice(self.source);
                    const tname = n.path[n.path.len - 1].slice(self.source);
                    if (self.resolveImportedModule(self.current_module_id, mod_alias)) |target_mod| {
                        if (self.findRecordInModule(target_mod, tname)) |ridx| {
                            if (!self.record_defs.items[ridx].is_pub and target_mod != self.current_module_id) {
                                self.addError(.visibility_error, n.span, "cannot use private record type from imported module");
                            }
                            const rdef = self.record_defs.items[ridx];
                            return try self.makeAppliedOrNominal(.record, ridx, n.args, rdef.type_params, rdef.constraints, n.span);
                        }
                        if (self.findADTInModule(target_mod, tname)) |aidx| {
                            if (!self.adt_defs.items[aidx].is_pub and target_mod != self.current_module_id) {
                                self.addError(.visibility_error, n.span, "cannot use private type from imported module");
                            }
                            const adef = self.adt_defs.items[aidx];
                            return try self.makeAppliedOrNominal(.adt, aidx, n.args, adef.type_params, adef.constraints, n.span);
                        }
                        if (self.findOpaqueInModule(target_mod, tname)) |oidx| {
                            if (!self.opaque_defs.items[oidx].is_pub and target_mod != self.current_module_id) {
                                self.addError(.visibility_error, n.span, "cannot use private opaque type from imported module");
                            }
                            return try self.allocTy(.{ .opaque_ty = oidx });
                        }
                        if (self.findTypeAliasInModule(target_mod, tname)) |ta| {
                            if (!ta.is_pub and target_mod != self.current_module_id) {
                                self.addError(.visibility_error, n.span, "cannot use private type alias from imported module");
                            }
                            return ta.ty;
                        }
                        self.addError(.unknown_type, n.span, "unknown type name in imported module");
                        return try self.allocTy(.err);
                    }
                    return try self.allocTy(.{ .type_var = head_name });
                }

                if (self.findRecordInModule(self.current_module_id, head_name)) |ridx| {
                    const rdef = self.record_defs.items[ridx];
                    return try self.makeAppliedOrNominal(.record, ridx, n.args, rdef.type_params, rdef.constraints, n.span);
                }
                if (self.findADTInModule(self.current_module_id, head_name)) |aidx| {
                    const adef = self.adt_defs.items[aidx];
                    return try self.makeAppliedOrNominal(.adt, aidx, n.args, adef.type_params, adef.constraints, n.span);
                }
                if (self.findOpaqueInModule(self.current_module_id, head_name)) |oidx| {
                    return try self.allocTy(.{ .opaque_ty = oidx });
                }
                if (self.findTypeAliasInModule(self.current_module_id, head_name)) |ta| {
                    return ta.ty;
                }
                if (self.memberImportTarget(self.current_module_id, head_name)) |target_mod| {
                    if (self.findRecordInModule(target_mod, head_name)) |ridx| {
                        if (!self.record_defs.items[ridx].is_pub and target_mod != self.current_module_id) {
                            self.addError(.visibility_error, n.span, "cannot import private record type");
                        }
                        const rdef = self.record_defs.items[ridx];
                        return try self.makeAppliedOrNominal(.record, ridx, n.args, rdef.type_params, rdef.constraints, n.span);
                    }
                    if (self.findADTInModule(target_mod, head_name)) |aidx| {
                        if (!self.adt_defs.items[aidx].is_pub and target_mod != self.current_module_id) {
                            self.addError(.visibility_error, n.span, "cannot import private type");
                        }
                        const adef = self.adt_defs.items[aidx];
                        return try self.makeAppliedOrNominal(.adt, aidx, n.args, adef.type_params, adef.constraints, n.span);
                    }
                    if (self.findOpaqueInModule(target_mod, head_name)) |oidx| {
                        if (!self.opaque_defs.items[oidx].is_pub and target_mod != self.current_module_id) {
                            self.addError(.visibility_error, n.span, "cannot import private opaque type");
                        }
                        return try self.allocTy(.{ .opaque_ty = oidx });
                    }
                    if (self.findTypeAliasInModule(target_mod, head_name)) |ta| {
                        if (!ta.is_pub and target_mod != self.current_module_id) {
                            self.addError(.visibility_error, n.span, "cannot import private type alias");
                        }
                        return ta.ty;
                    }
                }
                if (self.module_slices.len == 0 or self.namespace_modules.contains(self.current_module_id)) {
                    if (self.findRecordIndex(head_name) orelse blk_loc: {
                        for (self.record_defs.items, 0..) |r, idx| {
                            if (std.mem.eql(u8, r.local_name, head_name)) break :blk_loc idx;
                        }
                        break :blk_loc null;
                    }) |ridx| {
                        const rdef = self.record_defs.items[ridx];
                        return try self.makeAppliedOrNominal(.record, ridx, n.args, rdef.type_params, rdef.constraints, n.span);
                    }
                    if (self.findADTIndex(head_name)) |aidx| {
                        const adef = self.adt_defs.items[aidx];
                        return try self.makeAppliedOrNominal(.adt, aidx, n.args, adef.type_params, adef.constraints, n.span);
                    }
                    if (self.findOpaqueIndex(head_name)) |oidx| {
                        return try self.allocTy(.{ .opaque_ty = oidx });
                    }
                    if (self.type_aliases.get(head_name)) |aliased| {
                        return aliased;
                    }
                }
                // Unknown unqualified type name.
                self.addError(.unknown_type, n.span, "unknown type name");
                return try self.allocTy(.err);
            },
            .type_var => |tv| {
                const name = tv.name.slice(self.source);
                if (self.findTypeAliasInModule(self.current_module_id, name)) |ta| return ta.ty;
                if (self.type_aliases.get(name)) |aliased| return aliased;
                return try self.allocTy(.{ .type_var = name });
            },
            .identity => |identity| {
                const target = try self.resolveType(identity.target);
                if (recordOfType(target) == null) {
                    self.addError(.type_mismatch, identity.span, "typed identity @T requires a record payload type");
                    return try self.allocTy(.err);
                }
                return try self.allocTy(.{ .hkt_app = .{ .ctor = "AethelIdentity", .arg = target } });
            },
            .path_borrow => |pb| {
                const base = try self.resolveType(pb.base);
                return try self.allocTy(.{ .path_borrow = .{
                    .base = base,
                    .mode = pb.borrow.mode,
                    .paths = pb.borrow.paths,
                } });
            },
            .fn_type => |ft| {
                const ps = try self.alloc.alloc(*const Ty, ft.params.len);
                for (ft.params, 0..) |pt, i| {
                    ps[i] = try self.resolveType(pt);
                }
                const ret = try self.resolveType(ft.ret);
                return try self.allocTy(.{ .fn_ty = .{ .params = ps, .ret = ret, .is_once = ft.is_once } });
            },
            .tuple => |tp| {
                if (tp.elems.len == 0) return try self.allocTy(.unit);
                const es = try self.alloc.alloc(*const Ty, tp.elems.len);
                for (tp.elems, 0..) |el, i| {
                    es[i] = try self.resolveType(el);
                }
                return try self.allocTy(.{ .tuple = es });
            },
            .slice => |sl| {
                const el = try self.resolveType(sl.elem);
                return try self.allocTy(.{ .slice = .{ .mutable = sl.mutable, .elem = el } });
            },
            .inferred => return try self.allocTy(.err),
        }
    }

    pub fn evalConstInt(source: [:0]const u8, expr: *const ast.Expr) ?i128 {
        return switch (expr.*) {
            .int_lit => |sp| blk: {
                const parsed = int_range.parseIntLiteral(sp.slice(source)) orelse break :blk null;
                if (parsed.value > @as(u128, @intCast(std.math.maxInt(i128)))) break :blk null;
                break :blk @intCast(parsed.value);
            },
            .unary => |u| {
                if (u.op == .neg) {
                    if (u.operand.* == .int_lit) {
                        const parsed = int_range.parseIntLiteral(u.operand.int_lit.slice(source)) orelse return null;
                        if (parsed.value == @as(u128, 1) << 127) return std.math.minInt(i128);
                        if (parsed.value > @as(u128, @intCast(std.math.maxInt(i128)))) return null;
                        return -@as(i128, @intCast(parsed.value));
                    }
                    const inner = evalConstInt(source, u.operand) orelse return null;
                    return std.math.negate(inner) catch null;
                }
                return null;
            },
            .binary => |b| {
                const l = evalConstInt(source, b.left) orelse return null;
                const r = evalConstInt(source, b.right) orelse return null;
                return switch (b.op) {
                    .add => blk: {
                        const res = @addWithOverflow(l, r);
                        break :blk if (res[1] == 0) res[0] else null;
                    },
                    .sub => blk: {
                        const res = @subWithOverflow(l, r);
                        break :blk if (res[1] == 0) res[0] else null;
                    },
                    .mul => blk: {
                        const res = @mulWithOverflow(l, r);
                        break :blk if (res[1] == 0) res[0] else null;
                    },
                    else => null,
                };
            },
            else => null,
        };
    }

    pub fn linkUseLawsToRecords(self: *Analyzer) std.mem.Allocator.Error!void {
        if (self.use_laws_linked) return;
        self.use_laws_linked = true;
        if (self.use_law_selectors.items.len == 0) return;

        // Check duplicate law names within the same namespace module.
        for (self.module.decls, 0..) |d1, i| {
            if (d1.kind != .law_decl) continue;
            const m1 = self.moduleIdOfSpan(d1.span);
            const n1 = d1.kind.law_decl.name.slice(self.source);
            for (self.module.decls[i + 1 ..]) |d2| {
                if (d2.kind != .law_decl) continue;
                if (self.moduleIdOfSpan(d2.span) == m1 and std.mem.eql(u8, n1, d2.kind.law_decl.name.slice(self.source))) {
                    self.addError(.duplicate_decl, d2.kind.law_decl.name, "duplicate law declaration in namespace");
                }
            }
        }

        for (self.use_law_selectors.items) |sel| {
            var matched_any = false;
            for (self.module.decls) |decl| {
                if (decl.kind != .law_decl) continue;
                const lmod = self.moduleIdOfSpan(decl.span);
                const ns = self.namespace_modules.get(lmod) orelse continue;
                const ld = decl.kind.law_decl;
                const lname = ld.name.slice(self.source);
                const full_name = try std.fmt.allocPrint(self.alloc, "{s}.{s}", .{ ns, lname });
                if (!std.mem.eql(u8, sel.selector, ns) and !std.mem.eql(u8, sel.selector, full_name)) continue;
                matched_any = true;
                if (ld.params.len == 0 or ld.params[0].ty == null) continue;
                const prev_mod = self.current_module_id;
                self.current_module_id = lmod;
                const rty = try self.resolveType(ld.params[0].ty.?);
                self.current_module_id = prev_mod;
                if (recordOfType(rty)) |ridx| {
                    var already = false;
                    for (self.record_defs.items[ridx].invariants.items) |inv| {
                        if (std.mem.eql(u8, inv.name, full_name)) {
                            already = true;
                            break;
                        }
                    }
                    if (!already) {
                        try self.record_defs.items[ridx].invariants.append(self.alloc, .{
                            .name = full_name,
                            .param_name = ld.params[0].name.slice(self.source),
                            .clauses = ld.clauses,
                            .span = decl.span,
                        });
                    }
                }
            }
            if (!matched_any) {
                self.addError(.unknown_ident, sel.span, "unknown law in 'use law' declaration");
            }
        }
    }

    pub fn evalInitFieldRange(self: *Analyzer, fv: *const ast.Expr, fallback_ty: *const Ty) ?IntRange {
        if (evalConstInt(self.source, fv)) |v| return .{ .bounded = .{ .lo = v, .hi = v } };
        if (fv.* == .ident) {
            if (self.lookupVar(fv.ident.slice(self.source))) |vb| {
                if (vb.range) |r| return r;
            }
        }
        return fallback_ty.rangeOf();
    }

    pub fn evalExprRangeWithRecFields(
        self: *const Analyzer,
        e: *const ast.Expr,
        param_name: []const u8,
        field_names: []const []const u8,
        field_ranges: []const ?IntRange,
    ) ?IntRange {
        if (evalConstInt(self.source, e)) |v| return .{ .bounded = .{ .lo = v, .hi = v } };
        switch (e.*) {
            .field => |fld| {
                if (fld.target.* == .ident and std.mem.eql(u8, fld.target.ident.slice(self.source), param_name)) {
                    const fname = fld.name.slice(self.source);
                    for (field_names, 0..) |fnm, i| {
                        if (std.mem.eql(u8, fnm, fname)) return field_ranges[i];
                    }
                }
                return null;
            },
            .binary => |b| {
                const lr_raw = self.evalExprRangeWithRecFields(b.left, param_name, field_names, field_ranges) orelse return null;
                const rr_raw = self.evalExprRangeWithRecFields(b.right, param_name, field_names, field_ranges) orelse return null;
                if (lr_raw != .bounded or rr_raw != .bounded) return null;
                const lr = lr_raw.bounded;
                const rr = rr_raw.bounded;
                return switch (b.op) {
                    .add => .{ .bounded = .{ .lo = lr.lo + rr.lo, .hi = lr.hi + rr.hi } },
                    .sub => .{ .bounded = .{ .lo = lr.lo - rr.hi, .hi = lr.hi - rr.lo } },
                    .sub_sat => .{ .bounded = .{ .lo = @max(@as(i128, 0), lr.lo - rr.hi), .hi = @max(@as(i128, 0), lr.hi - rr.lo) } },
                    .add_sat => .{ .bounded = .{ .lo = lr.lo + rr.lo, .hi = lr.hi + rr.hi } },
                    else => null,
                };
            },
            else => return null,
        }
    }

    pub fn exprSameFieldPath(self: *const Analyzer, a: *const ast.Expr, b: *const ast.Expr) bool {
        if (a.* == .ident and b.* == .ident) {
            return std.mem.eql(u8, a.ident.slice(self.source), b.ident.slice(self.source));
        }
        if (a.* == .field and b.* == .field) {
            return std.mem.eql(u8, a.field.name.slice(self.source), b.field.name.slice(self.source)) and
                self.exprSameFieldPath(a.field.target, b.field.target);
        }
        return false;
    }

    pub fn checkRecordInvariantClause(
        self: *Analyzer,
        inv: RecordInvariant,
        ridx: usize,
        field_ranges: []const ?IntRange,
        field_exprs: ?[]const ?*const ast.Expr,
        err_span: ast.Span,
    ) void {
        const rdef = self.record_defs.items[ridx];
        var fnames_buf: [64][]const u8 = undefined;
        const n = @min(rdef.fields.len, 64);
        for (0..n) |i| fnames_buf[i] = rdef.fields[i].name;
        const fnames = fnames_buf[0..n];

        for (inv.clauses) |cl| {
            const pred = switch (cl) {
                .always => |a| a.expr,
                .expr => |e| e.expr,
                else => continue,
            };
            if (pred.* == .binary) {
                const b = pred.binary;
                // Symbolic equality check at record literals: e.g. `Character { x: next, y: next }`
                if (b.op == .eq and field_exprs != null and
                    b.left.* == .field and b.right.* == .field and
                    b.left.field.target.* == .ident and b.right.field.target.* == .ident and
                    std.mem.eql(u8, b.left.field.target.ident.slice(self.source), inv.param_name) and
                    std.mem.eql(u8, b.right.field.target.ident.slice(self.source), inv.param_name))
                {
                    const lf = self.findRecordField(ridx, b.left.field.name.slice(self.source));
                    const rf = self.findRecordField(ridx, b.right.field.name.slice(self.source));
                    if (lf != null and rf != null and lf.? < field_exprs.?.len and rf.? < field_exprs.?.len) {
                        if (field_exprs.?[lf.?]) |le| {
                            if (field_exprs.?[rf.?]) |re| {
                                if (self.exprSameFieldPath(le, re)) continue;
                            }
                        }
                    }
                }
                const lr = self.evalExprRangeWithRecFields(b.left, inv.param_name, fnames, field_ranges[0..n]);
                const rr = self.evalExprRangeWithRecFields(b.right, inv.param_name, fnames, field_ranges[0..n]);
                if (lr != null and rr != null and lr.? == .bounded and rr.? == .bounded) {
                    const l = lr.?.bounded;
                    const r = rr.?.bounded;
                    const ok = switch (b.op) {
                        .eq => l.lo == l.hi and r.lo == r.hi and l.lo == r.lo,
                        .ne => l.hi < r.lo or r.hi < l.lo,
                        .lt => l.hi < r.lo,
                        .le => l.hi <= r.lo,
                        .gt => l.lo > r.hi,
                        .ge => l.lo >= r.hi,
                        else => false,
                    };
                    if (ok) continue;
                }
            }
            const msg = std.fmt.allocPrint(self.alloc, "FALSIFIED {s}: record invariant violated", .{inv.name}) catch "record invariant violated";
            self.addError(.law_violation, err_span, msg);
        }
    }

    pub fn synthesizeRecordLayout(
        self: *Analyzer,
        ridx: usize,
        computed: []bool,
        in_progress: []bool,
        out: []CheckedRecord,
    ) std.mem.Allocator.Error!void {
        if (computed[ridx]) return;
        if (in_progress[ridx]) return;
        in_progress[ridx] = true;
        const rdef = &self.record_defs.items[ridx];
        const schemas = try self.alloc.alloc(layout.FieldSchema, rdef.fields.len);
        for (rdef.fields, 0..) |f, fi| {
            var info = self.typeBitInfo(f.ty);
            if (f.ty.* == .record) {
                const inner_ri = f.ty.record;
                if (inner_ri < self.record_defs.items.len and !in_progress[inner_ri]) {
                    try self.synthesizeRecordLayout(inner_ri, computed, in_progress, out);
                    if (computed[inner_ri]) {
                        const inner_rl = out[inner_ri].record_layout;
                        info.size = inner_rl.size;
                        info.alignment = inner_rl.alignment;
                        info.bits = @min(@as(u16, 65535), @as(u16, @intCast(inner_rl.size * 8)));
                        info.packable = false;
                    }
                }
            }
            const addr_taken = fi < rdef.address_taken_fields.len and rdef.address_taken_fields[fi];
            schemas[fi] = .{
                .name = f.name,
                .bits = @max(@as(u16, 1), info.bits),
                .signed = info.signed,
                .addressable_size = info.size,
                .addressable_align = info.alignment,
                .is_packable = info.packable and !addr_taken and rdef.type_params.len == 0,
            };
        }
        const flat_naive = try layout.planFlatCLayout(self.alloc, schemas);
        const base_naive = if (rdef.is_flat_c)
            flat_naive
        else
            try layout.planRecordLayout(self.alloc, schemas, rdef.conflicts.items);
        var unpacked_any = false;
        if (rdef.auto_layout_requested and !rdef.is_flat_c) {
            for (schemas, 0..) |*sc, fi| {
                if (sc.is_packable and fi < rdef.hot_fields.len and
                    layout.shouldUnpackHotInL1(rdef.hot_fields[fi], rdef.observed_collection_len, base_naive.size))
                {
                    sc.is_packable = false;
                    unpacked_any = true;
                }
            }
        }
        const base_planned = if (rdef.is_flat_c or !unpacked_any)
            base_naive
        else
            try layout.planRecordLayout(self.alloc, schemas, rdef.conflicts.items);

        var hot_count: usize = 0;
        var hot_bytes: usize = 0;
        if (!rdef.is_flat_c) {
            for (rdef.hot_fields, 0..) |is_h, fi| {
                if (is_h) {
                    hot_count += 1;
                    hot_bytes += @max(@as(usize, 1), schemas[fi].addressable_size);
                }
            }
        }

        var auto_decision: ?layout.AutoLayoutDecision = null;
        if (rdef.auto_layout_requested) {
            if (rdef.has_rust_soa_query) {
                rdef.collection_layout = .soa;
            } else {
                const decision = layout.selectAutoCollectionLayout(.{
                    .total_record_bytes = @max(@as(usize, 1), base_planned.size),
                    .hot_record_bytes = hot_bytes,
                    .hot_field_count = hot_count,
                    .total_field_count = rdef.fields.len,
                    .has_simd_loop = rdef.simd_loop_seen,
                    .observed_len = rdef.observed_collection_len,
                });
                auto_decision = decision;
                rdef.collection_layout = decision.selected;
            }
        }

        var final_planned = base_planned;
        if (!rdef.is_flat_c and hot_count > 0 and hot_count < rdef.fields.len and rdef.fields.len > 1) {
            const orig_indices = try self.alloc.alloc(usize, rdef.fields.len);
            for (orig_indices, 0..) |*idx_slot, fi| idx_slot.* = fi;
            const reordered_idx = try layout.reorderHotFieldsFirst(usize, self.alloc, orig_indices, rdef.hot_fields);
            const pos_of = try self.alloc.alloc(usize, rdef.fields.len);
            const reordered_schemas = try self.alloc.alloc(layout.FieldSchema, rdef.fields.len);
            for (reordered_idx, 0..) |orig_fi, new_pos| {
                pos_of[orig_fi] = new_pos;
                reordered_schemas[new_pos] = schemas[orig_fi];
            }
            const remapped_conflicts = try self.alloc.alloc(layout.ConflictPair, rdef.conflicts.items.len);
            for (rdef.conflicts.items, 0..) |cp, ci| {
                remapped_conflicts[ci] = .{ .a = pos_of[cp.a], .b = pos_of[cp.b] };
            }
            const reordered_planned = try layout.planRecordLayout(self.alloc, reordered_schemas, remapped_conflicts);
            const restored_fields = try self.alloc.alloc(layout.FieldPlacement, rdef.fields.len);
            for (reordered_idx, 0..) |orig_fi, new_pos| {
                restored_fields[orig_fi] = reordered_planned.fields[new_pos];
            }
            final_planned = .{
                .size = reordered_planned.size,
                .alignment = reordered_planned.alignment,
                .fields = restored_fields,
            };
        }

        var lift_strat: ?rust_lift.RustLiftStrategy = null;
        var lift_obs: rust_lift.RustObs = .closed_opaque;
        if (rdef.is_flat_c) {
            if (rdef.participates_in_rust or rdef.rust_derives.len > 0) {
                lift_strat = .flat_pinned;
                lift_obs = .c_abi_pinned;
            }
        } else if (rdef.participates_in_rust and rdef.collection_layout == null and !rdef.is_packed_attr and rdef.fields.len > 0) {
            const permuted = try layout.planPermutedFlatLayout(self.alloc, schemas);
            var has_subbyte_or_bool = false;
            var all_scalar = true;
            for (rdef.fields) |f| {
                switch (f.ty.*) {
                    .bool => has_subbyte_or_bool = true,
                    .int => |it| {
                        if (it.bits < 8 or it.bits % 8 != 0) has_subbyte_or_bool = true;
                    },
                    .f32, .f64 => {},
                    else => all_scalar = false,
                }
            }
            const slice_projected = if (self.user_rust_source) |urs|
                rust_lift.anyFnProjectsSliceElemField(urs, rdef.local_name)
            else
                false;
            if (!rdef.has_pod_derive and all_scalar and has_subbyte_or_bool and !slice_projected) {
                const compact = try layout.forceCompactLayout(self.alloc, schemas);
                if (compact.size < permuted.size) {
                    lift_strat = .bit_packed_iso;
                    lift_obs = if (rdef.rust_derives.len > 0) .trait_only else .closed_opaque;
                    final_planned = compact;
                } else {
                    lift_strat = .permuted_zero_pad;
                    lift_obs = .field_projected;
                    final_planned = permuted;
                }
            } else {
                lift_strat = .permuted_zero_pad;
                lift_obs = .field_projected;
                final_planned = permuted;
            }
        }

        if (rdef.has_pod_derive) {
            var sum_sizes: usize = 0;
            var all_pod_safe = rdef.fields.len > 0;
            for (rdef.fields, 0..) |f, fi| {
                sum_sizes += schemas[fi].addressable_size;
                if (!self.isPodBitPatternSafeTy(f.ty, 0)) {
                    all_pod_safe = false;
                }
            }
            if (!all_pod_safe or sum_sizes != final_planned.size) {
                self.addError(.invalid_ffi_type, rdef.span, "@derive(rust, \"bytemuck::Pod\") requires non-empty @layout(flat) record with zero implicit padding and no bool/@opaque fields");
            }
        }

        out[ridx] = .{
            .name = rdef.name,
            .local_name = rdef.local_name,
            .span = rdef.span,
            .fields = rdef.fields,
            .conflicts = try rdef.conflicts.toOwnedSlice(self.alloc),
            .record_layout = final_planned,
            .collection_layout = rdef.collection_layout,
            .hot_fields = rdef.hot_fields,
            .auto_layout_decision = auto_decision,
            .is_flat_c = rdef.is_flat_c,
            .rust_derives = rdef.rust_derives,
            .rust_attrs = rdef.rust_attrs,
            .has_pod_derive = rdef.has_pod_derive,
            .rust_lift_strategy = lift_strat,
            .rust_obs = lift_obs,
            .flat_c_size = flat_naive.size,
        };
        if (rdef.collection_layout) |cl| {
            if (!self.hasCollectionNamed(rdef.name)) {
                try self.checked_collections.append(self.alloc, .{
                    .name = rdef.name,
                    .layout = cl,
                    .field_count = @max(@as(usize, 1), rdef.fields.len),
                });
            }
        }
        if (rdef.used_in_dyn_vec) {
            try self.checked_dyn_vecs.append(self.alloc, .{
                .name = rdef.name,
                .layout = rdef.collection_layout orelse .aos,
                .field_count = @max(@as(usize, 1), rdef.fields.len),
            });
        }
        in_progress[ridx] = false;
        computed[ridx] = true;
    }

    pub fn synthesizeAllLayouts(self: *Analyzer) std.mem.Allocator.Error![]CheckedRecord {
        const out = try self.alloc.alloc(CheckedRecord, self.record_defs.items.len);
        const computed = try self.alloc.alloc(bool, self.record_defs.items.len);
        const in_progress = try self.alloc.alloc(bool, self.record_defs.items.len);
        @memset(computed, false);
        @memset(in_progress, false);
        for (0..self.record_defs.items.len) |ridx| {
            try self.synthesizeRecordLayout(ridx, computed, in_progress, out);
        }
        return out;
    }

    pub fn hasCollectionNamed(self: *const Analyzer, name: []const u8) bool {
        for (self.checked_collections.items) |c| {
            if (std.mem.eql(u8, c.name, name)) return true;
        }
        return false;
    }

    pub fn invertCondExpr(self: *Analyzer, cond: *const ast.Expr) std.mem.Allocator.Error!*const ast.Expr {
        if (cond.* == .binary) {
            const b = cond.binary;
            if (invertCmpOp(b.op)) |inv_op| {
                const ptr = try self.alloc.create(ast.Expr);
                ptr.* = .{ .binary = .{
                    .span = b.span,
                    .op = inv_op,
                    .left = b.left,
                    .right = b.right,
                } };
                return ptr;
            }
        }
        const ptr = try self.alloc.create(ast.Expr);
        ptr.* = .{ .unary = .{
            .span = cond.getSpan(),
            .op = .not,
            .operand = cond,
        } };
        return ptr;
    }

    pub fn isTyNonNegativeNat(ty: *const Ty) ?struct { non_neg: bool, lower: ?u64 } {
        return switch (ty.*) {
            .int => |it| if (!it.signed) .{ .non_neg = true, .lower = null } else .{ .non_neg = false, .lower = null },
            .int_range => |ir| switch (ir.range) {
                .bounded => |b| if (b.lo >= 0) .{
                    .non_neg = true,
                    .lower = if (b.lo <= std.math.maxInt(u64)) @intCast(b.lo) else null,
                } else .{ .non_neg = false, .lower = null },
                else => .{ .non_neg = false, .lower = null },
            },
            else => null,
        };
    }

    pub fn collectSymBindingsFromScopes(self: *const Analyzer) std.mem.Allocator.Error![]const law_verifier.SymBinding {
        var out: std.ArrayList(law_verifier.SymBinding) = .empty;
        for (self.scopes.items) |sb| {
            if (isTyNonNegativeNat(sb.ty)) |nn| {
                const eff_lo: ?u64 = blk: {
                    if (sb.range) |r| {
                        if (r == .bounded and r.bounded.lo > 0 and r.bounded.lo <= std.math.maxInt(u64)) {
                            break :blk @intCast(r.bounded.lo);
                        }
                    }
                    break :blk nn.lower;
                };
                try out.append(self.alloc, .{
                    .name = sb.name,
                    .non_negative = nn.non_neg,
                    .min_lower_bound = eff_lo,
                });
            } else {
                try out.append(self.alloc, .{ .name = sb.name, .non_negative = false, .min_lower_bound = null });
            }
            if (recordOfType(sb.ty)) |ridx| {
                const rdef = self.record_defs.items[ridx];
                for (rdef.fields) |rf| {
                    if (isTyNonNegativeNat(rf.ty)) |nn| {
                        const key = try std.fmt.allocPrint(self.alloc, "{s}.{s}", .{ sb.name, rf.name });
                        try out.append(self.alloc, .{
                            .name = key,
                            .non_negative = nn.non_neg,
                            .min_lower_bound = nn.lower,
                        });
                    }
                }
            }
        }
        return try out.toOwnedSlice(self.alloc);
    }

    pub fn collectModuleFnAsts(self: *const Analyzer) std.mem.Allocator.Error![]const law_verifier.FnAstEntry {
        var list: std.ArrayList(law_verifier.FnAstEntry) = .empty;
        for (self.module.decls) |decl| {
            if (decl.kind == .fn_decl) {
                const fd = decl.kind.fn_decl;
                if (!fd.has_body) continue;
                const cname = self.decl_canonical_names.get(decl.span.start) orelse fd.name.slice(self.source);
                try list.append(self.alloc, .{
                    .name = cname,
                    .params = fd.params,
                    .body = fd.body,
                });
            }
        }
        return try list.toOwnedSlice(self.alloc);
    }

    pub fn collectRecordAstInfos(self: *const Analyzer) std.mem.Allocator.Error![]const law_verifier.RecordAstInfo {
        var list: std.ArrayList(law_verifier.RecordAstInfo) = .empty;
        for (self.record_defs.items) |rdef| {
            var fs = try self.alloc.alloc(law_verifier.RecordFieldRuntime, rdef.fields.len);
            for (rdef.fields, 0..) |rf, fi| {
                fs[fi] = .{
                    .name = rf.name,
                    .int_ty = rf.ty.isInteger(),
                    .is_bool = rf.ty.* == .bool,
                };
            }
            try list.append(self.alloc, .{ .name = rdef.name, .fields = fs });
        }
        return try list.toOwnedSlice(self.alloc);
    }

    pub fn isLawByte(ty: *const Ty) bool {
        return ty.* == .int and !ty.int.signed and ty.int.bits == 8;
    }

    pub fn tyToParamDomain(self: *const Analyzer, name: []const u8, ty: *const Ty) std.mem.Allocator.Error!law_verifier.LawParamDomain {
        const inner = if (ty.* == .view) ty.view.target else ty;
        switch (inner.*) {
            .bool => return .{ .name = name, .kind = .bool_ty },
            .int => |it| return .{ .name = name, .kind = .{ .int_ty = .{ .int_ty = it, .range = inner.rangeOf() } } },
            .int_range => |ir| return .{ .name = name, .kind = .{ .int_ty = .{ .int_ty = ir.synthesized, .range = ir.range } } },
            .option => |payload| {
                const domain = try self.alloc.create(law_verifier.LawParamDomain);
                domain.* = try self.tyToParamDomain(name, payload);
                return .{ .name = name, .kind = .{ .option_ty = domain } };
            },
            .fn_ty => |ft| {
                if (ft.params.len == 1 and isLawByte(ft.params[0])) {
                    if (isLawByte(ft.ret)) return .{ .name = name, .kind = .fn_scalar_ty };
                    if (ft.ret.* == .option and isLawByte(ft.ret.option)) return .{ .name = name, .kind = .fn_opt_ty };
                }
                return .{ .name = name, .kind = .other };
            },
            .record => |ridx| {
                const rdef = self.record_defs.items[ridx];
                var fs = try self.alloc.alloc(law_verifier.ParamFieldInfo, rdef.fields.len);
                for (rdef.fields, 0..) |rf, fi| {
                    fs[fi] = .{
                        .name = rf.name,
                        .int_ty = rf.ty.isInteger(),
                        .range = rf.ty.rangeOf(),
                        .is_bool = rf.ty.* == .bool,
                    };
                }
                return .{ .name = name, .kind = .{ .record_ty = .{ .record_name = rdef.name, .fields = fs } } };
            },
            .adt => |aidx| {
                const adef = self.adt_defs.items[aidx];
                var all_unit = true;
                for (adef.variants) |v| {
                    if (v.field_types.len > 0) {
                        all_unit = false;
                        break;
                    }
                }
                if (all_unit) {
                    return .{ .name = name, .kind = .{ .enum_ty = .{ .adt_name = adef.name, .variant_count = adef.variants.len } } };
                }
                return .{ .name = name, .kind = .other };
            },
            else => return .{ .name = name, .kind = .other },
        }
    }

    pub fn verifyWhileDecreasesStmt(
        self: *Analyzer,
        span: ast.Span,
        cond: *const ast.Expr,
        dec: *const ast.Expr,
        body: ast.Block,
    ) std.mem.Allocator.Error!void {
        if (self.expr_types.get(dec)) |ty| {
            if (ty.* == .int and !ty.int.signed and ty.int.bits == 8) {
                if (law_verifier.byteFieldCountdown(self.alloc, self.source, cond, dec, body)) |result| {
                    switch (result) {
                        .proved => |cert| if (self.current_decreases_certs) |list| try list.append(self.alloc, cert),
                        .failed => |reason| self.addError(.termination_error, span, reason),
                    }
                    return;
                }
            }
        }
        const bindings = try self.collectSymBindingsFromScopes();
        const fn_asts = try self.collectModuleFnAsts();
        switch (law_verifier.verifyWhileDecreases(self.alloc, self.source, fn_asts, cond, dec, body, bindings)) {
            .proved => |cert| {
                if (self.current_decreases_certs) |list| {
                    try list.append(self.alloc, cert);
                }
            },
            .failed => |reason| {
                self.addError(.termination_error, span, reason);
            },
        }
    }

    pub fn verifyRecursiveDecreasesCall(
        self: *Analyzer,
        span: ast.Span,
        arg_exprs: []const *const ast.Expr,
    ) std.mem.Allocator.Error!void {
        const dec = self.current_fn_decreases orelse return;
        for (self.current_fn_params) |parameter| {
            const binding = self.lookupVar(parameter) orelse continue;
            if (!binding.is_param or binding.mutable) {
                self.addError(.termination_error, span, "symbolic recursive descent requires the original immutable parameters");
                return;
            }
        }
        for (self.scopes.items) |binding| {
            if (binding.ty.* == .int_range and !binding.is_param) {
                self.addError(.termination_error, span, "symbolic recursive descent cannot model clamped local bindings");
                return;
            }
        }
        const bindings = try self.collectSymBindingsFromScopes();
        const fn_asts = try self.collectModuleFnAsts();
        switch (law_verifier.verifyRecursiveCallDecreases(
            self.alloc,
            self.source,
            fn_asts,
            self.current_sym_guards.items,
            dec,
            self.current_fn_params,
            arg_exprs,
            bindings,
        )) {
            .proved => |cert| {
                if (self.current_decreases_certs) |list| {
                    try list.append(self.alloc, cert);
                }
            },
            .failed => |reason| {
                self.addError(.termination_error, span, reason);
            },
        }
    }

    pub fn checkFrame(self: *Analyzer, paths: []const ast.FieldPath, span: ast.Span) !?[]const u8 {
        if (paths.len == 0) {
            const msg = "preserves requires a record parameter and field";
            self.addError(.law_violation, span, msg);
            return msg;
        }
        var failure: ?[]const u8 = null;
        for (paths) |fp| {
            const msg: ?[]const u8 = check: {
                if (fp.len != 2) break :check "preserves requires a direct field path of the form parameter.field";
                const vb = self.lookupVar(fp[0].slice(self.source)) orelse break :check "unknown parameter in preserves path";
                const ridx = recordOfType(vb.ty) orelse break :check "preserves path requires a record parameter";
                const fidx = self.findRecordField(ridx, fp[1].slice(self.source)) orelse break :check "preserved field does not exist on record";
                for (self.checked_functions.items) |*cf| {
                    for (cf.writes) |w| {
                        if (w.record_idx == ridx and w.field_idx == fidx)
                            break :check "constitutional law violation: function mutates preserved field";
                    }
                    if (cf.target_record != ridx or std.mem.indexOfScalar(usize, cf.preserves, fidx) != null) continue;
                    const fields = try self.alloc.alloc(usize, cf.preserves.len + 1);
                    @memcpy(fields[0..cf.preserves.len], cf.preserves);
                    fields[cf.preserves.len] = fidx;
                    cf.preserves = fields;
                }
                break :check null;
            };
            if (msg) |reason| {
                self.addError(.law_violation, if (fp.len == 0) span else ast.Span.merge(fp[0], fp[fp.len - 1]), reason);
                if (failure == null) failure = reason;
            }
        }
        return failure;
    }

    pub fn finishLaw(self: *Analyzer, name: []const u8, span: ast.Span, clauses: []CheckedLawClause, certs: []const law_verifier.SymbolicLawCert) !void {
        var verdict: ?LawVerdict = null;
        var detail: []const u8 = "law has no claims";
        var first_witness: ?[]const u8 = null;
        var mixed = false;
        for (clauses) |cl| {
            const v = cl.verdict orelse continue;
            if (verdict != null and verdict.? != v) mixed = true;
            if (first_witness == null) first_witness = cl.counterexample;
            if (verdict == null or lawVerdictPriority(v) > lawVerdictPriority(verdict.?)) {
                verdict = v;
                detail = cl.detail;
            }
        }
        if (mixed and lawVerdictPriority(verdict.?) < lawVerdictPriority(.unverified_symbolic))
            detail = "proved by multiple methods (see clauses)";
        try self.checked_laws.append(self.alloc, .{
            .name = name,
            .span = span,
            .clauses = clauses,
            .verdict = verdict orelse .unverified_symbolic,
            .tier_detail = detail,
            .counterexample = first_witness,
            .symbolic_certs = certs,
        });
    }

    pub fn lawVerdictPriority(verdict: LawVerdict) u8 {
        return switch (verdict) {
            .falsified => 7,
            .violated => 6,
            .unverified_symbolic => 5,
            .proved_tier3_lean => 4,
            .proved_tier2_symbolic => 3,
            .proved_tier1_exhaustive => 2,
            .proved_interval => 1,
            .proved_tier0 => 0,
        };
    }

    pub fn checkLaws(self: *Analyzer, checked_records: []const CheckedRecord) std.mem.Allocator.Error!void {
        _ = checked_records;
        const fn_asts = try self.collectModuleFnAsts();
        const rec_infos = try self.collectRecordAstInfos();

        for (self.module.decls) |decl| {
            self.current_module_id = self.moduleIdOfSpan(decl.span);
            if (decl.kind != .law_decl) continue;
            if (self.namespace_modules.contains(self.current_module_id)) continue;
            const ld = decl.kind.law_decl;
            const lname = ld.name.slice(self.source);

            try self.pushScope();
            defer self.popScope();

            var param_domains = try self.alloc.alloc(law_verifier.LawParamDomain, ld.params.len);
            for (ld.params, 0..) |p, pi| {
                const pty = if (p.ty) |t| try self.resolveType(t) else try self.allocTy(.err);
                const pname = p.name.slice(self.source);
                param_domains[pi] = try self.tyToParamDomain(pname, pty);
                try self.scopes.append(self.alloc, .{
                    .name = pname,
                    .ty = pty,
                    .range = pty.rangeOf(),
                    .mutable = p.mutable,
                    .moved = false,
                    .authorized_paths = null,
                    .decl_span = p.span,
                });
            }

            const sym_bindings = try self.collectSymBindingsFromScopes();
            var sym_ctx = law_verifier.SymCtx{
                .alloc = self.alloc,
                .source = self.source,
                .fns = fn_asts,
                .expr_types = &self.expr_types,
                .resolved_calls = &self.resolved_fn_calls,
            };
            for (sym_bindings) |sb| _ = sym_ctx.bindVar(sb.name, sb.non_negative);

            var guards_ast: std.ArrayList(*const ast.Expr) = .empty;
            var sym_certs: std.ArrayList(law_verifier.SymbolicLawCert) = .empty;
            var has_symbolic_guard = false;
            const clauses = try self.alloc.alloc(CheckedLawClause, ld.clauses.len);

            self.field_ranges.clearRetainingCapacity();
            for (ld.clauses, 0..) |cl, ci| {
                const evidence = &clauses[ci];
                evidence.* = CheckedLawClause.init(cl);
                switch (cl) {
                    .preserves => |pr| {
                        if (try self.checkFrame(pr.paths, pr.span)) |reason| {
                            evidence.verdict = .violated;
                            evidence.detail = reason;
                        } else {
                            evidence.verdict = .proved_tier0;
                            evidence.detail = "Tier 0 (structural frame)";
                        }
                    },
                    .when => |wh| {
                        _ = try self.checkExpr(wh.expr, try self.allocTy(.bool));
                        try self.applyBranchGuard(wh.expr, true);
                        try guards_ast.append(self.alloc, wh.expr);
                        if (wh.expr.* == .binary) {
                            const wb = wh.expr.binary;
                            if (evalConstInt(self.source, wb.left) == null and evalConstInt(self.source, wb.right) == null) {
                                has_symbolic_guard = true;
                            }
                        }
                    },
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
                        _ = try self.checkExpr(goal_expr, try self.allocTy(.bool));

                        const itruth = try self.evalIntervalPredicate(goal_expr, has_symbolic_guard);
                        const interval_proved = (is_never and itruth == .always_false) or (!is_never and itruth == .always_true);
                        if (interval_proved) {
                            evidence.verdict = .proved_interval;
                            evidence.detail = "Tier 2 (interval bounds)";
                            continue;
                        }

                        if (law_verifier.tryProveSymbolicClause(self.alloc, &sym_ctx, guards_ast.items, goal_expr, is_never)) |sym_ok| {
                            evidence.verdict = .proved_tier2_symbolic;
                            evidence.detail = "Tier 2 (symbolic auto-prover)";
                            const cert_name = if (ld.clauses.len <= 1)
                                lname
                            else
                                try std.fmt.allocPrint(self.alloc, "{s}__c{d}", .{ lname, ci });
                            evidence.certificate = cert_name;
                            try sym_certs.append(self.alloc, .{
                                .name = cert_name,
                                .kind = if (is_never) .never else .always,
                                .hyps = sym_ok.hyps,
                                .goal = sym_ok.goal,
                            });
                            continue;
                        }

                        switch (law_verifier.runTier1ClauseResolved(self.alloc, self.source, fn_asts, rec_infos, &self.resolved_fn_calls, param_domains, guards_ast.items, goal_expr, is_never, &self.expr_types)) {
                            .proved_exhaustive => |states| {
                                evidence.verdict = .proved_tier1_exhaustive;
                                evidence.detail = try std.fmt.allocPrint(self.alloc, "Tier 1 (exhaustive, {d} states)", .{states});
                            },
                            .falsified => |witness| {
                                evidence.verdict = .falsified;
                                evidence.counterexample = witness;
                                evidence.detail = witness;
                                const msg = try std.fmt.allocPrint(self.alloc, "constitutional law '{s}' falsified at {s}", .{ lname, witness });
                                self.addError(.law_violation, cl_span, msg);
                            },
                            .inconclusive => {
                                const interval_violated = (is_never and (itruth == .always_true or itruth == .can_fail)) or
                                    (!is_never and (itruth == .always_false or itruth == .can_fail));
                                if (interval_violated) {
                                    evidence.verdict = .violated;
                                    evidence.detail = "constitutional law violated over possible input intervals";
                                    self.addError(.law_violation, cl_span, "constitutional law violated over possible input intervals");
                                }
                            },
                        }
                    },
                }
            }

            try self.finishLaw(lname, decl.span, clauses, try sym_certs.toOwnedSlice(self.alloc));
        }

        try self.checkInstanceLaws(fn_asts, rec_infos);
    }


    pub const resolveTypeWithHKT = traits_mod.resolveTypeWithHKT;
    pub const hktArgNameFromTypeExpr = traits_mod.hktArgNameFromTypeExpr;
    pub const resolveTraitConstraint = traits_mod.resolveTraitConstraint;
    pub const traitHasSuper = traits_mod.traitHasSuper;
    pub const collectTraitAndSuperMethods = traits_mod.collectTraitAndSuperMethods;
    pub const collectTraitAndSuperLaws = traits_mod.collectTraitAndSuperLaws;
    pub const buildTraitSubstMap = traits_mod.buildTraitSubstMap;
    pub const instanceTargetsOverlap = traits_mod.instanceTargetsOverlap;
    pub const registerInstanceDecl = traits_mod.registerInstanceDecl;
    pub const instanceMatchesRequirement = traits_mod.instanceMatchesRequirement;
    pub const instantiateConstraintWitness = traits_mod.instantiateConstraintWitness;
    pub const resolveTraitWitness = traits_mod.resolveTraitWitness;
    pub const checkTraitLawsWellTyped = traits_mod.checkTraitLawsWellTyped;
    pub const checkInstanceBodies = traits_mod.checkInstanceBodies;
    pub const isHKTActive = traits_mod.isHKTActive;
    pub const resolveBrandForConstraints = traits_mod.resolveBrandForConstraints;
    pub const makeAppliedOrNominal = traits_mod.makeAppliedOrNominal;
    pub const pushUsingInstances = traits_mod.pushUsingInstances;
    pub const checkPipeline = traits_mod.checkPipeline;
    pub const checkMapperFnArg = traits_mod.checkMapperFnArg;
    pub const checkExprInnerLambdaWithHint = traits_mod.checkExprInnerLambdaWithHint;
    pub const hktNameFromTy = traits_mod.hktNameFromTy;
    pub const instantiateReturnBrand = traits_mod.instantiateReturnBrand;
    pub const resolveConstraintsList = traits_mod.resolveConstraintsList;
    pub const findTraitMethodCandidate = traits_mod.findTraitMethodCandidate;
    pub const tryCheckTraitMethodCall = traits_mod.tryCheckTraitMethodCall;
    pub const checkInstanceLaws = traits_mod.checkInstanceLaws;
    pub const isFlatCABIScalarOrRecord = ffi_mod.isFlatCABIScalarOrRecord;
    pub const unescapeRustAttrString = ffi_mod.unescapeRustAttrString;
    pub const isAllowedRustHelperNamespace = ffi_mod.isAllowedRustHelperNamespace;
    pub const extractRustAttrNamespace = ffi_mod.extractRustAttrNamespace;
    pub const isValidRustTraitPath = ffi_mod.isValidRustTraitPath;
    pub const parseRustHelperAttrs = ffi_mod.parseRustHelperAttrs;
    pub const parseRustRecordAttrs = ffi_mod.parseRustRecordAttrs;
    pub const isRustBridgeableRecord = ffi_mod.isRustBridgeableRecord;
    pub const isPodBitPatternSafeTy = ffi_mod.isPodBitPatternSafeTy;
    pub const rustCrateNamesMatch = ffi_mod.rustCrateNamesMatch;
    pub const isDeclaredRustTarget = ffi_mod.isDeclaredRustTarget;
    pub const sanitizeRustExtSym = ffi_mod.sanitizeRustExtSym;
    pub const isValidRustFFISliceElem = ffi_mod.isValidRustFFISliceElem;
    pub const validateRustFFICallbackParam = ffi_mod.validateRustFFICallbackParam;
    pub const validateRustFFIType = ffi_mod.validateRustFFIType;
    pub const checkRustFFICallbackArgs = ffi_mod.checkRustFFICallbackArgs;
    pub const rustByteFieldArgument = ffi_mod.rustByteFieldArgument;
    pub const checkRustByteFieldArgument = ffi_mod.checkRustByteFieldArgument;
    pub const checkRustFFISliceAliasing = ffi_mod.checkRustFFISliceAliasing;
    pub const containsAccess = borrow_mod.containsAccess;
    pub const releaseActiveViewById = borrow_mod.releaseActiveViewById;
    pub const hasAlternativeViewFootprint = borrow_mod.hasAlternativeViewFootprint;
    pub const reborrowAlternativeFootprints = borrow_mod.reborrowAlternativeFootprints;
    pub const peekWriteTargetType = borrow_mod.peekWriteTargetType;
    pub const resolveAccessRoot = borrow_mod.resolveAccessRoot;
    pub const checkAuthorizedPathAccess = borrow_mod.checkAuthorizedPathAccess;
    pub const knownBoundValue = borrow_mod.knownBoundValue;
    pub const knownCollectionLength = borrow_mod.knownCollectionLength;
    pub const checkFixedCollectionBound = borrow_mod.checkFixedCollectionBound;
    pub const checkWriteTarget = borrow_mod.checkWriteTarget;
    pub const findRecordField = borrow_mod.findRecordField;
    pub const extractRootIdent = borrow_mod.extractRootIdent;
    pub const fieldsMayOverlap = borrow_mod.fieldsMayOverlap;
    pub const isViewAncestor = borrow_mod.isViewAncestor;
    pub const canActivateView = borrow_mod.canActivateView;
    pub const recordAccess = borrow_mod.recordAccess;
    pub const addConflictEdge = borrow_mod.addConflictEdge;
    pub const extractDynVecBorrowRoot = borrow_mod.extractDynVecBorrowRoot;
    pub const attachSharedBorrowBinding = borrow_mod.attachSharedBorrowBinding;
    pub const checkDynamicContainerMut = borrow_mod.checkDynamicContainerMut;
    pub const recordDynamicContainerRead = borrow_mod.recordDynamicContainerRead;
    pub const recordBindingRead = borrow_mod.recordBindingRead;
    pub const readIntegerOperand = borrow_mod.readIntegerOperand;
    pub const extractPureFieldPath = borrow_mod.extractPureFieldPath;
    pub const lookupFieldRange = borrow_mod.lookupFieldRange;
    pub const setFieldRange = borrow_mod.setFieldRange;
    pub const removeFieldRange = borrow_mod.removeFieldRange;
    pub const invalidateRootFieldRanges = borrow_mod.invalidateRootFieldRanges;
    pub const resolveFieldBaseRange = borrow_mod.resolveFieldBaseRange;
    pub const applyBranchGuard = borrow_mod.applyBranchGuard;
    pub const recordRelationalFact = borrow_mod.recordRelationalFact;
    pub const extractAffineForm = borrow_mod.extractAffineForm;
    pub const extractAccessIndex = borrow_mod.extractAccessIndex;
    pub const provesLe = borrow_mod.provesLe;
    pub const provesLt = borrow_mod.provesLt;
    pub const provesNe = borrow_mod.provesNe;
    pub const slicesDisjoint = borrow_mod.slicesDisjoint;
    pub const elemDisjointFromSlice = borrow_mod.elemDisjointFromSlice;
    pub const accessIndicesDisjoint = borrow_mod.accessIndicesDisjoint;
    pub const emitDisjointCert = borrow_mod.emitDisjointCert;
    pub const verifyReturnedViewOrigin = borrow_mod.verifyReturnedViewOrigin;
    pub const directReturnedByteField = borrow_mod.directReturnedByteField;
    pub const returnedFieldOnArgument = borrow_mod.returnedFieldOnArgument;
    pub const attachReturnedViewBinding = borrow_mod.attachReturnedViewBinding;
    pub const propagateArgEffect = borrow_mod.propagateArgEffect;
    pub const lookupPreAlias = borrow_mod.lookupPreAlias;
    pub const resolvePreExprAlias = borrow_mod.resolvePreExprAlias;
    pub const computeTransitiveCallEffects = borrow_mod.computeTransitiveCallEffects;
    pub const containsParamFieldEffect = borrow_mod.containsParamFieldEffect;
    pub const addParamEffect = borrow_mod.addParamEffect;
    pub const collectPreEffectsBlock = borrow_mod.collectPreEffectsBlock;
    pub const collectPreEffectsStmt = borrow_mod.collectPreEffectsStmt;
    pub const collectPreEffectsExpr = borrow_mod.collectPreEffectsExpr;
    pub const blockMentionsIdent = borrow_mod.blockMentionsIdent;
    pub const assignTargetRootIdent = borrow_mod.assignTargetRootIdent;
    pub const exprMutatesIdent = borrow_mod.exprMutatesIdent;
    pub const stmtMutatesIdent = borrow_mod.stmtMutatesIdent;
    pub const blockMutatesIdent = borrow_mod.blockMutatesIdent;
    pub const lastUseStmtInBlock = borrow_mod.lastUseStmtInBlock;
    pub const lastUseStmtAfter = borrow_mod.lastUseStmtAfter;
    pub const stmtMentionsIdent = borrow_mod.stmtMentionsIdent;
    pub const exprMentionsIdent = borrow_mod.exprMentionsIdent;
    pub const checkConstsAndFunctions = expr_mod.checkConstsAndFunctions;
    pub const checkFunction = expr_mod.checkFunction;
    pub const checkBlockWithViewRelease = expr_mod.checkBlockWithViewRelease;
    pub const checkBlock = expr_mod.checkBlock;
    pub const checkUseStmtDesugar = expr_mod.checkUseStmtDesugar;
    pub const checkStmt = expr_mod.checkStmt;
    pub const findCollectionTargetInExpr = expr_mod.findCollectionTargetInExpr;
    pub const bindPattern = expr_mod.bindPattern;
    pub const finalizeInferredType = expr_mod.finalizeInferredType;
    pub const intRangeFitsFloat = expr_mod.intRangeFitsFloat;
    pub const canWidenNumericLossless = expr_mod.canWidenNumericLossless;
    pub const joinLosslessScalarTy = expr_mod.joinLosslessScalarTy;
    pub const formatRangeDesc = expr_mod.formatRangeDesc;
    pub const reportOverflowDiagnostic = expr_mod.reportOverflowDiagnostic;
    pub const checkAssignmentValue = expr_mod.checkAssignmentValue;
    pub const checkAssignmentValueWithOp = expr_mod.checkAssignmentValueWithOp;
    pub const checkExpr = expr_mod.checkExpr;
    pub const evalStaticBoolCond = expr_mod.evalStaticBoolCond;
    pub const checkExprInner = expr_mod.checkExprInner;
    pub const resolveVisibleRecordIndex = expr_mod.resolveVisibleRecordIndex;
    pub const resolveVisibleADTIndex = expr_mod.resolveVisibleADTIndex;
    pub const mergeCaseArmTy = expr_mod.mergeCaseArmTy;
    pub const patIsCatchAll = expr_mod.patIsCatchAll;
    pub const flattenPat = expr_mod.flattenPat;
    pub const evalPatInt = expr_mod.evalPatInt;
    pub const checkCaseExhaustiveness = expr_mod.checkCaseExhaustiveness;
    pub const lookupConstructorVariant = expr_mod.lookupConstructorVariant;
    pub const builtinPrintKind = expr_mod.builtinPrintKind;
    pub const lookupADTVariantType = expr_mod.lookupADTVariantType;
    pub const isInLocals = expr_mod.isInLocals;
    pub const collectPatNames = expr_mod.collectPatNames;
    pub const collectFreeRefsBlock = expr_mod.collectFreeRefsBlock;
    pub const collectFreeRefsBlockScoped = expr_mod.collectFreeRefsBlockScoped;
    pub const collectFreeRefsExprScoped = expr_mod.collectFreeRefsExprScoped;
    pub const collectionElemTy = expr_mod.collectionElemTy;
    pub const moduleKeyOf = expr_mod.moduleKeyOf;
    pub const stdModuleNsOfKey = expr_mod.stdModuleNsOfKey;
    pub const resolveStdNsForCall = expr_mod.resolveStdNsForCall;
    pub const tryCheckStdIntrinsicCall = expr_mod.tryCheckStdIntrinsicCall;
    pub const tryCheckPoolIntrinsicCall = expr_mod.tryCheckPoolIntrinsicCall;
    pub const checkCall = expr_mod.checkCall;
    pub const combineBinary = expr_mod.combineBinary;
    pub const isTraitDispatchableScalarTarget = expr_mod.isTraitDispatchableScalarTarget;
    pub const resolveNumeralFromInt = expr_mod.resolveNumeralFromInt;
    pub const resolveNumericTraitByName = expr_mod.resolveNumericTraitByName;
    pub const resolveNumericOpTrait = expr_mod.resolveNumericOpTrait;
    pub const isNumericLiteralExpr = expr_mod.isNumericLiteralExpr;
    pub const invertCmpOp = expr_mod.invertCmpOp;
    pub const flipCmpOp = expr_mod.flipCmpOp;
    pub const narrowByCmp = expr_mod.narrowByCmp;
    pub const markHotFieldsSince = expr_mod.markHotFieldsSince;
    pub const isSimdFieldTy = expr_mod.isSimdFieldTy;
    pub const isSimdCmpOp = expr_mod.isSimdCmpOp;
    pub const isSimdCmpExpr = expr_mod.isSimdCmpExpr;
    pub const isSimdVectorExpr = expr_mod.isSimdVectorExpr;
    pub const isSimdAssignStmt = expr_mod.isSimdAssignStmt;
    pub const isSimdIfExpr = expr_mod.isSimdIfExpr;
    pub const isSimdVectorizableLambda = expr_mod.isSimdVectorizableLambda;
    pub const evalIntervalPredicate = expr_mod.evalIntervalPredicate;
};

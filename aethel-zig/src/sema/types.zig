const std = @import("std");
const lexer = @import("../frontend/lexer.zig");
const ast = @import("../frontend/ast.zig");
const int_range = @import("int_range.zig");
const layout = @import("layout.zig");
const law_verifier = @import("../verify/law_verifier.zig");
const rust_lift = @import("../interop/rust_lift.zig");

pub const IntType = int_range.IntType;
pub const IntRange = int_range.IntRange;

pub const ModuleSliceInfo = struct {
    module_id: usize,
    module_key: []const u8,
    start: usize,
    end: usize,
};

pub const SemaDiagnostic = struct {
    span: ast.Span,
    kind: Kind,
    message: []const u8,

    pub const Kind = enum {
        duplicate_decl,
        unknown_type,
        unknown_ident,
        type_mismatch,
        literal_out_of_range,
        potential_overflow,
        width_exceeded,
        invalid_int_range,
        use_after_move,
        mutability_error,
        unauthorized_field_access,
        borrow_conflict,
        fork_data_race,
        invalid_ffi_type,
        law_violation,
        proof_admission_required,
        invalid_layout,
        affine_capture,
        termination_error,
        non_exhaustive_match,
        visibility_error,
    };
};

pub const FnTy = struct {
    params: []const *const Ty,
    ret: *const Ty,
    is_once: bool = false,
};

pub const Ty = union(enum) {
    int: IntType,
    int_range: struct {
        range: IntRange,
        synthesized: IntType,
    },
    f32,
    f64,
    bool,
    string,
    unit,
    record: usize,
    adt: usize,
    opaque_ty: usize,
    applied: struct {
        kind: AppliedKind,
        decl_idx: usize,
        args: []const *const Ty,
        brand_inst: ?[]const u8 = null,

        pub const AppliedKind = enum { record, adt, opaque_ty };
    },
    hkt_app: struct {
        ctor: []const u8,
        arg: *const Ty,
    },
    collection: struct {
        elem_record: ?usize,
        elem_ty: *const Ty,
    },
    vec: struct {
        elem_record: ?usize,
        elem_ty: *const Ty,
    },
    pool: struct {
        elem_record: ?usize,
        elem_ty: *const Ty,
    },
    map: struct {
        key_ty: *const Ty,
        val_ty: *const Ty,
        key_dictionary: []const u8 = "",
    },
    set: struct {
        elem_ty: *const Ty,
        key_dictionary: []const u8 = "",
    },
    deque: struct {
        elem_ty: *const Ty,
    },
    view: struct {
        mode: ast.BorrowMode,
        target: *const Ty,
        target_record: ?usize,
    },
    path_borrow: struct {
        base: *const Ty,
        mode: ?ast.BorrowMode,
        paths: []const ast.FieldPath,
    },
    slice: struct {
        mutable: bool,
        elem: *const Ty,
    },
    tuple: []const *const Ty,
    fn_ty: FnTy,
    option: *const Ty,
    result: struct {
        ok: *const Ty,
        err: *const Ty,
    },
    type_var: []const u8,
    err,

    pub fn isCopyable(self: Ty) bool {
        return switch (self) {
            .int, .int_range, .f32, .f64, .bool, .unit, .type_var, .err => true,
            .string => true,
            .opaque_ty, .collection, .vec, .pool, .map, .set, .deque, .view, .path_borrow, .slice => false,
            .record, .adt => true,
            .applied => |ap| blk: {
                if (ap.kind == .opaque_ty) break :blk false;
                for (ap.args) |el| {
                    if (!el.isCopyable()) break :blk false;
                }
                break :blk true;
            },
            .hkt_app => true,
            .tuple => |elems| blk: {
                for (elems) |el| {
                    if (!el.isCopyable()) break :blk false;
                }
                break :blk true;
            },
            .option => |inner| inner.isCopyable(),
            .result => |res| res.ok.isCopyable() and res.err.isCopyable(),
            .fn_ty => |ft| !ft.is_once,
        };
    }

    pub fn isInteger(self: Ty) ?IntType {
        return switch (self) {
            .int => |t| t,
            .int_range => |ir| ir.synthesized,
            else => null,
        };
    }

    pub fn rangeOf(self: Ty) ?IntRange {
        return switch (self) {
            .int => |t| IntRange.ofType(t),
            .int_range => |ir| ir.range,
            else => null,
        };
    }

    pub fn eql(a: Ty, b: Ty) bool {
        if (@intFromEnum(a) != @intFromEnum(b)) return false;
        return switch (a) {
            .int => |ia| ia.signed == b.int.signed and ia.bits == b.int.bits,
            .int_range => |ra| {
                const rb = b.int_range;
                return ra.synthesized.bits == rb.synthesized.bits and
                    ra.synthesized.signed == rb.synthesized.signed and
                    ra.range.containsRange(rb.range) and rb.range.containsRange(ra.range);
            },
            .f32, .f64, .bool, .string, .unit, .err => true,
            .record => |id| id == b.record,
            .adt => |id| id == b.adt,
            .opaque_ty => |id| id == b.opaque_ty,
            .applied => |aa| blk: {
                const ab = b.applied;
                if (aa.kind != ab.kind or aa.decl_idx != ab.decl_idx or aa.args.len != ab.args.len) break :blk false;
                if (aa.brand_inst != null and ab.brand_inst != null and !std.mem.eql(u8, aa.brand_inst.?, ab.brand_inst.?)) {
                    break :blk false;
                }
                for (aa.args, ab.args) |ea, eb| {
                    if (!ea.eql(eb.*)) break :blk false;
                }
                break :blk true;
            },
            .hkt_app => |ha| std.mem.eql(u8, ha.ctor, b.hkt_app.ctor) and ha.arg.eql(b.hkt_app.arg.*),
            .type_var => |n| std.mem.eql(u8, n, b.type_var),
            .option => |inner| inner.eql(b.option.*),
            .slice => |sa| sa.mutable == b.slice.mutable and sa.elem.eql(b.slice.elem.*),
            .collection => |ca| ca.elem_ty.eql(b.collection.elem_ty.*),
            .vec => |va| va.elem_ty.eql(b.vec.elem_ty.*),
            .pool => |pa| pa.elem_ty.eql(b.pool.elem_ty.*),
            .map => |ma| ma.key_ty.eql(b.map.key_ty.*) and ma.val_ty.eql(b.map.val_ty.*) and std.mem.eql(u8, ma.key_dictionary, b.map.key_dictionary),
            .set => |sa| sa.elem_ty.eql(b.set.elem_ty.*) and std.mem.eql(u8, sa.key_dictionary, b.set.key_dictionary),
            .deque => |da| da.elem_ty.eql(b.deque.elem_ty.*),
            .view => |va| va.mode == b.view.mode and va.target.eql(b.view.target.*),
            .path_borrow => |pa| pa.base.eql(b.path_borrow.base.*),
            .result => |ra| ra.ok.eql(b.result.ok.*) and ra.err.eql(b.result.err.*),
            .tuple => |ta| blk: {
                if (ta.len != b.tuple.len) break :blk false;
                for (ta, b.tuple) |ea, eb| {
                    if (!ea.eql(eb.*)) break :blk false;
                }
                break :blk true;
            },
            .fn_ty => |fa| blk: {
                if (fa.is_once != b.fn_ty.is_once) break :blk false;
                if (!fnParamsIsoMatch(fa.params, b.fn_ty.params)) break :blk false;
                if (!fa.ret.eql(b.fn_ty.ret.*)) break :blk false;
                break :blk true;
            },
        };
    }
};

fn tyCompatForFn(a: *const Ty, b: *const Ty) bool {
    if (a.eql(b.*)) return true;
    if (a.* == .fn_ty and b.* == .fn_ty) {
        return a.fn_ty.is_once == b.fn_ty.is_once and
            a.fn_ty.ret.eql(b.fn_ty.ret.*) and
            fnParamsIsoMatch(a.fn_ty.params, b.fn_ty.params);
    }
    return false;
}

pub fn matchParamsAgainstTy(params: []const *const Ty, ty: *const Ty) bool {
    if (params.len == 0) return ty.* == .unit;
    if (params.len == 1) return tyCompatForFn(params[0], ty);
    if (ty.* != .tuple) return false;
    if (ty.tuple.len == 2) {
        return tyCompatForFn(params[0], ty.tuple[0]) and matchParamsAgainstTy(params[1..], ty.tuple[1]);
    }
    if (ty.tuple.len == params.len) {
        for (params, ty.tuple) |p, t| {
            if (!tyCompatForFn(p, t)) return false;
        }
        return true;
    }
    return false;
}

pub fn fnParamsIsoMatch(a: []const *const Ty, b: []const *const Ty) bool {
    if (a.len == b.len) {
        var all_eq = true;
        for (a, b) |pa, pb| {
            if (!tyCompatForFn(pa, pb)) {
                all_eq = false;
                break;
            }
        }
        if (all_eq) return true;
    }
    if (b.len == 1 and matchParamsAgainstTy(a, b[0])) return true;
    if (a.len == 1 and matchParamsAgainstTy(b, a[0])) return true;
    return false;
}

pub const CheckedField = struct {
    name: []const u8,
    ty: *const Ty,
    bits: u16,
    signed: bool,
    mutable: bool,
    rust_attrs: []const []const u8 = &.{},
};

pub const CheckedRecord = struct {
    name: []const u8,
    local_name: []const u8 = "",
    span: ast.Span,
    fields: []const CheckedField,
    conflicts: []const layout.ConflictPair,
    record_layout: layout.RecordLayout,
    collection_layout: ?layout.CollectionLayout,
    hot_fields: []const bool = &.{},
    auto_layout_decision: ?layout.AutoLayoutDecision = null,
    is_flat_c: bool = false,
    rust_derives: []const []const u8 = &.{},
    rust_attrs: []const []const u8 = &.{},
    has_pod_derive: bool = false,
    rust_lift_strategy: ?rust_lift.RustLiftStrategy = null,
    rust_obs: rust_lift.RustObs = .closed_opaque,
    flat_c_size: usize = 0,
};

pub const PackRegion = struct {
    base: usize,
    len: usize,
};

pub fn computePackRegion(rec: *const CheckedRecord) ?PackRegion {
    var has_packed = false;
    var min_b: usize = std.math.maxInt(usize);
    var max_b: usize = 0;
    for (rec.record_layout.fields) |fp| {
        if (fp.bit_offset != null) {
            has_packed = true;
            if (fp.byte_offset < min_b) min_b = fp.byte_offset;
            const end_b = fp.byte_offset + fp.size;
            if (end_b > max_b) max_b = end_b;
        }
    }
    if (!has_packed or min_b > max_b) return null;
    return .{ .base = min_b, .len = @max(@as(usize, 1), max_b - min_b) };
}

pub const CheckedADTVariant = struct {
    name: []const u8,
    field_types: []const *const Ty,
    field_labels: []const ?[]const u8,
};

pub const CheckedADT = struct {
    name: []const u8,
    span: ast.Span,
    variant_names: []const []const u8,
    variants: []const CheckedADTVariant,
    adt_layout: layout.CompactADTLayout,
};

pub const CheckedCollection = struct {
    name: []const u8,
    layout: layout.CollectionLayout,
    field_count: usize,
};

pub const FieldAccessEffect = struct {
    record_idx: usize,
    field_idx: usize,
    write_val: u8 = 1,
};

pub const BorrowPerm = enum {
    shared,
    reserved,
    active_exclusive,
    frozen,

    pub fn compatible(a: BorrowPerm, b: BorrowPerm) bool {
        return switch (a) {
            .shared => b == .shared or b == .frozen or b == .reserved,
            .frozen => b == .shared or b == .frozen or b == .reserved,
            .reserved => b == .shared or b == .frozen,
            .active_exclusive => false,
        };
    }

    pub fn mirName(self: BorrowPerm) []const u8 {
        return switch (self) {
            .shared => "shared",
            .reserved => "reserved",
            .active_exclusive => "exclusive",
            .frozen => "frozen",
        };
    }
};

pub const PermTraceOp = union(enum) {
    reserve: struct {
        view_id: usize,
        root_name: []const u8,
        record_idx: usize,
        field_idx: ?usize,
        perm: BorrowPerm,
    },
    activate: struct {
        view_id: usize,
    },
    freeze: struct {
        view_id: usize,
    },
    read: struct {
        view_id: usize,
    },
    write: struct {
        view_id: usize,
        val: u8,
    },
    release: struct {
        view_id: usize,
    },
};

pub const AffineForm = struct {
    base: ?[]const u8 = null,
    base_version: u32 = 0,
    base_nonneg: bool = false,
    offset: i64 = 0,

    pub fn eqlVar(a: AffineForm, b: AffineForm) bool {
        if (a.base == null and b.base == null) return true;
        if (a.base != null and b.base != null) {
            return std.mem.eql(u8, a.base.?, b.base.?) and a.base_version == b.base_version;
        }
        return false;
    }

    pub fn isPureNat(self: AffineForm) bool {
        if (self.offset < 0) return false;
        if (self.base != null and !self.base_nonneg) return false;
        return true;
    }
};

pub const SymbolicSlice = struct {
    lo: AffineForm,
    hi: AffineForm,
};

pub const AccessIndex = union(enum) {
    elem: AffineForm,
    slice: SymbolicSlice,
    unknown,
};

pub fn accessIndexEql(a: AccessIndex, b: AccessIndex) bool {
    return switch (a) {
        .elem => |ea| switch (b) {
            .elem => |eb| ea.eqlVar(eb) and ea.offset == eb.offset,
            else => false,
        },
        .slice => |sa| switch (b) {
            .slice => |sb| sa.lo.eqlVar(sb.lo) and sa.lo.offset == sb.lo.offset and
                sa.hi.eqlVar(sb.hi) and sa.hi.offset == sb.hi.offset,
            else => false,
        },
        .unknown => b == .unknown,
    };
}

pub const OrderFact = struct {
    lhs: AffineForm,
    rhs: AffineForm,
    kind: Kind,

    pub const Kind = enum { ne, lt, le };
};

pub const DisjointCertEmit = struct {
    facts: []const OrderFact,
    kind: Kind,

    pub const Kind = union(enum) {
        idx_ne: struct { a: AffineForm, b: AffineForm },
        slice_disjoint: struct { s1: SymbolicSlice, s2: SymbolicSlice },
    };
};

pub const ForkAccessEmit = struct {
    root_name: []const u8,
    record_idx: ?usize,
    field_idx: ?usize,
    index_slot: usize,
    is_write: bool,
};

pub const ForkTaskEmit = struct {
    accesses: []const ForkAccessEmit,
};

pub const ForkCertEmit = struct {
    tasks: []const ForkTaskEmit,
};

pub const CheckedFunction = struct {
    name: []const u8,
    span: ast.Span,
    type_params: []const []const u8 = &.{},
    hkt_params: []const []const u8 = &.{},
    constraint_count: usize = 0,
    param_types: []const *const Ty,
    ret_type: *const Ty,
    reads: []const FieldAccessEffect,
    writes: []const FieldAccessEffect,
    preserves: []const usize,
    target_record: ?usize,
    has_extern_abi: bool,
    rust_sym: ?[]const u8 = null,
    perm_trace: []const PermTraceOp,
    disjoint_certs: []const DisjointCertEmit,
    decreases_certs: []const law_verifier.DecreasesCertEmit = &.{},
    fork_certs: []const ForkCertEmit = &.{},
    returned_origin: ?usize,
};

pub const CheckedTraitParam = struct {
    name: []const u8,
    arity: u8,
};

pub const ResolvedConstraint = struct {
    trait_idx: usize,
    args: []const *const Ty,
    hkt_arg_names: []const ?[]const u8,
};

pub const CheckedTraitMethod = struct {
    name: []const u8,
    params: []const *const Ty,
    ret: *const Ty,
};

pub const CheckedTraitLaw = struct {
    name: []const u8,
    span: ast.Span,
};

pub const CheckedTrait = struct {
    name: []const u8,
    local_name: []const u8,
    params: []const CheckedTraitParam,
    supers: []const ResolvedConstraint,
    methods: []const CheckedTraitMethod,
    laws: []const CheckedTraitLaw,
};

pub const CheckedInstanceMethod = struct {
    local_name: []const u8,
    params: []const *const Ty,
    ret: *const Ty,
    type_params: []const []const u8,
    hkt_params: []const []const u8 = &.{},
    ast_method: ?ast.InstanceMethod = null,
    synth: law_verifier.SynthMethodKind = .none,
    ext_sym: ?[]const u8 = null,
};

pub const CheckedInstance = struct {
    name: []const u8,
    local_name: []const u8,
    module_id: usize,
    is_pub: bool,
    is_default: bool,
    is_external_rust: bool,
    rust_target: ?[]const u8,
    rust_sym: ?[]const u8,
    trait_idx: usize,
    target_tys: []const *const Ty,
    target_hkt_names: []const ?[]const u8,
    type_params: []const []const u8,
    hkt_params: []const []const u8 = &.{},
    constraints: []const ResolvedConstraint,
    methods: []const CheckedInstanceMethod,
    span: ast.Span,
};

pub const ForeignContract = struct {
    aethel_name: []const u8,
    rust_target: ?[]const u8 = null,
    rust_sym: []const u8,
    trait_name: ?[]const u8 = null,
    span: ast.Span,
};

pub const ResolvedWitness = union(enum) {
    concrete: struct {
        inst_idx: usize,
        type_args: []const *const Ty,
        hkt_args: []const ?[]const u8,
        sub_witnesses: []const ResolvedWitness,
    },
    param: usize,
};

pub const ContainerDictionary = struct {
    name: []const u8,
    key: *const Ty,
    witness: ResolvedWitness,
};

pub const CallTraitResolution = struct {
    kind: Kind,
    witnesses: []const ResolvedWitness,
    type_args: []const *const Ty,
    hkt_args: []const ?[]const u8 = &.{},

    pub const Kind = union(enum) {
        constrained_fn: []const u8,
        trait_method: struct {
            method_name: []const u8,
            witness: ResolvedWitness,
        },
    };
};

pub const LawVerdict = enum {
    proved_tier0,
    proved_tier1_exhaustive,
    proved_tier2_symbolic,
    proved_interval,
    proved_tier3_lean,
    falsified,
    unverified_symbolic,
    violated,
};

pub const CheckedLawClause = struct {
    kind: std.meta.Tag(ast.LawClause),
    span: ast.Span,
    verdict: ?LawVerdict,
    detail: []const u8,
    certificate: ?[]const u8 = null,
    counterexample: ?[]const u8 = null,

    pub fn init(cl: ast.LawClause) CheckedLawClause {
        const span = switch (cl) {
            inline else => |c| c.span,
        };
        return .{
            .kind = std.meta.activeTag(cl),
            .span = span,
            .verdict = if (cl == .when) null else .unverified_symbolic,
            .detail = if (cl == .when) "guard for subsequent clauses" else "no proof for this clause",
        };
    }
};

pub const CheckedLaw = struct {
    name: []const u8,
    span: ast.Span,
    verdict: LawVerdict,
    clauses: []const CheckedLawClause = &.{},
    tier_detail: []const u8 = "",
    counterexample: ?[]const u8 = null,
    symbolic_certs: []const law_verifier.SymbolicLawCert = &.{},
};

pub const StdIntrinsicKind = enum {
    vec_new,
    vec_with_capacity,
    vec_len,
    vec_capacity,
    vec_is_empty,
    vec_push,
    vec_pop,
    vec_get,
    vec_set,
    vec_swap_remove,
    vec_reserve,
    vec_clear,
    vec_as_slice,
    vec_as_mut_slice,
    vec_as_collection,
    map_new,
    map_with_capacity,
    map_len,
    map_is_empty,
    map_insert,
    map_put,
    map_get,
    map_contains,
    map_remove,
    map_clear,
    set_new,
    set_with_capacity,
    set_len,
    set_is_empty,
    set_insert,
    set_contains,
    set_remove,
    set_clear,
    deque_new,
    deque_with_capacity,
    deque_len,
    deque_is_empty,
    deque_push_back,
    deque_push_front,
    deque_pop_front,
    deque_pop_back,
    deque_get,
    deque_clear,
    str_len,
    str_is_empty,
    str_eq,
    str_concat,
    str_repeat,
    str_starts_with,
    str_ends_with,
    str_contains,
    str_byte_at,
    str_slice_bytes,
};

pub const StdIntrinsicCall = struct {
    kind: StdIntrinsicKind,
    container_ty: *const Ty,
    recv_is_ptr: bool = false,
};

/// Typed pool operations retained after sema for the validated MIR bridge.
/// The expression key identifies the call; `pool_ty` carries its concrete
/// payload type and receiver mutability was checked before this record exists.
pub const PoolOperation = enum {
    with_capacity,
    spawn,
    despawn,
    get,
    contains,
    len,
    ids,
    as_collection,
};

pub const PoolIntrinsicCall = struct {
    operation: PoolOperation,
    pool_ty: *const Ty,
    payload_ty: *const Ty,
    receiver_is_mutable: bool = false,
};

/// A checked field path rooted at `Pool(T)`, used by identity-indexed
/// projections such as `players.position.x[id]`.
pub const PoolProjection = struct {
    pool_expr: *const ast.Expr,
    pool_ty: *const Ty,
    field_path: []const []const u8,
    value_ty: *const Ty,
};

pub const CheckedModule = struct {
    arena: std.heap.ArenaAllocator,
    source: [:0]const u8,
    records: []const CheckedRecord,
    adts: []const CheckedADT,
    collections: []const CheckedCollection,
    dyn_vecs: []const CheckedCollection = &.{},
    functions: []const CheckedFunction,
    laws: []const CheckedLaw,
    diagnostics: []const SemaDiagnostic,
    expr_types: std.AutoHashMapUnmanaged(*const ast.Expr, *const Ty),
    let_types: std.AutoHashMapUnmanaged(usize, *const Ty),
    const_types: std.StringHashMapUnmanaged(*const Ty),
    call_type_args: std.AutoHashMapUnmanaged(*const ast.Expr, []const *const Ty),
    decl_canonical_names: std.AutoHashMapUnmanaged(usize, []const u8) = .empty,
    resolved_fn_calls: std.AutoHashMapUnmanaged(*const ast.Expr, []const u8) = .empty,
    resolved_idents: std.AutoHashMapUnmanaged(*const ast.Expr, []const u8) = .empty,
    resolved_records: std.AutoHashMapUnmanaged(*const ast.Expr, usize) = .empty,
    alias_types: std.StringHashMapUnmanaged(*const Ty) = .empty,
    traits: []const CheckedTrait = &.{},
    instances: []const CheckedInstance = &.{},
    container_dictionaries: []const ContainerDictionary = &.{},
    foreign_contracts: []const ForeignContract = &.{},
    type_decl_params: std.AutoHashMapUnmanaged(usize, []const []const u8) = .empty,
    call_trait_resolutions: std.AutoHashMapUnmanaged(*const ast.Expr, CallTraitResolution) = .empty,
    numeral_trait_resolutions: std.AutoHashMapUnmanaged(*const ast.Expr, ResolvedWitness) = .empty,
    assign_trait_resolutions: std.AutoHashMapUnmanaged(*const ast.Stmt, CallTraitResolution) = .empty,
    use_desugared_calls: std.AutoHashMapUnmanaged(*const ast.Stmt, *const ast.Expr) = .empty,
    use_bind_resolutions: std.AutoHashMapUnmanaged(*const ast.Stmt, CallTraitResolution) = .empty,
    use_bind_lambdas: std.AutoHashMapUnmanaged(*const ast.Stmt, *const ast.Expr) = .empty,
    use_result_types: std.AutoHashMapUnmanaged(*const ast.Stmt, *const Ty) = .empty,
    std_intrinsic_calls: std.AutoHashMapUnmanaged(*const ast.Expr, StdIntrinsicCall) = .empty,
    pool_intrinsic_calls: std.AutoHashMapUnmanaged(*const ast.Expr, PoolIntrinsicCall) = .empty,
    pool_projections: std.AutoHashMapUnmanaged(*const ast.Expr, PoolProjection) = .empty,
    inlined_rust_cbs: []const rust_lift.InlinedRustCbSpec = &.{},
    utf8_rust_strs: []const rust_lift.Utf8VerifiedStrSpec = &.{},

    pub fn deinit(self: *CheckedModule) void {
        self.arena.deinit();
    }

    pub fn hasErrors(self: *const CheckedModule) bool {
        return self.diagnostics.len > 0;
    }

    pub fn exprType(self: *const CheckedModule, expr: *const ast.Expr) ?*const Ty {
        return self.expr_types.get(expr);
    }

    pub fn letType(self: *const CheckedModule, span_start: usize) ?*const Ty {
        return self.let_types.get(span_start);
    }

    pub fn constType(self: *const CheckedModule, name: []const u8) ?*const Ty {
        return self.const_types.get(name);
    }

    pub fn callTypeArgs(self: *const CheckedModule, expr: *const ast.Expr) ?[]const *const Ty {
        return self.call_type_args.get(expr);
    }

    pub fn declCanonicalName(self: *const CheckedModule, decl_start: usize) ?[]const u8 {
        return self.decl_canonical_names.get(decl_start);
    }

    pub fn resolvedCallName(self: *const CheckedModule, callee: *const ast.Expr) ?[]const u8 {
        return self.resolved_fn_calls.get(callee);
    }

    pub fn resolvedIdentName(self: *const CheckedModule, expr: *const ast.Expr) ?[]const u8 {
        return self.resolved_idents.get(expr);
    }

    pub fn resolvedRecordIdx(self: *const CheckedModule, expr: *const ast.Expr) ?usize {
        return self.resolved_records.get(expr);
    }

    pub fn aliasType(self: *const CheckedModule, canonical_name: []const u8) ?*const Ty {
        return self.alias_types.get(canonical_name);
    }
};

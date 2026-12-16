const std = @import("std");
const ast = @import("../frontend/ast.zig");
const int_range = @import("int_range.zig");
const layout = @import("layout.zig");
const law_verifier = @import("../verify/law_verifier.zig");
const rust_lift = @import("../interop/rust_lift.zig");
const types = @import("types.zig");
const analyzer_mod = @import("analyzer.zig");
const expr_mod = @import("expr.zig");
const Analyzer = analyzer_mod.Analyzer;
const recursion = @import("recursion.zig");

pub const hasIntegerPattern = expr_mod.hasIntegerPattern;
pub const PackRegion = types.PackRegion;
pub const computePackRegion = types.computePackRegion;

pub const IntType = types.IntType;
pub const IntRange = types.IntRange;
pub const ModuleSliceInfo = types.ModuleSliceInfo;
pub const SemaDiagnostic = types.SemaDiagnostic;
pub const FnTy = types.FnTy;
pub const Ty = types.Ty;
pub const PoolOperation = types.PoolOperation;
pub const CheckedField = types.CheckedField;
pub const CheckedRecord = types.CheckedRecord;
pub const CheckedADTVariant = types.CheckedADTVariant;
pub const CheckedADT = types.CheckedADT;
pub const CheckedCollection = types.CheckedCollection;
pub const FieldAccessEffect = types.FieldAccessEffect;
pub const BorrowPerm = types.BorrowPerm;
pub const PermTraceOp = types.PermTraceOp;
pub const AffineForm = types.AffineForm;
pub const SymbolicSlice = types.SymbolicSlice;
pub const AccessIndex = types.AccessIndex;
pub const OrderFact = types.OrderFact;
pub const DisjointCertEmit = types.DisjointCertEmit;
pub const ForkAccessEmit = types.ForkAccessEmit;
pub const ForkTaskEmit = types.ForkTaskEmit;
pub const ForkCertEmit = types.ForkCertEmit;
pub const CheckedFunction = types.CheckedFunction;
pub const CheckedTraitParam = types.CheckedTraitParam;
pub const ResolvedConstraint = types.ResolvedConstraint;
pub const CheckedTraitMethod = types.CheckedTraitMethod;
pub const CheckedTraitLaw = types.CheckedTraitLaw;
pub const CheckedTrait = types.CheckedTrait;
pub const CheckedInstanceMethod = types.CheckedInstanceMethod;
pub const CheckedInstance = types.CheckedInstance;
pub const ForeignContract = types.ForeignContract;
pub const ResolvedWitness = types.ResolvedWitness;
pub const CallTraitResolution = types.CallTraitResolution;
pub const LawVerdict = types.LawVerdict;
pub const CheckedLawClause = types.CheckedLawClause;
pub const CheckedLaw = types.CheckedLaw;
pub const StdIntrinsicKind = types.StdIntrinsicKind;
pub const StdIntrinsicCall = types.StdIntrinsicCall;
pub const CheckedModule = types.CheckedModule;

pub fn analyze(allocator: std.mem.Allocator, tree: *const ast.Ast) std.mem.Allocator.Error!CheckedModule {
    return analyzeWithModules(allocator, tree, &.{}, 0);
}

/// Run full semantic analysis across a multi-file program loaded via `module_loader`.
pub fn analyzeWithModules(
    allocator: std.mem.Allocator,
    tree: *const ast.Ast,
    modules: []const ModuleSliceInfo,
    entry_module_id: usize,
) std.mem.Allocator.Error!CheckedModule {
    return analyzeWithModulesAndManifest(allocator, tree, modules, entry_module_id, null, null);
}

/// Run full semantic analysis with optional Cargo project manifest package name and declared crates.
pub fn analyzeWithModulesAndManifest(
    allocator: std.mem.Allocator,
    tree: *const ast.Ast,
    modules: []const ModuleSliceInfo,
    entry_module_id: usize,
    project_pkg_name: ?[]const u8,
    declared_rust_crates: ?[]const []const u8,
) std.mem.Allocator.Error!CheckedModule {
    return analyzeWithModulesManifestAndRust(
        allocator,
        tree,
        modules,
        entry_module_id,
        project_pkg_name,
        declared_rust_crates,
        null,
    );
}

pub fn analyzeWithModulesManifestAndRust(
    allocator: std.mem.Allocator,
    tree: *const ast.Ast,
    modules: []const ModuleSliceInfo,
    entry_module_id: usize,
    project_pkg_name: ?[]const u8,
    declared_rust_crates: ?[]const []const u8,
    user_rust_source: ?[]const u8,
) std.mem.Allocator.Error!CheckedModule {
    var arena = std.heap.ArenaAllocator.init(allocator);
    errdefer arena.deinit();
    const alloc = arena.allocator();

    var diagnostics: std.ArrayList(SemaDiagnostic) = .empty;
    var az = Analyzer{
        .alloc = alloc,
        .source = tree.source,
        .module = &tree.module,
        .diagnostics = &diagnostics,
        .record_defs = .empty,
        .adt_defs = .empty,
        .opaque_defs = .empty,
        .type_alias_entries = .empty,
        .type_aliases = .empty,
        .fn_sigs = .empty,
        .const_map = .empty,
        .module_slices = modules,
        .entry_module_id = entry_module_id,
        .current_module_id = entry_module_id,
        .scopes = .empty,
        .scope_marks = .empty,
        .active_views = .empty,
        .view_marks = .empty,
        .order_facts = .empty,
        .order_fact_marks = .empty,
        .current_accesses = null,
        .current_perm_trace = null,
        .current_disjoint_certs = null,
        .checked_collections = .empty,
        .checked_functions = .empty,
        .checked_laws = .empty,
        .expr_types = .empty,
        .let_types = .empty,
        .const_types = .empty,
        .current_fn_ret = null,
        .project_pkg_name = project_pkg_name,
        .declared_rust_crates = declared_rust_crates,
        .user_rust_source = user_rust_source,
    };

    try az.registerImports();
    try az.registerTypeNames();
    try az.resolveAllTypeSignatures();
    try recursion.identifyGroups(&az);
    try az.computeTransitiveCallEffects();
    try az.checkConstsAndFunctions();
    try recursion.validateGroups(&az);
    const records = try az.synthesizeAllLayouts();
    try az.checkLaws(records);
    try az.checkContainerDictionaries();

    const adts = try alloc.alloc(CheckedADT, az.adt_defs.items.len);
    for (az.adt_defs.items, 0..) |a, ai| {
        const vnames = try alloc.alloc([]const u8, a.variants.len);
        const variants = try alloc.alloc(CheckedADTVariant, a.variants.len);
        for (a.variants, 0..) |v, vi| {
            vnames[vi] = v.name;
            variants[vi] = .{
                .name = v.name,
                .field_types = v.field_types,
                .field_labels = v.field_labels,
            };
        }
        adts[ai] = .{
            .name = a.name,
            .span = a.span,
            .variant_names = vnames,
            .variants = variants,
            .adt_layout = layout.planCompactADT(a.variants.len, a.max_payload_bits),
        };
    }

    const checked_traits = try alloc.alloc(CheckedTrait, az.trait_defs.items.len);
    for (az.trait_defs.items, 0..) |t, ti| {
        const cmethods = try alloc.alloc(CheckedTraitMethod, t.methods.len);
        for (t.methods, 0..) |m, mi| {
            cmethods[mi] = .{ .name = m.name, .params = m.params, .ret = m.ret };
        }
        const claws = try alloc.alloc(CheckedTraitLaw, t.laws.len);
        for (t.laws, 0..) |lw, li| {
            claws[li] = .{ .name = lw.name.slice(tree.source), .span = lw.span };
        }
        checked_traits[ti] = .{
            .name = t.name,
            .local_name = t.local_name,
            .params = t.params,
            .supers = t.supers,
            .methods = cmethods,
            .laws = claws,
        };
    }

    const checked_instances = try alloc.alloc(CheckedInstance, az.instance_defs.items.len);
    for (az.instance_defs.items, 0..) |id, ii| {
        checked_instances[ii] = .{
            .name = id.name,
            .local_name = id.local_name,
            .module_id = id.module_id,
            .is_pub = id.is_pub,
            .is_default = id.is_default,
            .is_external_rust = id.is_external_rust,
            .rust_target = id.rust_target,
            .rust_sym = id.rust_sym,
            .trait_idx = id.trait_idx,
            .target_tys = id.target_tys,
            .target_hkt_names = id.target_hkt_names,
            .type_params = id.type_params,
            .hkt_params = id.hkt_params,
            .constraints = id.constraints,
            .methods = id.methods,
            .span = id.span,
        };
    }

    const lift_recs = try alloc.alloc(rust_lift.LiftRecordInfo, records.len);
    for (records, 0..) |rec, ri| {
        var min_b: usize = std.math.maxInt(usize);
        for (rec.record_layout.fields) |fp| {
            if (fp.bit_offset != null and fp.byte_offset < min_b) {
                min_b = fp.byte_offset;
            }
        }
        const pack_base: usize = if (min_b == std.math.maxInt(usize)) 0 else min_b;
        var has_packed = false;
        const lf_fields = try alloc.alloc(rust_lift.LiftFieldInfo, rec.fields.len);
        for (rec.fields, 0..) |rf, fi| {
            const fp = if (fi < rec.record_layout.fields.len) rec.record_layout.fields[fi] else null;
            const is_p = if (fp) |fpx| fpx.bit_offset != null else false;
            if (is_p) has_packed = true;
            const rel_bit: usize = if (fp) |fpx|
                if (fpx.bit_offset) |bo| (fpx.byte_offset - pack_base) * 8 + bo else 0
            else
                0;
            lf_fields[fi] = .{
                .name = rf.name,
                .is_bool = rf.ty.* == .bool,
                .is_packed = is_p,
                .rel_bit = rel_bit,
            };
        }
        lift_recs[ri] = .{
            .name = rec.local_name,
            .is_bit_packed_iso = rec.rust_lift_strategy != null and rec.rust_lift_strategy.? == .bit_packed_iso,
            .pack_len = if (has_packed) 1 else 0,
            .fields = lf_fields,
        };
    }

    const inlined_cbs = try rust_lift.collectInlinedRustCallbacks(alloc, tree, lift_recs);
    const utf8_strs = try rust_lift.collectVerifiedUtf8RustStrs(alloc, tree);

    return .{
        .arena = arena,
        .source = tree.source,
        .records = records,
        .adts = adts,
        .collections = try az.checked_collections.toOwnedSlice(alloc),
        .dyn_vecs = try az.checked_dyn_vecs.toOwnedSlice(alloc),
        .functions = try az.checked_functions.toOwnedSlice(alloc),
        .laws = try az.checked_laws.toOwnedSlice(alloc),
        .diagnostics = try diagnostics.toOwnedSlice(alloc),
        .expr_types = az.expr_types,
        .let_types = az.let_types,
        .const_types = az.const_types,
        .call_type_args = az.call_type_args,
        .decl_canonical_names = az.decl_canonical_names,
        .resolved_fn_calls = az.resolved_fn_calls,
        .resolved_idents = az.resolved_idents,
        .resolved_records = az.resolved_records,
        .alias_types = az.type_aliases,
        .traits = checked_traits,
        .instances = checked_instances,
        .container_dictionaries = az.container_dictionaries.items,
        .foreign_contracts = try az.foreign_contracts.toOwnedSlice(alloc),
        .type_decl_params = az.type_decl_params,
        .call_trait_resolutions = az.call_trait_resolutions,
        .numeral_trait_resolutions = az.numeral_trait_resolutions,
        .assign_trait_resolutions = az.assign_trait_resolutions,
        .use_desugared_calls = az.use_desugared_calls,
        .use_bind_resolutions = az.use_bind_resolutions,
        .use_bind_lambdas = az.use_bind_lambdas,
        .use_result_types = az.use_result_types,
        .std_intrinsic_calls = az.std_intrinsic_calls,
        .pool_intrinsic_calls = az.pool_intrinsic_calls,
        .pool_projections = az.pool_projections,
        .inlined_rust_cbs = inlined_cbs,
        .utf8_rust_strs = utf8_strs,
    };
}

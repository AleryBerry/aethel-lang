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
const recursion = @import("recursion.zig");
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
const traits_mod = @import("traits.zig");
const ffi_mod = @import("ffi.zig");
const borrow_mod = @import("borrow.zig");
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
const ResolvedRoot = borrow_mod.ResolvedRoot;
const PreAlias = borrow_mod.PreAlias;
const containsAccess = borrow_mod.containsAccess;
const fieldsMayOverlap = borrow_mod.fieldsMayOverlap;
const accessIndexEql = types.accessIndexEql;
const EarlyReleaseTrigger = borrow_mod.EarlyReleaseTrigger;
const IntervalTruth = traits_mod.IntervalTruth;

pub fn checkConstsAndFunctions(self: *Analyzer) std.mem.Allocator.Error!void {
    try self.linkUseLawsToRecords();
    for (self.module.decls) |decl| {
        self.current_module_id = self.moduleIdOfSpan(decl.span);
        switch (decl.kind) {
            .const_decl => |cd| {
                try self.pushScope();
                defer self.popScope();

                const local_name = cd.name.slice(self.source);
                const cname = try self.canonicalName(self.current_module_id, local_name, false);
                try self.decl_canonical_names.put(self.alloc, decl.span.start, cname);
                const expected: ?*const Ty = if (cd.ty) |t| try self.resolveType(t) else null;
                const res = try self.checkExpr(cd.value, expected);
                const final_ty = expected orelse try self.finalizeInferredType(cd.value.getSpan(), res);
                if (expected) |exp| {
                    try self.checkAssignmentValue(decl.span, exp, res);
                }
                try self.const_types.put(self.alloc, cname, final_ty);
                const ce = ConstEntry{
                    .name = cname,
                    .local_name = local_name,
                    .module_id = self.current_module_id,
                    .is_pub = decl.is_pub,
                    .ty = final_ty,
                    .range = res.range,
                };
                try self.const_map.put(self.alloc, cname, ce);
                try self.const_list.append(self.alloc, ce);
            },
            .extern_decl => |ex| {
                for (ex.fns) |ef| {
                    const ename = ef.name.slice(self.source);
                    if (self.findFnIndex(ename)) |fidx| {
                        const fsig = self.fn_sigs.items[fidx];
                        try self.checked_functions.append(self.alloc, .{
                            .name = fsig.name,
                            .span = ef.span,
                            .type_params = fsig.type_params,
                            .param_types = fsig.params,
                            .ret_type = fsig.ret,
                            .reads = &.{},
                            .writes = &.{},
                            .preserves = &.{},
                            .target_record = null,
                            .has_extern_abi = true,
                            .perm_trace = &.{},
                            .disjoint_certs = &.{},
                            .decreases_certs = &.{},
                            .returned_origin = null,
                        });
                    }
                }
            },
            else => {},
        }
    }

    for (self.module.decls) |decl| {
        self.current_module_id = self.moduleIdOfSpan(decl.span);
        switch (decl.kind) {
            .fn_decl => |fd| {
                if (fd.has_body) {
                    try self.checkFunction(decl.span, decl.kind);
                } else {
                    const local_name = fd.name.slice(self.source);
                    const fsig_idx = self.findFnInModule(self.current_module_id, local_name) orelse self.findFnIndex(local_name) orelse continue;
                    const fsig = self.fn_sigs.items[fsig_idx];
                    try self.checked_functions.append(self.alloc, .{
                        .name = fsig.name,
                        .span = decl.span,
                        .type_params = fsig.type_params,
                        .hkt_params = fsig.hkt_params,
                        .constraint_count = fsig.constraints.len,
                        .param_types = fsig.params,
                        .ret_type = fsig.ret,
                        .reads = &.{},
                        .writes = &.{},
                        .preserves = &.{},
                        .target_record = fsig.target_record,
                        .has_extern_abi = true,
                        .rust_sym = fsig.rust_sym,
                        .perm_trace = &.{},
                        .disjoint_certs = &.{},
                        .decreases_certs = &.{},
                        .returned_origin = null,
                    });
                }
            },
            .trait_decl => |tr| {
                try self.checkTraitLawsWellTyped(decl.span, tr);
            },
            .instance_decl => |inst| {
                try self.checkInstanceBodies(decl.span, inst);
            },
            else => {},
        }
    }
}


pub fn checkFunction(self: *Analyzer, span: ast.Span, fd: ast.Decl.Kind) std.mem.Allocator.Error!void {
    const f = fd.fn_decl;
    if (f.contracts.len > 0) {
        self.addError(.proof_admission_required, span, "function contracts require typed Lean package admission");
    }
    const local_name = f.name.slice(self.source);
    const fsig_idx = self.findFnInModule(self.current_module_id, local_name) orelse self.findFnIndex(local_name) orelse return;
    const fname = self.fn_sigs.items[fsig_idx].name;
    var fsig = &self.fn_sigs.items[fsig_idx];

    const prev_constraints = self.active_constraints;
    const hkt_mark = self.active_hkt_params.items.len;
    self.active_constraints = fsig.constraints;
    for (fsig.hkt_params) |hp| try self.active_hkt_params.append(self.alloc, hp);
    defer {
        self.active_constraints = prev_constraints;
        self.active_hkt_params.shrinkRetainingCapacity(hkt_mark);
    }

    try self.pushScope();
    defer self.popScope();

    for (f.params, 0..) |p, pi| {
        const pname = p.name.slice(self.source);
        for (f.params[0..pi]) |prev_p| {
            if (std.mem.eql(u8, prev_p.name.slice(self.source), pname)) {
                self.addError(.duplicate_decl, p.span, "duplicate function parameter name");
                break;
            }
        }
        const pty = fsig.params[pi];
        try self.scopes.append(self.alloc, .{
            .name = pname,
            .ty = pty,
            .range = pty.rangeOf(),
            .mutable = p.mutable,
            .moved = false,
            .authorized_paths = fsig.param_auths[pi],
            .decl_span = p.span,
            .is_param = true,
            .param_index = pi,
        });
    }

    var accesses: std.ArrayList(AccessRecord) = .empty;
    var perm_trace: std.ArrayList(PermTraceOp) = .empty;
    var disjoint_certs: std.ArrayList(DisjointCertEmit) = .empty;
    var decreases_certs: std.ArrayList(law_verifier.DecreasesCertEmit) = .empty;
    var fork_certs: std.ArrayList(ForkCertEmit) = .empty;
    var fn_param_names = try self.alloc.alloc([]const u8, f.params.len);
    for (f.params, 0..) |p, pi| fn_param_names[pi] = p.name.slice(self.source);
    if (f.decreases) |dec| _ = try self.checkExpr(dec, null);

    const prev_acc = self.current_accesses;
    const prev_pt = self.current_perm_trace;
    const prev_dc = self.current_disjoint_certs;
    const prev_dec_certs = self.current_decreases_certs;
    const prev_fc = self.current_fork_certs;
    const prev_fn_name = self.current_fn_name;
    const prev_fn_params = self.current_fn_params;
    const prev_fn_dec = self.current_fn_decreases;
    const prev_fn_idx = self.current_fn_idx;
    const prev_fn_decl_idx = self.current_fn_decl_index;
    const prev_guard_len = self.current_sym_guards.items.len;
    const prev_ret = self.current_fn_ret;
    const prev_orig = self.inferred_return_origin;
    const prev_orig_mask = self.inferred_return_origins_mask;
    const prev_return_fields = self.inferred_return_fields;
    const prev_return_fields_complete = self.inferred_return_fields_complete;
    self.current_accesses = &accesses;
    self.current_perm_trace = &perm_trace;
    self.current_disjoint_certs = &disjoint_certs;
    self.current_decreases_certs = &decreases_certs;
    self.current_fork_certs = &fork_certs;
    self.current_fn_name = fname;
    self.current_fn_params = fn_param_names;
    self.current_fn_decreases = f.decreases;
    self.current_fn_idx = fsig_idx;
    self.current_fn_decl_index = if (!fsig.is_extern and fsig.type_params.len == 0 and fsig.constraints.len == 0) fsig.decl_index else null;
    self.current_fn_ret = fsig.ret;
    self.inferred_return_origin = fsig.returned_origin;
    self.inferred_return_origins_mask = fsig.returned_origins_mask;
    self.inferred_return_fields = .empty;
    self.inferred_return_fields_complete = true;
    self.field_ranges.clearRetainingCapacity();
    defer {
        self.field_ranges.clearRetainingCapacity();
        self.current_accesses = prev_acc;
        self.current_perm_trace = prev_pt;
        self.current_disjoint_certs = prev_dc;
        self.current_decreases_certs = prev_dec_certs;
        self.current_fork_certs = prev_fc;
        self.current_fn_name = prev_fn_name;
        self.current_fn_params = prev_fn_params;
        self.current_fn_decreases = prev_fn_dec;
        self.current_fn_idx = prev_fn_idx;
        self.current_fn_decl_index = prev_fn_decl_idx;
        self.current_sym_guards.shrinkRetainingCapacity(prev_guard_len);
        self.current_fn_ret = prev_ret;
        self.inferred_return_origin = prev_orig;
        self.inferred_return_origins_mask = prev_orig_mask;
        self.inferred_return_fields = prev_return_fields;
        self.inferred_return_fields_complete = prev_return_fields_complete;
    }

    const body_res = try self.checkBlock(&f.body, fsig.ret, f.ret != null);
    if (f.ret != null and !fsig.ret.eql(.unit)) {
        if (f.body.tail != null or f.body.stmts.len == 0) {
            const tail_op: ?ast.BinaryOp = if (f.body.tail != null and f.body.tail.?.* == .binary) f.body.tail.?.binary.op else null;
            try self.checkAssignmentValueWithOp(f.body.span, fsig.ret, body_res, tail_op);
            if (fsig.ret.* == .view) {
                if (f.body.tail) |tail_expr| {
                    try self.verifyReturnedViewOrigin(tail_expr.getSpan(), tail_expr, fsig.ret.view.mode);
                }
            }
        }
    }
    if (self.inferred_return_origin != null and fsig.returned_origin == null) {
        fsig.returned_origin = self.inferred_return_origin;
    }
    if (self.inferred_return_origins_mask != 0) {
        fsig.returned_origins_mask |= self.inferred_return_origins_mask;
    }
    if (self.inferred_return_fields_complete) {
        fsig.returned_fields = try self.inferred_return_fields.toOwnedSlice(self.alloc);
    }

    // Release any lingering function-scope active views before ending the trace.
    if (self.view_marks.items.len > 0) {
        const vmark = self.view_marks.items[self.view_marks.items.len - 1];
        var vi = vmark;
        while (vi < self.active_views.items.len) : (vi += 1) {
            const av = &self.active_views.items[vi];
            if (av.active and av.in_trace) {
                try perm_trace.append(self.alloc, .{ .release = .{ .view_id = av.id } });
                av.active = false;
            }
        }
    }

    // Summarize reads/writes on records.
    var reads_list: std.ArrayList(FieldAccessEffect) = .empty;
    var writes_list: std.ArrayList(FieldAccessEffect) = .empty;
    for (accesses.items) |acc| {
        if (acc.record_idx) |ridx| {
            if (acc.field_idx) |fidx| {
                const eff = FieldAccessEffect{ .record_idx = ridx, .field_idx = fidx, .write_val = acc.write_val };
                if (acc.is_write) {
                    if (!containsAccess(writes_list.items, eff)) try writes_list.append(self.alloc, eff);
                } else {
                    if (!containsAccess(reads_list.items, eff)) try reads_list.append(self.alloc, eff);
                }
            }
        }
    }

    try self.checked_functions.append(self.alloc, .{
        .name = fname,
        .span = span,
        .type_params = fsig.type_params,
        .hkt_params = fsig.hkt_params,
        .constraint_count = fsig.constraints.len,
        .param_types = fsig.params,
        .ret_type = fsig.ret,
        .reads = try reads_list.toOwnedSlice(self.alloc),
        .writes = try writes_list.toOwnedSlice(self.alloc),
        .preserves = &.{},
        .target_record = fsig.target_record,
        .has_extern_abi = false,
        .perm_trace = try perm_trace.toOwnedSlice(self.alloc),
        .disjoint_certs = try disjoint_certs.toOwnedSlice(self.alloc),
        .decreases_certs = try decreases_certs.toOwnedSlice(self.alloc),
        .fork_certs = try fork_certs.toOwnedSlice(self.alloc),
        .returned_origin = fsig.returned_origin,
    });
}


pub fn checkBlockWithViewRelease(
    self: *Analyzer,
    blk: *const ast.Block,
    expected: ?*const Ty,
    enforce_tail: bool,
    view_id: ?usize,
    early_release_idx: ?usize,
) std.mem.Allocator.Error!ExprResult {
    try self.pushScope();
    defer self.popScope();

    return checkBlockStatements(self, blk, expected, enforce_tail, view_id, early_release_idx);
}

fn checkBlockStatements(
    self: *Analyzer,
    blk: *const ast.Block,
    expected: ?*const Ty,
    enforce_tail: bool,
    view_id: ?usize,
    early_release_idx: ?usize,
) std.mem.Allocator.Error!ExprResult {
    var extra_releases: std.ArrayList(EarlyReleaseTrigger) = .empty;

    for (blk.stmts, 0..) |*st, si| {
        const scopes_before = self.scopes.items.len;
        if (st.* == .use_stmt) {
            return try self.checkUseStmtDesugar(st, blk.stmts[si + 1 ..], blk.tail, if (enforce_tail) expected else null);
        }
        try self.checkStmt(st);
        if (st.* == .let_stmt and self.scopes.items.len > scopes_before) {
            const last_b = self.scopes.items[self.scopes.items.len - 1];
            if (last_b.view_id) |ret_vid| {
                // An affine view move keeps its group ID and replaces the old binding's last use.
                var transferred = false;
                for (extra_releases.items, 0..) |trigger, index| {
                    if (trigger.view_id == ret_vid) {
                        _ = extra_releases.orderedRemove(index);
                        transferred = true;
                        break;
                    }
                }
                if (self.lastUseStmtAfter(blk, si, last_b.name)) |rel_idx| {
                    try extra_releases.append(self.alloc, .{ .stmt_idx = rel_idx, .view_id = ret_vid });
                } else if (transferred and
                    (blk.tail == null or !self.exprMentionsIdent(blk.tail.?, last_b.name)))
                {
                    self.releaseActiveViewById(ret_vid);
                }
            }
        }
        if (view_id != null and early_release_idx != null and si == early_release_idx.?) {
            self.releaseActiveViewById(view_id.?);
        }
        for (extra_releases.items) |trig| {
            if (trig.stmt_idx == si) {
                self.releaseActiveViewById(trig.view_id);
            }
        }
    }

    if (blk.tail) |tail| {
        const tail_expected = if (enforce_tail) expected else null;
        return try self.checkExpr(tail, tail_expected);
    }
    return .{ .ty = try self.allocTy(.unit), .range = null };
}


pub fn checkBlock(
    self: *Analyzer,
    blk: *const ast.Block,
    expected: ?*const Ty,
    enforce_tail: bool,
) std.mem.Allocator.Error!ExprResult {
    return try self.checkBlockWithViewRelease(blk, expected, enforce_tail, null, null);
}

/// Desugar `use p1, ..., pn <- expr; <rest>` into `expr(..., fn(p1, ..., pn) { <rest> })`
/// (callback form, when `expr` is a call) or `Monad.bind(expr, fn(p1, ...) { <rest> })`
/// (monadic form, otherwise). The continuation is the remaining statements plus the
/// block tail, checked as the body of a synthetic lambda.

pub fn checkUseStmtDesugar(
    self: *Analyzer,
    stmt: *const ast.Stmt,
    rest: []const ast.Stmt,
    tail: ?*const ast.Expr,
    expected: ?*const Ty,
) std.mem.Allocator.Error!ExprResult {
    const us = stmt.use_stmt;
    const lam_params = try self.alloc.alloc(ast.Param, us.patterns.len);
    var patterns_ok = true;
    for (us.patterns, 0..) |pat, pi| {
        switch (pat.*) {
            .ident => |id| lam_params[pi] = .{ .span = id.span, .label = null, .mutable = id.mutable, .name = id.name, .ty = null },
            .wildcard => |ws| lam_params[pi] = .{ .span = ws, .label = null, .mutable = false, .name = ws, .ty = null },
            else => {
                self.addError(.type_mismatch, pat.getSpan(), "'use' patterns must be identifiers or '_'");
                patterns_ok = false;
                lam_params[pi] = .{ .span = us.span, .label = null, .mutable = false, .name = us.span, .ty = null };
            },
        }
    }
    if (!patterns_ok) return .{ .ty = try self.allocTy(.err), .range = null };

    const cont_body = ast.Block{ .span = us.span, .attrs = &.{}, .stmts = rest, .tail = tail };
    const lam_expr = try self.alloc.create(ast.Expr);
    lam_expr.* = .{ .lambda = .{ .span = us.span, .params = lam_params, .ret = null, .body = cont_body } };

    if (us.expr.* == .call) {
        const c = us.expr.call;
        // Disambiguate callback form (`use x <- f(args)` = `f(args, fn(x) {...})`)
        // from a plain call that returns a monad (`use x <- inc_opt(v)` = `bind(inc_opt(v), ...)`):
        // the callee must be a known function whose last parameter is a callback of matching arity.
        const diag_mark = self.diagnostics.items.len;
        const callee_res = try self.checkExpr(c.callee, null);
        const callee_bad = self.diagnostics.items.len != diag_mark;
        self.diagnostics.shrinkRetainingCapacity(diag_mark);
        var is_callback = false;
        if (!callee_bad and callee_res.ty.* == .fn_ty) {
            const ft = callee_res.ty.fn_ty;
            if (ft.params.len > 0 and ft.params[ft.params.len - 1].* == .fn_ty) {
                is_callback = ft.params[ft.params.len - 1].fn_ty.params.len == us.patterns.len;
            }
        } else if (callee_bad) {
            // e.g. a trait-method callee such as `bind(m)` — let normal call checking resolve it.
            is_callback = true;
        }
        if (is_callback) {
            const args = try self.alloc.alloc(ast.CallArg, c.args.len + 1);
            @memcpy(args[0..c.args.len], c.args);
            args[c.args.len] = .{ .span = us.span, .label = null, .value = lam_expr };
            const call_expr = try self.alloc.create(ast.Expr);
            call_expr.* = .{ .call = .{ .span = us.span, .callee = c.callee, .args = args } };
            const res = try self.checkExpr(call_expr, expected);
            try self.use_desugared_calls.put(self.alloc, stmt, call_expr);
            try self.use_result_types.put(self.alloc, stmt, res.ty);
            return res;
        }
    }

    if (us.patterns.len == 0) {
        self.addError(.type_mismatch, us.span, "monadic 'use <-' requires a pattern; write 'use _ <- m' to discard the payload");
        return .{ .ty = try self.allocTy(.err), .range = null };
    }
    const m_res = try self.checkExpr(us.expr, null);
    const tidx = self.resolveVisibleTraitIndex("Monad", us.span) orelse {
        self.addError(.type_mismatch, us.span, "no 'Monad' trait in scope for monadic 'use <-' desugaring");
        return .{ .ty = try self.allocTy(.err), .range = null };
    };
    const tr = self.trait_defs.items[tidx];
    var bind_opt: ?TraitMethodDef = null;
    for (tr.methods) |mm| {
        if (std.mem.eql(u8, mm.name, "bind")) {
            bind_opt = mm;
            break;
        }
    }
    const m = bind_opt orelse {
        self.addError(.type_mismatch, us.span, "'Monad' trait has no 'bind' method");
        return .{ .ty = try self.allocTy(.err), .range = null };
    };
    if (m.params.len != 2) {
        self.addError(.type_mismatch, us.span, "'Monad.bind' must take exactly two parameters");
        return .{ .ty = try self.allocTy(.err), .range = null };
    }
    var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
    if (expected) |exp| {
        if (exp.* != .err) _ = self.unifyType(m.ret, exp, &subst) catch false;
    }
    if (!(self.unifyType(m.params[0], m_res.ty, &subst) catch false)) {
        self.addError(.type_mismatch, us.expr.getSpan(), "'use <-' value type does not match any 'Monad.bind' receiver");
        return .{ .ty = try self.allocTy(.err), .range = null };
    }
    const k_ty = try self.substituteType(m.params[1], &subst);
    const lam_res = try self.checkExpr(lam_expr, k_ty);
    if (!(self.unifyType(m.params[1], lam_res.ty, &subst) catch false)) {
        self.addError(.type_mismatch, us.span, "'use <-' continuation does not match the 'Monad.bind' callback signature");
        return .{ .ty = try self.allocTy(.err), .range = null };
    }
    const t_args = try self.alloc.alloc(*const Ty, tr.params.len);
    const t_hkts = try self.alloc.alloc(?[]const u8, tr.params.len);
    for (tr.params, 0..) |tp, pi| {
        if (tp.arity >= 1) {
            const hkey = try std.fmt.allocPrint(self.alloc, "__hkt__{s}", .{tp.name});
            t_hkts[pi] = if (subst.get(hkey)) |hty| self.hktNameFromTy(hty) else if (self.isHKTActive(tp.name)) tp.name else null;
            t_args[pi] = try self.allocTy(.{ .type_var = tp.name });
        } else {
            t_hkts[pi] = null;
            t_args[pi] = subst.get(tp.name) orelse try self.allocTy(.{ .type_var = tp.name });
        }
    }
    const witness = self.resolveTraitWitness(tidx, t_args, t_hkts, us.span, true) orelse
        return .{ .ty = try self.allocTy(.err), .range = null };
    const m_targs = try self.alloc.alloc(*const Ty, m.type_params.len);
    for (m.type_params, 0..) |tp, ti| {
        m_targs[ti] = subst.get(tp) orelse try self.allocTy(.{ .type_var = tp });
    }
    try self.use_bind_resolutions.put(self.alloc, stmt, .{
        .kind = .{ .trait_method = .{ .method_name = "bind", .witness = witness } },
        .witnesses = &.{},
        .type_args = m_targs,
    });
    try self.use_bind_lambdas.put(self.alloc, stmt, lam_expr);
    const res_ty = try self.substituteType(m.ret, &subst);
    try self.use_result_types.put(self.alloc, stmt, res_ty);
    return .{ .ty = res_ty, .range = null };
}


fn knownVariant(self: *Analyzer, ty: *const Ty, expr: *const ast.Expr) ?[]const u8 {
    if (self.in_dead_branch) return null;
    const adt = switch (ty.*) {
        .adt => |index| index,
        .applied => |applied| if (applied.kind == .adt) applied.decl_idx else return null,
        else => return null,
    };
    const constructor = if (expr.* == .call) expr.call.callee else expr;
    if (self.resolved_fn_calls.get(constructor) != null) return null;
    const name = switch (constructor.*) {
        .upper_ident => |span| span.slice(self.source),
        .field => |field| field.name.slice(self.source),
        else => return null,
    };
    for (self.adt_defs.items[adt].variants) |variant| {
        if (std.mem.eql(u8, variant.name, name)) return variant.name;
    }
    return null;
}

fn forgetKnownVariants(self: *Analyzer) void {
    for (self.scopes.items) |*binding| binding.known_variant = null;
}

pub fn checkStmt(self: *Analyzer, stmt: *const ast.Stmt) std.mem.Allocator.Error!void {
    switch (stmt.*) {
        .proof_stmt => |proof| self.addError(.proof_admission_required, proof.span, "proof statements require typed Lean package admission"),
        .let_stmt => |ls| {
            const expected: ?*const Ty = if (ls.ty) |t| try self.resolveType(t) else null;
            const val_res = try self.checkExpr(ls.value, expected);
            const final_ty = expected orelse try self.finalizeInferredType(ls.value.getSpan(), val_res);
            if (expected) |exp| {
                const init_op: ?ast.BinaryOp = if (ls.value.* == .binary) ls.value.binary.op else null;
                try self.checkAssignmentValueWithOp(ls.span, exp, val_res, init_op);
            }
            if (!final_ty.isCopyable() and ls.value.* == .ident and
                !(ls.pattern.* == .wildcard and (final_ty.* == .view or final_ty.* == .slice or final_ty.* == .path_borrow)))
            {
                const src_name = ls.value.ident.slice(self.source);
                if (self.lookupVar(src_name)) |vb| {
                    vb.moved = true;
                }
            }
            const is_mut_binding = ls.mutable or (ls.pattern.* == .ident and ls.pattern.ident.mutable);
            const final_range = if (is_mut_binding) final_ty.rangeOf() else (val_res.range orelse final_ty.rangeOf());
            try self.let_types.put(self.alloc, ls.span.start, final_ty);
            if (recordOfType(final_ty)) |ridx| {
                if (ls.value.* == .list) {
                    const cur = self.record_defs.items[ridx].observed_collection_len;
                    const n = ls.value.list.elems.len;
                    self.record_defs.items[ridx].observed_collection_len = if (cur) |c| @max(c, n) else n;
                }
                for (ls.attrs) |attr| {
                    if (attr.payload == .layout) {
                        if (attr.payload.layout == .auto) {
                            self.record_defs.items[ridx].auto_layout_requested = true;
                        } else if (try self.resolveLayoutAttr(attr.span, attr.payload.layout)) |cl| {
                            self.record_defs.items[ridx].collection_layout = cl;
                            if (!self.hasCollectionNamed(self.record_defs.items[ridx].name)) {
                                try self.checked_collections.append(self.alloc, .{
                                    .name = self.record_defs.items[ridx].name,
                                    .layout = cl,
                                    .field_count = @max(@as(usize, 1), self.record_defs.items[ridx].fields.len),
                                });
                            }
                        }
                    }
                }
            }
            const scopes_before = self.scopes.items.len;
            const collection_len = if (final_ty.* == .collection and ls.value.* == .list)
                ls.value.list.elems.len
            else
                self.knownCollectionLength(ls.value);
            try self.bindPattern(ls.pattern, final_ty, final_range, ls.mutable);
            if (ls.pattern.* == .ident) {
                const binding = &self.scopes.items[self.scopes.items.len - 1];
                binding.known_collection_len = collection_len;
                binding.known_variant = knownVariant(self, final_ty, ls.value);
            }
            if (ls.pattern.* == .ident and ls.value.* == .record_lit) {
                if (recordOfType(final_ty)) |ridx| {
                    const root_nm = ls.pattern.ident.name.slice(self.source);
                    const rdef = self.record_defs.items[ridx];
                    for (ls.value.record_lit.fields) |rf_init| {
                        const fnm = rf_init.name.slice(self.source);
                        if (self.findRecordField(ridx, fnm)) |fi| {
                            if (rf_init.value) |fv| {
                                if (self.evalInitFieldRange(fv, rdef.fields[fi].ty)) |frng| {
                                    try self.setFieldRange(root_nm, fnm, frng);
                                }
                            }
                        }
                    }
                }
            }
            if (final_ty.* == .view and self.scopes.items.len > scopes_before and ls.pattern.* == .ident) {
                try self.attachReturnedViewBinding(&self.scopes.items[self.scopes.items.len - 1], ls.value, final_ty.view, ls.span);
            } else if ((final_ty.* == .slice or final_ty.* == .collection) and self.scopes.items.len > scopes_before and ls.pattern.* == .ident) {
                if (self.extractDynVecBorrowRoot(ls.value)) |rn| {
                    try self.attachSharedBorrowBinding(&self.scopes.items[self.scopes.items.len - 1], rn, ls.span);
                }
            } else if (final_ty.* == .vec and self.scopes.items.len > scopes_before and ls.pattern.* == .ident and ls.value.* == .call) {
                if (self.std_intrinsic_calls.get(ls.value)) |intr| {
                    if (intr.kind == .vec_new) {
                        self.scopes.items[self.scopes.items.len - 1].known_vec_len = 0;
                        self.scopes.items[self.scopes.items.len - 1].known_vec_cap = 0;
                    } else if (intr.kind == .vec_with_capacity and ls.value.call.args.len == 1 and ls.value.call.args[0].value.* == .int_lit) {
                        if (std.fmt.parseInt(usize, ls.value.call.args[0].value.int_lit.slice(self.source), 10) catch null) |cap_val| {
                            self.scopes.items[self.scopes.items.len - 1].known_vec_len = 0;
                            self.scopes.items[self.scopes.items.len - 1].known_vec_cap = cap_val;
                        }
                    }
                }
            }
        },
        .use_stmt => |us| {
            self.addError(.type_mismatch, us.span, "'use <-' is only supported as a statement directly inside a block");
        },
        .assign_stmt => |asg| {
            const prev_wv = self.pending_write_val;
            if (asg.op == .assign) {
                if (evalConstInt(self.source, asg.value)) |cv| {
                    if (cv >= 0 and cv <= 255) self.pending_write_val = @intCast(cv);
                }
            }
            defer self.pending_write_val = prev_wv;
            const hinted_raw = self.peekWriteTargetType(asg.target);
            const hinted_ty: ?*const Ty = if (hinted_raw) |ht|
                if (ht.* == .view and ht.view.mode == .exclusive and ht.view.target.* != .slice and ht.view.target.* != .collection)
                    ht.view.target
                else
                    ht
            else
                null;
            const rhs = try self.checkExpr(asg.value, hinted_ty);
            const rhs_res = if (asg.op == .assign and hinted_ty != null and hinted_ty.?.isInteger() != null)
                try self.readIntegerOperand(asg.value, rhs)
            else
                rhs;
            const target_info = try self.checkWriteTarget(asg.target, asg.span);
            try self.expr_types.put(self.alloc, asg.target, target_info.ty);
            const is_view_rebind = blk: {
                if (asg.op == .assign and asg.target.* == .ident and target_info.ty.* == .view and rhs_res.ty.* == .view) {
                    if (self.lookupVar(asg.target.ident.slice(self.source))) |vb| {
                        break :blk vb.mutable and vb.view_id == null and target_info.ty.eql(rhs_res.ty.*);
                    }
                }
                break :blk false;
            };
            const write_val_ty: *const Ty = if (!is_view_rebind and target_info.ty.* == .view and
                target_info.ty.view.mode == .exclusive and
                target_info.ty.view.target.* != .slice and
                target_info.ty.view.target.* != .collection)
                target_info.ty.view.target
            else
                target_info.ty;
            const write_val_range: ?IntRange = if (write_val_ty != target_info.ty) write_val_ty.rangeOf() else target_info.range;
            var post_range: ?IntRange = null;
            if (asg.op == .assign) {
                try self.checkAssignmentValueWithOp(asg.span, write_val_ty, rhs_res, null);
                post_range = rhs_res.range orelse write_val_ty.rangeOf();
            } else {
                const lhs_res = ExprResult{ .ty = write_val_ty, .range = write_val_range };
                const op_bin: ast.BinaryOp = switch (asg.op) {
                    .add_assign => .add,
                    .sub_assign => .sub,
                    .mul_assign => .mul,
                    .div_assign => .div,
                    .rem_assign => .rem,
                    .assign => .add,
                };
                if (isTraitDispatchableScalarTarget(write_val_ty)) {
                    if (try self.resolveNumericOpTrait(null, asg.span, op_bin, write_val_ty)) |ctr| {
                        if (!write_val_ty.eql(rhs_res.ty.*)) {
                            self.addError(.type_mismatch, asg.span, "compound assignment operand type mismatch");
                        }
                        try self.assign_trait_resolutions.put(self.alloc, stmt, ctr);
                    }
                } else {
                    const combined = try self.combineBinary(asg.span, op_bin, lhs_res, rhs_res, write_val_ty);
                    try self.checkAssignmentValueWithOp(asg.span, write_val_ty, combined, op_bin);
                    post_range = combined.range orelse write_val_ty.rangeOf();
                }
            }
            if (self.in_dead_branch) return;
            if (asg.target.* == .ident) {
                const rname = asg.target.ident.slice(self.source);
                self.invalidateRootFieldRanges(rname);
                if (self.lookupVar(rname)) |vb| {
                    vb.known_variant = if (asg.op == .assign) knownVariant(self, vb.ty, asg.value) else null;
                    if (self.hasAlternativeViewFootprint(vb.view_id)) {
                        for (self.active_views.items) |view| {
                            if (view.returned_group != vb.view_id) continue;
                            self.invalidateRootFieldRanges(view.root_name);
                            if (view.record_idx) |record| {
                                if (self.record_defs.items[record].invariants.items.len != 0) {
                                    self.addError(.borrow_conflict, asg.span, "cannot establish record invariants for a write through a conditional view");
                                }
                            }
                        }
                    } else if (vb.view_root != null and vb.view_record_idx != null and vb.view_field_idx != null) {
                        const vr = vb.view_root.?;
                        const ridx = vb.view_record_idx.?;
                        const fidx = vb.view_field_idx.?;
                        const rdef = self.record_defs.items[ridx];
                        if (fidx < rdef.fields.len) {
                            if (post_range) |pr| {
                                try self.setFieldRange(vr, rdef.fields[fidx].name, pr);
                            } else {
                                self.removeFieldRange(vr, rdef.fields[fidx].name);
                            }
                            if (rdef.invariants.items.len > 0) {
                                var fr_buf: [64]?IntRange = @splat(null);
                                const n = @min(rdef.fields.len, 64);
                                for (0..n) |fi| {
                                    fr_buf[fi] = self.lookupFieldRange(vr, rdef.fields[fi].name) orelse rdef.fields[fi].ty.rangeOf();
                                }
                                for (rdef.invariants.items) |inv| {
                                    self.checkRecordInvariantClause(inv, ridx, fr_buf[0..n], null, asg.span);
                                }
                            }
                        }
                    } else if (vb.view_root) |vr| {
                        self.invalidateRootFieldRanges(vr);
                    } else {
                        vb.range = post_range orelse vb.ty.rangeOf();
                        if (asg.value.* == .record_lit) {
                        if (recordOfType(vb.ty)) |ridx| {
                            const rdef = self.record_defs.items[ridx];
                            for (asg.value.record_lit.fields) |rf_init| {
                                const fnm = rf_init.name.slice(self.source);
                                if (self.findRecordField(ridx, fnm)) |fi| {
                                    if (rf_init.value) |fv| {
                                        if (self.evalInitFieldRange(fv, rdef.fields[fi].ty)) |frng| {
                                            try self.setFieldRange(rname, fnm, frng);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    }
                }
            } else if (self.extractPureFieldPath(asg.target)) |fp| {
                if (post_range) |pr| {
                    try self.setFieldRange(fp.root, fp.field, pr);
                } else {
                    self.removeFieldRange(fp.root, fp.field);
                }
                if (self.lookupVar(fp.root)) |rvb| {
                    if (recordOfType(rvb.ty)) |ridx| {
                        const rdef = self.record_defs.items[ridx];
                        if (rdef.invariants.items.len > 0) {
                            var fr_buf: [64]?IntRange = @splat(null);
                            const n = @min(rdef.fields.len, 64);
                            for (0..n) |fi| {
                                fr_buf[fi] = self.lookupFieldRange(fp.root, rdef.fields[fi].name) orelse rdef.fields[fi].ty.rangeOf();
                            }
                            for (rdef.invariants.items) |inv| {
                                self.checkRecordInvariantClause(inv, ridx, fr_buf[0..n], null, asg.span);
                            }
                        }
                    }
                }
            }
        },
        .return_stmt => |rs| {
            if (rs.value) |v| {
                const rv = try self.checkExpr(v, self.current_fn_ret);
                if (self.current_fn_ret) |ret_ty| {
                    if (!ret_ty.eql(.unit)) {
                        const ret_op: ?ast.BinaryOp = if (v.* == .binary) v.binary.op else null;
                        try self.checkAssignmentValueWithOp(rs.span, ret_ty, rv, ret_op);
                        if (ret_ty.* == .view) {
                            try self.verifyReturnedViewOrigin(rs.span, v, ret_ty.view.mode);
                        }
                    }
                }
            }
        },
        .while_stmt => |ws| {
            if (ws.invariants.len > 0) {
                self.addError(.proof_admission_required, ws.span, "loop invariants require typed Lean package admission");
            }
            forgetKnownVariants(self);
            defer forgetKnownVariants(self);
            _ = try self.checkExpr(ws.cond, null);
            const zero_iterations = self.evalStaticBoolCond(ws.cond) == false;
            if (ws.decreases) |dec| {
                _ = try self.checkExpr(dec, null);
                try self.verifyWhileDecreasesStmt(ws.span, ws.cond, dec, ws.body);
            }
            const saved_ranges = try self.alloc.alloc(?IntRange, self.scopes.items.len);
            const mutated_in_loop = try self.alloc.alloc(bool, self.scopes.items.len);
            for (self.scopes.items, 0..) |*sb, si| {
                saved_ranges[si] = sb.range;
                const mut = sb.mutable and self.blockMutatesIdent(&ws.body, sb.name);
                mutated_in_loop[si] = mut;
                if (mut) {
                    sb.range = sb.ty.rangeOf();
                    self.invalidateRootFieldRanges(sb.name);
                }
            }
            const saved_field_ranges = try self.alloc.dupe(FieldRangeEntry, self.field_ranges.items);
            {
                const saved_ssa = try self.alloc.alloc(u32, self.scopes.items.len);
                for (self.scopes.items, 0..) |*sb, si| {
                    saved_ssa[si] = sb.ssa_version;
                    if (sb.mutable) {
                        sb.ssa_version = self.next_ssa_version;
                        self.next_ssa_version +%= 1;
                    }
                }
                defer {
                    for (0..saved_ssa.len) |si| {
                        if (si < self.scopes.items.len) self.scopes.items[si].ssa_version = saved_ssa[si];
                    }
                }
                try self.pushScope();
                defer self.popScope();
                try self.applyBranchGuard(ws.cond, true);
                const prev_dead = self.in_dead_branch;
                if (zero_iterations) self.in_dead_branch = true;
                defer self.in_dead_branch = prev_dead;
                const access_start = if (self.current_accesses) |list| list.items.len else 0;
                _ = try self.checkBlock(&ws.body, null, false);
                if (ws.decreases != null and !self.in_dead_branch) {
                    const dec = ws.decreases.?;
                    if (self.current_accesses) |list| {
                        checkByteCountdownWrites(self, dec, list.items[access_start..], ws.span);
                    }
                }
            }
            for (0..saved_ranges.len) |si| {
                if (si < self.scopes.items.len) {
                    if (mutated_in_loop[si]) {
                        self.scopes.items[si].range = self.scopes.items[si].ty.rangeOf();
                    } else {
                        self.scopes.items[si].range = saved_ranges[si];
                    }
                }
            }
            self.field_ranges.clearRetainingCapacity();
            self.field_ranges.appendSlice(self.alloc, saved_field_ranges) catch {};
            for (0..mutated_in_loop.len) |si| {
                if (si < self.scopes.items.len and mutated_in_loop[si]) {
                    self.invalidateRootFieldRanges(self.scopes.items[si].name);
                }
            }
            try self.applyBranchGuard(ws.cond, false);
        },
        .for_stmt => |fs| {
            if (fs.invariants.len > 0) {
                self.addError(.proof_admission_required, fs.span, "loop invariants require typed Lean package admission");
            }
            forgetKnownVariants(self);
            defer forgetKnownVariants(self);
            const iter_res = try self.checkExpr(fs.iter, null);
            if (fs.decreases) |dec| _ = try self.checkExpr(dec, null);
            try self.pushScope();
            defer self.popScope();
            var elem_range: ?IntRange = null;
            const elem_ty: *const Ty = if (fs.iter.* == .binary and (fs.iter.binary.op == .range or fs.iter.binary.op == .range_eq)) blk: {
                elem_range = iter_res.range;
                if (fs.iter.binary.op == .range and elem_range != null and elem_range.? == .bounded) {
                    const b = elem_range.?.bounded;
                    if (b.hi > b.lo) {
                        elem_range = .{ .bounded = .{ .lo = b.lo, .hi = b.hi - 1 } };
                    }
                }
                break :blk iter_res.ty;
            } else collectionElemTy(iter_res.ty) orelse
                try self.allocTy(.{ .int = .{ .signed = false, .bits = 64 } });
            try self.bindPattern(fs.pattern, elem_ty, elem_range orelse elem_ty.rangeOf(), false);
            if (iter_res.ty.* == .path_borrow) {
                if (try self.extractAuthorizedPaths(fs.iter.getSpan(), iter_res.ty)) |paths| {
                    switch (fs.pattern.*) {
                        .ident => self.scopes.items[self.scopes.items.len - 1].authorized_paths = paths,
                        .wildcard => {},
                        else => self.addError(.unauthorized_field_access, fs.pattern.getSpan(), "cannot destructure a path-restricted row"),
                    }
                }
            }
            var is_zero_trip = false;
            if (fs.iter.* == .binary and (fs.iter.binary.op == .range or fs.iter.binary.op == .range_eq)) {
                const rb = fs.iter.binary;
                if (rb.op == .range and self.exprSameFieldPath(rb.left, rb.right)) {
                    is_zero_trip = true;
                } else {
                    const lr = if (evalConstInt(self.source, rb.left)) |lv| IntRange{ .bounded = .{ .lo = lv, .hi = lv } } else if (rb.left.* == .ident) blk_lr: {
                        const vb = self.lookupVar(rb.left.ident.slice(self.source));
                        break :blk_lr if (vb != null) (vb.?.range orelse (if (vb.?.ty.* == .view) vb.?.ty.view.target else vb.?.ty).rangeOf()) else null;
                    } else if (self.expr_types.get(rb.left)) |lt| (if (lt.* == .view) lt.view.target else lt).rangeOf() else null;
                    const rr = if (evalConstInt(self.source, rb.right)) |rv| IntRange{ .bounded = .{ .lo = rv, .hi = rv } } else if (rb.right.* == .ident) blk_rr: {
                        const vb = self.lookupVar(rb.right.ident.slice(self.source));
                        break :blk_rr if (vb != null) (vb.?.range orelse (if (vb.?.ty.* == .view) vb.?.ty.view.target else vb.?.ty).rangeOf()) else null;
                    } else if (self.expr_types.get(rb.right)) |rt| (if (rt.* == .view) rt.view.target else rt).rangeOf() else null;
                    if (lr != null and rr != null and lr.? == .bounded and rr.? == .bounded) {
                        if (rb.op == .range and lr.?.bounded.lo >= rr.?.bounded.hi) is_zero_trip = true;
                        if (rb.op == .range_eq and lr.?.bounded.lo > rr.?.bounded.hi) is_zero_trip = true;
                    }
                }
            }
            const prev_dead = self.in_dead_branch;
            if (is_zero_trip) self.in_dead_branch = true;
            defer self.in_dead_branch = prev_dead;
            const loop_acc_start = if (self.current_accesses) |al| al.items.len else 0;
            _ = try checkBlockStatements(self, &fs.body, null, false, null, null);
            if (iter_res.ty.* == .collection) {
                if (recordOfType(elem_ty)) |ridx| {
                    self.markHotFieldsSince(ridx, loop_acc_start);
                }
            }
        },
        .expr_stmt => |es| {
            for (es.attrs) |attr| {
                if (attr.payload == .layout) {
                    if (attr.payload.layout == .auto) {
                        if (self.findCollectionTargetInExpr(es.expr)) |col_info| {
                            self.record_defs.items[col_info.ridx].auto_layout_requested = true;
                        }
                    } else {
                        const col_lay = try self.resolveLayoutAttr(attr.span, attr.payload.layout);
                        if (col_lay) |cl| {
                            if (self.findCollectionTargetInExpr(es.expr)) |col_info| {
                                self.record_defs.items[col_info.ridx].collection_layout = cl;
                                if (!self.hasCollectionNamed(col_info.name)) {
                                    try self.checked_collections.append(self.alloc, .{
                                        .name = col_info.name,
                                        .layout = cl,
                                        .field_count = col_info.field_count,
                                    });
                                }
                            }
                        }
                    }
                }
            }
            _ = try self.checkExpr(es.expr, null);
        },
    }
}


pub fn findCollectionTargetInExpr(self: *Analyzer, expr: *const ast.Expr) ?struct { ridx: usize, name: []const u8, field_count: usize } {
    var cur = expr;
    while (true) {
        switch (cur.*) {
            .binary => |b| {
                if (b.op == .pipe) {
                    cur = b.left;
                    continue;
                }
                return null;
            },
            .ident => |sp| {
                const vname = sp.slice(self.source);
                if (self.lookupVar(vname)) |vb| {
                    if (recordOfType(vb.ty)) |ridx| {
                        return .{
                            .ridx = ridx,
                            .name = self.record_defs.items[ridx].name,
                            .field_count = @max(@as(usize, 1), self.record_defs.items[ridx].fields.len),
                        };
                    }
                }
                return null;
            },
            else => return null,
        }
    }
}


fn checkByteCountdownWrites(self: *Analyzer, measure: *const ast.Expr, accesses: []const AccessRecord, span: ast.Span) void {
    const ty = self.expr_types.get(measure) orelse return;
    if (!ty.eql(.{ .int = .{ .bits = 8, .signed = false } })) return;
    const path = self.extractPureFieldPath(measure) orelse return;
    const binding = self.lookupVar(path.root) orelse return;
    const record = recordOfType(binding.ty) orelse return;
    const field = self.findRecordField(record, path.field) orelse return;
    const root = binding.view_root orelse path.root;
    const owner = self.lookupVar(root) orelse return;

    var saw_write = false;
    for (accesses) |access| {
        if (!access.is_write or !std.mem.eql(u8, access.root_name, root) or
            access.root_decl_start != owner.decl_span.start or !fieldsMayOverlap(access.field_idx, field)) continue;
        if (saw_write) {
            self.addError(.termination_error, span, "byte countdown may write its measure more than once");
            return;
        }
        saw_write = true;
    }
    if (!saw_write) {
        self.addError(.termination_error, span, "byte countdown does not write the measured binding");
    }
}


pub fn bindPattern(
    self: *Analyzer,
    pat: *const ast.Pattern,
    ty: *const Ty,
    range: ?IntRange,
    default_mut: bool,
) std.mem.Allocator.Error!void {
    switch (pat.*) {
        .wildcard, .literal, .range => {},
        .ident => |id| {
            const name = id.name.slice(self.source);
            if (self.lookupVar(name)) |previous| {
                if (previous.explicitly_moved) {
                    self.addError(.use_after_move, id.span, "cannot reuse a retired owner name");
                }
            }
            try self.scopes.append(self.alloc, .{
                .name = name,
                .ty = ty,
                .range = range,
                .mutable = default_mut or id.mutable,
                .moved = false,
                .authorized_paths = null,
                .decl_span = id.span,
                .ssa_version = blk_ssa: {
                    const v = self.next_ssa_version;
                    self.next_ssa_version +%= 1;
                    break :blk_ssa v;
                },
            });
        },
        .alias => |al| {
            try self.bindPattern(al.inner, ty, range, default_mut);
            try self.scopes.append(self.alloc, .{
                .name = al.name.slice(self.source),
                .ty = ty,
                .range = range,
                .mutable = default_mut,
                .moved = false,
                .authorized_paths = null,
                .decl_span = al.name,
                .ssa_version = blk_ssa: {
                    const v = self.next_ssa_version;
                    self.next_ssa_version +%= 1;
                    break :blk_ssa v;
                },
            });
        },
        .tuple => |tp| {
            for (tp.elems, 0..) |el, i| {
                const ety: *const Ty = if (ty.* == .tuple and i < ty.tuple.len) ty.tuple[i] else ty;
                try self.bindPattern(el, ety, ety.rangeOf(), default_mut);
            }
        },
        .list => |ls| {
            for (ls.elems) |el| {
                const ety: *const Ty = if (ty.* == .slice) ty.slice.elem else ty;
                try self.bindPattern(el, ety, ety.rangeOf(), default_mut);
            }
            if (ls.rest) |rest| {
                try self.scopes.append(self.alloc, .{
                    .name = rest.slice(self.source),
                    .ty = ty,
                    .range = null,
                    .mutable = default_mut,
                    .moved = false,
                    .authorized_paths = null,
                    .decl_span = rest,
                });
            }
        },
        .constructor => |ctor| {
            const vname = if (ctor.path.len > 0) ctor.path[ctor.path.len - 1].slice(self.source) else "";
            if (ty.* == .option) {
                if (std.mem.eql(u8, vname, "Some") and ctor.args.len >= 1) {
                    try self.bindPattern(ctor.args[0].pattern, ty.option, ty.option.rangeOf(), default_mut);
                }
                return;
            }
            if (ty.* == .result) {
                if (std.mem.eql(u8, vname, "Ok") and ctor.args.len >= 1) {
                    try self.bindPattern(ctor.args[0].pattern, ty.result.ok, ty.result.ok.rangeOf(), default_mut);
                } else if (std.mem.eql(u8, vname, "Err") and ctor.args.len >= 1) {
                    try self.bindPattern(ctor.args[0].pattern, ty.result.err, ty.result.err.rangeOf(), default_mut);
                }
                return;
            }
            const opt_var = self.lookupConstructorVariant(ctor.path, ty);
            for (ctor.args, 0..) |arg, ai| {
                const arg_ty: *const Ty = if (opt_var) |vi| blk: {
                    if (arg.label) |lbl| {
                        const lname = lbl.slice(self.source);
                        for (vi.field_labels, 0..) |flbl, fi| {
                            if (flbl != null and std.mem.eql(u8, flbl.?, lname)) {
                                break :blk vi.field_types[fi];
                            }
                        }
                    }
                    if (ai < vi.field_types.len) break :blk vi.field_types[ai];
                    break :blk try self.allocTy(.err);
                } else try self.allocTy(.err);
                try self.bindPattern(arg.pattern, arg_ty, arg_ty.rangeOf(), default_mut);
            }
        },
        .or_pat => |op| {
            if (op.alternatives.len > 0) {
                try self.bindPattern(op.alternatives[0], ty, range, default_mut);
            }
        },
    }
}

pub const WriteTargetInfo = struct {
    ty: *const Ty,
    range: ?IntRange,
};


pub fn finalizeInferredType(self: *Analyzer, span: ast.Span, res: ExprResult) std.mem.Allocator.Error!*const Ty {
    if (res.unsized_literal) |lit| {
        const rng: IntRange = if (lit.negative) blk: {
            if (lit.mag > @as(u128, @intCast(std.math.maxInt(i128)))) {
                return try self.allocTy(.{ .int = .{ .signed = true, .bits = 129 } });
            }
            break :blk IntRange.singleton(-@as(i128, @intCast(lit.mag)));
        } else blk: {
            if (lit.mag > @as(u128, @intCast(std.math.maxInt(i128)))) {
                return try self.allocTy(.{ .int = .{ .signed = false, .bits = int_range.minUnsignedBits(lit.mag) } });
            }
            break :blk IntRange.singleton(@intCast(lit.mag));
        };
        const it = int_range.inferIntegerType(rng) orelse {
            self.addError(.width_exceeded, span, "integer literal exceeds maximum 65535 bits");
            return try self.allocTy(.err);
        };
        return try self.allocTy(.{ .int = it });
    }
    if (res.ty.* != .err) return res.ty;
    if (res.range) |rng| {
        const it = int_range.inferIntegerType(rng) orelse {
            self.addError(.width_exceeded, span, "computed integer range exceeds 65535 bits");
            return try self.allocTy(.err);
        };
        return try self.allocTy(.{ .int = it });
    }
    return res.ty;
}

const f32_exact_int_limit: i128 = 16_777_216;
const f64_exact_int_limit: i128 = 9_007_199_254_740_992;


pub fn intRangeFitsFloat(rng: IntRange, is_f64: bool) bool {
    return switch (rng) {
        .bounded => |b| blk: {
            const lim = if (is_f64) f64_exact_int_limit else f32_exact_int_limit;
            break :blk b.lo >= -lim and b.hi <= lim;
        },
        .wide => |w| w.bits <= (if (is_f64) @as(u16, 53) else @as(u16, 24)),
    };
}


pub fn canWidenNumericLossless(src_ty: *const Ty, src_range: ?IntRange, dst_ty: *const Ty) bool {
    switch (dst_ty.*) {
        .int => |it| {
            const eff = src_range orelse src_ty.rangeOf() orelse return false;
            return eff.fitsType(it);
        },
        .int_range => |ir| {
            const eff = src_range orelse src_ty.rangeOf() orelse return false;
            return ir.range.containsRange(eff);
        },
        .f32 => {
            if (src_ty.* == .f32) return true;
            const eff = src_range orelse src_ty.rangeOf() orelse return false;
            return intRangeFitsFloat(eff, false);
        },
        .f64 => {
            if (src_ty.* == .f32 or src_ty.* == .f64) return true;
            const eff = src_range orelse src_ty.rangeOf() orelse return false;
            return intRangeFitsFloat(eff, true);
        },
        else => return false,
    }
}


pub fn joinLosslessScalarTy(self: *Analyzer, a: *const Ty, b: *const Ty) std.mem.Allocator.Error!?*const Ty {
    if (a.eql(b.*)) return a;
    if (a.isInteger() != null and b.isInteger() != null) {
        const r1 = a.rangeOf() orelse return null;
        const r2 = b.rangeOf() orelse return null;
        const jr = r1.join(r2);
        const it = int_range.inferIntegerType(jr) orelse return null;
        return try self.allocTy(.{ .int = it });
    }
    if ((a.* == .f64 and b.* == .f32) or (a.* == .f32 and b.* == .f64)) {
        return try self.allocTy(.f64);
    }
    if (a.* == .f32 or a.* == .f64) {
        if (b.isInteger() != null) {
            const r = b.rangeOf() orelse return null;
            if (a.* == .f32 and intRangeFitsFloat(r, false)) return a;
            if (intRangeFitsFloat(r, true)) return try self.allocTy(.f64);
        }
        return null;
    }
    if (b.* == .f32 or b.* == .f64) {
        if (a.isInteger() != null) {
            const r = a.rangeOf() orelse return null;
            if (b.* == .f32 and intRangeFitsFloat(r, false)) return b;
            if (intRangeFitsFloat(r, true)) return try self.allocTy(.f64);
        }
        return null;
    }
    return null;
}


pub fn formatRangeDesc(self: *Analyzer, ty: *const Ty, rng_opt: ?IntRange) []const u8 {
    if (rng_opt) |rng| {
        switch (rng) {
            .bounded => |b| {
                if (int_range.inferIntegerType(rng)) |synth| {
                    return std.fmt.allocPrint(self.alloc, "{d}..={d} ({c}{d})", .{
                        b.lo,
                        b.hi,
                        if (synth.signed) @as(u8, 'i') else @as(u8, 'u'),
                        synth.bits,
                    }) catch "integer range";
                }
                return std.fmt.allocPrint(self.alloc, "{d}..={d}", .{ b.lo, b.hi }) catch "integer range";
            },
            .wide => |w| {
                return std.fmt.allocPrint(self.alloc, "{c}{d}", .{
                    if (w.signed) @as(u8, 'i') else @as(u8, 'u'),
                    w.bits,
                }) catch "wide integer";
            },
        }
    }
    if (ty.isInteger()) |it| {
        return std.fmt.allocPrint(self.alloc, "{c}{d}", .{
            if (it.signed) @as(u8, 'i') else @as(u8, 'u'),
            it.bits,
        }) catch "integer";
    }
    return "target type";
}


pub fn reportOverflowDiagnostic(
    self: *Analyzer,
    span: ast.Span,
    op_hint: ?ast.BinaryOp,
    src_ty: *const Ty,
    src_range: ?IntRange,
    dst_ty: *const Ty,
) void {
    const src_desc = self.formatRangeDesc(src_ty, src_range orelse src_ty.rangeOf());
    const dst_desc = self.formatRangeDesc(dst_ty, dst_ty.rangeOf());
    const op_advice: []const u8 = if (op_hint) |op| switch (op) {
        .add => "use '+|' (saturating) or '+%' (wrapping)",
        .sub => "use '-|' (saturating) or '-%' (wrapping)",
        .mul => "use '*|' (saturating) or '*%' (wrapping)",
        else => "use saturating '+|'/'-|'/'*|' or wrapping '+%'/'-%'/'*%'",
    } else "use saturating '+|'/'-|'/'*|' or wrapping '+%'/'-%'/'*%'";
    const msg = std.fmt.allocPrint(
        self.alloc,
        "potential integer overflow: expression range {s} exceeds target {s}; help: {s}, widen target type, or add a range guard",
        .{ src_desc, dst_desc, op_advice },
    ) catch "potential integer overflow: expression range exceeds target integer type";
    self.addError(.potential_overflow, span, msg);
}


pub fn checkAssignmentValue(self: *Analyzer, span: ast.Span, target: *const Ty, val: ExprResult) std.mem.Allocator.Error!void {
    try self.checkAssignmentValueWithOp(span, target, val, null);
}


pub fn checkAssignmentValueWithOp(
    self: *Analyzer,
    span: ast.Span,
    target: *const Ty,
    val: ExprResult,
    op_hint: ?ast.BinaryOp,
) std.mem.Allocator.Error!void {
    if (target.* == .err) return;
    if (val.ty.* == .err and val.unsized_literal == null and val.range == null) return;

    // Check unsized integer literal fit directly against target integer / IntRange / float / scalar View type.
    if (val.unsized_literal) |lit| {
        const lit_target: *const Ty = if (target.* == .view) target.view.target else target;
        switch (lit_target.*) {
            .int => |it| {
                const ok = if (lit.negative) int_range.fitsSignedNegated(lit.mag, it) else int_range.fitsNonNeg(lit.mag, it);
                if (!ok) {
                    self.addError(.literal_out_of_range, span, "integer literal out of range for target bit-width type");
                }
                return;
            },
            .int_range => |ir| {
                if (val.range) |lr| {
                    if (!ir.range.containsRange(lr)) {
                        self.addError(.literal_out_of_range, span, "integer literal out of range for Int(lo..hi) bounds");
                    }
                }
                return;
            },
            .f32, .f64 => {
                if (val.range) |lr| {
                    if (!intRangeFitsFloat(lr, lit_target.* == .f64)) {
                        self.addError(.literal_out_of_range, span, "integer literal exceeds exact float precision; use explicit 'as'");
                    }
                }
                return;
            },
            else => {
                self.addError(.type_mismatch, span, "integer literal assigned to non-integer target type");
                return;
            },
        }
    }

    // Check lossless numeric widening & integer overflow safety!
    switch (target.*) {
        .int, .int_range => {
            if (val.ty.isInteger() != null or val.ty.* == .int_range) {
                if (!canWidenNumericLossless(val.ty, val.range, target)) {
                    self.reportOverflowDiagnostic(span, op_hint, val.ty, val.range, target);
                }
                return;
            }
        },
        .f32, .f64 => {
            if (val.ty.* == .f32 or val.ty.* == .f64 or val.ty.isInteger() != null or val.ty.* == .int_range) {
                if (!canWidenNumericLossless(val.ty, val.range, target)) {
                    self.addError(.type_mismatch, span, "cannot implicitly widen float or wide integer without precision loss; use explicit 'as'");
                }
                return;
            }
        },
        else => {},
    }

    if (target.* == .path_borrow) {
        if (target.path_borrow.base.eql(val.ty.*)) return;
        if (target.path_borrow.base.* == .collection and val.ty.* == .vec and
            target.path_borrow.base.collection.elem_ty.eql(val.ty.vec.elem_ty.*))
        {
            return;
        }
    }
    if (val.ty.* == .path_borrow) {
        if (val.ty.path_borrow.base.eql(target.*)) return;
    }
    if (target.* == .collection and val.ty.* == .vec) {
        if (target.collection.elem_ty.eql(val.ty.vec.elem_ty.*)) return;
    }
    if (target.* == .view) {
        const inner_ok = switch (val.ty.*) {
            .view => |vv| blk: {
                if (target.view.mode == .exclusive and vv.mode == .shared) {
                    self.addError(.borrow_conflict, span, "cannot coerce shared View to Exclusive View");
                }
                if (target.view.target.* == .slice and vv.target.* == .slice) {
                    break :blk target.view.target.slice.elem.eql(vv.target.slice.elem.*);
                }
                if (target.view.target.* == .collection and vv.target.* == .vec) {
                    break :blk target.view.target.collection.elem_ty.eql(vv.target.vec.elem_ty.*);
                }
                break :blk target.view.target.eql(vv.target.*);
            },
            .path_borrow => |pb| blk: {
                if (target.view.mode == .exclusive and pb.mode != null and pb.mode.? == .shared) {
                    self.addError(.borrow_conflict, span, "cannot coerce shared path borrow to Exclusive View");
                }
                break :blk target.view.target.eql(pb.base.*);
            },
            .vec => |vc| blk: {
                if (target.view.target.* == .collection) {
                    break :blk target.view.target.collection.elem_ty.eql(vc.elem_ty.*);
                }
                if (target.view.target.* == .slice) {
                    break :blk target.view.target.slice.elem.eql(vc.elem_ty.*);
                }
                break :blk target.view.target.eql(val.ty.*);
            },
            .slice => |sl| blk: {
                if (target.view.target.* != .slice) break :blk false;
                if (target.view.mode == .exclusive and !sl.mutable) {
                    self.addError(.mutability_error, span, "cannot coerce immutable slice to Exclusive View");
                }
                break :blk target.view.target.slice.elem.eql(sl.elem.*);
            },
            else => target.view.target.eql(val.ty.*),
        };
        if (inner_ok) return;
    }
    if (target.* == .slice and val.ty.* == .vec) {
        if (!target.slice.mutable and target.slice.elem.eql(val.ty.vec.elem_ty.*)) return;
    }
    if (target.* == .slice and val.ty.* == .slice) {
        if (target.slice.mutable and !val.ty.slice.mutable) {
            self.addError(.mutability_error, span, "cannot pass immutable slice where mutable '[mut T]' is expected");
            return;
        }
        if (target.slice.elem.eql(val.ty.slice.elem.*)) return;
    }
    if (target.* == .option and val.ty.* == .option) {
        if (val.ty.option.* == .err or target.option.* == .err or target.option.eql(val.ty.option.*)) return;
        self.addError(.type_mismatch, span, "Option element type mismatch");
        return;
    }
    if (target.* == .result and val.ty.* == .result) {
        const ok_ok = val.ty.result.ok.* == .err or target.result.ok.* == .err or target.result.ok.eql(val.ty.result.ok.*);
        const err_ok = val.ty.result.err.* == .err or target.result.err.* == .err or target.result.err.eql(val.ty.result.err.*);
        if (ok_ok and err_ok) return;
        self.addError(.type_mismatch, span, "Result payload or error type mismatch");
        return;
    }
    if (target.* == .fn_ty and val.ty.* == .fn_ty) {
        const tf = target.fn_ty;
        const vf = val.ty.fn_ty;
        if (vf.is_once and !tf.is_once) {
            self.addError(.affine_capture, span, "cannot pass affine 'once fn' where reusable 'fn' is expected");
            return;
        }
        if (!tf.ret.eql(vf.ret.*)) {
            self.addError(.type_mismatch, span, "function signature mismatch");
            return;
        }
        if (!types.fnParamsIsoMatch(tf.params, vf.params)) {
            self.addError(.type_mismatch, span, "function parameter type mismatch");
            return;
        }
        return;
    }
    if (target.* == .applied and val.ty.* == .applied) {
        const ta = target.applied;
        const va = val.ty.applied;
        if (ta.kind == va.kind and ta.decl_idx == va.decl_idx and ta.brand_inst != null and va.brand_inst != null and
            !std.mem.eql(u8, ta.brand_inst.?, va.brand_inst.?))
        {
            self.addError(.type_mismatch, span, "branded container instance mismatch: cannot mix values created with different instances");
            return;
        }
    }
    if (!target.eql(val.ty.*)) {
        self.addError(.type_mismatch, span, "expression type does not match expected type");
    }
}


pub fn checkExpr(self: *Analyzer, expr: *const ast.Expr, expected: ?*const Ty) std.mem.Allocator.Error!ExprResult {
    const res = try self.checkExprInner(expr, expected);
    try self.expr_types.put(self.alloc, expr, res.ty);
    return res;
}


pub fn evalStaticBoolCond(self: *Analyzer, cond: *const ast.Expr) ?bool {
    switch (cond.*) {
        .bool_lit => |bl| return bl.value,
        .unary => |u| {
            if (u.op == .not) {
                if (self.evalStaticBoolCond(u.operand)) |v| return !v;
            }
            return null;
        },
        .binary => |b| {
            if (self.exprSameFieldPath(b.left, b.right)) {
                return switch (b.op) {
                    .eq, .le, .ge => true,
                    .ne, .lt, .gt => false,
                    else => null,
                };
            }
            if (b.op == .and_op) {
                const l = self.evalStaticBoolCond(b.left);
                const r = self.evalStaticBoolCond(b.right);
                if (l == false or r == false) return false;
                if (l == true and r == true) return true;
                return null;
            }
            if (b.op == .or_op) {
                const l = self.evalStaticBoolCond(b.left);
                const r = self.evalStaticBoolCond(b.right);
                if (l == true or r == true) return true;
                if (l == false and r == false) return false;
                return null;
            }
            const lr_opt: ?IntRange = if (self.knownBoundValue(b.left)) |value| IntRange.singleton(value) else if (self.expr_types.get(b.left)) |lt| lt.rangeOf() else null;
            const rr_opt: ?IntRange = if (self.knownBoundValue(b.right)) |value| IntRange.singleton(value) else if (self.expr_types.get(b.right)) |rt| rt.rangeOf() else null;
            if (lr_opt != null and rr_opt != null and lr_opt.? == .bounded and rr_opt.? == .bounded) {
                const lr = lr_opt.?.bounded;
                const rr = rr_opt.?.bounded;
                switch (b.op) {
                    .lt => {
                        if (lr.hi < rr.lo) return true;
                        if (lr.lo >= rr.hi) return false;
                    },
                    .le => {
                        if (lr.hi <= rr.lo) return true;
                        if (lr.lo > rr.hi) return false;
                    },
                    .gt => {
                        if (lr.lo > rr.hi) return true;
                        if (lr.hi <= rr.lo) return false;
                    },
                    .ge => {
                        if (lr.lo >= rr.hi) return true;
                        if (lr.hi < rr.lo) return false;
                    },
                    .eq => {
                        if (lr.hi < rr.lo or lr.lo > rr.hi) return false;
                        if (lr.lo == lr.hi and rr.lo == rr.hi and lr.lo == rr.lo) return true;
                    },
                    .ne => {
                        if (lr.hi < rr.lo or lr.lo > rr.hi) return true;
                        if (lr.lo == lr.hi and rr.lo == rr.hi and lr.lo == rr.lo) return false;
                    },
                    else => {},
                }
            }
            return null;
        },
        else => return null,
    }
}


pub fn checkExprInner(self: *Analyzer, expr: *const ast.Expr, expected: ?*const Ty) std.mem.Allocator.Error!ExprResult {
    switch (expr.*) {
        .int_lit => |sp| {
            const parsed = int_range.parseIntLiteral(sp.slice(self.source)) orelse {
                self.addError(.literal_out_of_range, sp, "integer literal exceeds 128-bit constant parser range");
                return .{ .ty = try self.allocTy(.err), .range = null };
            };
            const rng: ?IntRange = if (parsed.value <= @as(u128, @intCast(std.math.maxInt(i128))))
                IntRange.singleton(@intCast(parsed.value))
            else
                null;
            if (expected != null and (expected.?.* == .f32 or expected.?.* == .f64)) {
                if (rng == null or !intRangeFitsFloat(rng.?, expected.?.* == .f64)) {
                    self.addError(.literal_out_of_range, sp, "integer literal exceeds exact float precision; use explicit 'as'");
                }
                return .{
                    .ty = expected.?,
                    .range = rng,
                    .unsized_literal = .{ .negative = false, .mag = parsed.value },
                };
            }
            if (expected != null and isTraitDispatchableScalarTarget(expected.?)) {
                if (try self.resolveNumeralFromInt(expr, sp, parsed.value, false, expected.?)) |res_ty| {
                    return .{ .ty = res_ty, .range = null };
                }
            }
            const inf_ty = if (expected != null and expected.?.isInteger() != null)
                expected.?
            else if (rng) |r| blk: {
                const it = int_range.inferIntegerType(r) orelse return .{ .ty = try self.allocTy(.err), .range = null };
                break :blk try self.allocTy(.{ .int = it });
            } else try self.allocTy(.{ .int = .{ .signed = false, .bits = int_range.minUnsignedBits(parsed.value) } });
            return .{
                .ty = inf_ty,
                .range = rng,
                .unsized_literal = .{ .negative = false, .mag = parsed.value },
            };
        },
        .float_lit => |sp| {
            const raw = sp.slice(self.source);
            const fty: *const Ty = if (std.mem.endsWith(u8, raw, "f32"))
                try self.allocTy(.f32)
            else if (std.mem.endsWith(u8, raw, "f64"))
                try self.allocTy(.f64)
            else
                expected orelse try self.allocTy(.f64);
            return .{ .ty = fty, .range = null };
        },
        .string_lit => return .{ .ty = try self.allocTy(.string), .range = null },
        .bool_lit => return .{ .ty = try self.allocTy(.bool), .range = null },
        .placeholder => return .{ .ty = try self.allocTy(.err), .range = null },
        .forall_expr => |fe| {
            const lo_res = try self.checkExpr(fe.lo, null);
            _ = try self.checkExpr(fe.hi, lo_res.ty);
            try self.pushScope();
            defer self.popScope();
            try self.scopes.append(self.alloc, .{
                .name = fe.var_name.slice(self.source),
                .ty = lo_res.ty,
                .mutable = false,
                .moved = false,
                .range = null,
                .authorized_paths = null,
                .decl_span = fe.var_name,
            });
            const bool_ty = try self.allocTy(.bool);
            _ = try self.checkExpr(fe.body, bool_ty);
            return .{ .ty = bool_ty, .range = null };
        },
        .ident => |sp| {
            const name = sp.slice(self.source);
            if (self.lookupVar(name)) |vb| {
                if (vb.moved) {
                    self.addError(.use_after_move, sp, "use of moved affine resource");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                }
                if (!self.in_projection_base and vb.authorized_paths != null and
                    (vb.ty.* == .record or vb.ty.* == .applied))
                {
                    self.checkAuthorizedPathAccess(name, null, false, false, sp);
                }
                if (self.active_fork_start) |fstart| {
                    if (!self.in_projection_base and vb.decl_span.start < fstart and vb.ty.* != .fn_ty) {
                        try self.recordBindingRead(sp, vb);
                    }
                }
                // Implicit affine consumption if value is non-copyable (and not explicitly borrowed via call/field).
                return .{ .ty = vb.ty, .range = vb.range };
            }
            if (self.findConstInModule(self.current_module_id, name)) |ce| {
                try self.resolved_idents.put(self.alloc, expr, ce.name);
                return .{ .ty = ce.ty, .range = ce.range };
            }
            if (self.findFnInModule(self.current_module_id, name)) |fidx| {
                const fs = self.fn_sigs.items[fidx];
                if (!fs.is_extern and fs.decl_index != null and self.current_fn_decl_index != null and
                    fs.decl_index.? > self.current_fn_decl_index.?)
                {
                    self.addError(.unknown_ident, sp, "cannot reference function before its declaration");
                }
                try self.resolved_idents.put(self.alloc, expr, fs.name);
                return .{ .ty = try self.allocTy(.{ .fn_ty = .{ .params = fs.params, .ret = fs.ret } }), .range = null };
            }
            if (self.memberImportTarget(self.current_module_id, name)) |target_mod| {
                if (self.findConstInModule(target_mod, name)) |ce| {
                    if (!ce.is_pub and target_mod != self.current_module_id) {
                        self.addError(.visibility_error, sp, "cannot access private constant from imported module");
                    }
                    try self.resolved_idents.put(self.alloc, expr, ce.name);
                    return .{ .ty = ce.ty, .range = ce.range };
                }
                if (self.findFnInModule(target_mod, name)) |fidx| {
                    const fs = self.fn_sigs.items[fidx];
                    if (!fs.is_pub and target_mod != self.current_module_id) {
                        self.addError(.visibility_error, sp, "cannot access private function from imported module");
                    }
                    try self.resolved_idents.put(self.alloc, expr, fs.name);
                    return .{ .ty = try self.allocTy(.{ .fn_ty = .{ .params = fs.params, .ret = fs.ret } }), .range = null };
                }
            }
            if (self.module_slices.len == 0 or self.namespace_modules.contains(self.current_module_id)) {
                if (self.const_map.get(name)) |ce| {
                    return .{ .ty = ce.ty, .range = ce.range };
                }
                if (self.findFnIndex(name)) |fidx| {
                    const fs = self.fn_sigs.items[fidx];
                    return .{ .ty = try self.allocTy(.{ .fn_ty = .{ .params = fs.params, .ret = fs.ret } }), .range = null };
                }
            }
            // Check ADT zero-arg constructors if referenced unqualified.
            if (self.lookupADTVariantType(name)) |aty| {
                return .{ .ty = aty, .range = null };
            }
            self.addError(.unknown_ident, sp, "use of undeclared identifier");
            return .{ .ty = try self.allocTy(.err), .range = null };
        },
        .upper_ident => |sp| {
            const name = sp.slice(self.source);
            if (std.mem.eql(u8, name, "None")) {
                return .{ .ty = expected orelse try self.allocTy(.{ .option = try self.allocTy(.err) }), .range = null };
            }
            if (self.lookupADTVariantType(name)) |aty| {
                return .{ .ty = aty, .range = null };
            }
            if (self.findADTInModule(self.current_module_id, name)) |aidx| {
                return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
            }
            if (self.memberImportTarget(self.current_module_id, name)) |target_mod| {
                if (self.findADTInModule(target_mod, name)) |aidx| {
                    return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
                }
            }
            if (self.module_slices.len == 0 or self.namespace_modules.contains(self.current_module_id)) {
                if (self.findADTIndex(name)) |aidx| {
                    return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
                }
            }
            return .{ .ty = expected orelse try self.allocTy(.{ .type_var = name }), .range = null };
        },
        .unary => |u| {
            if (u.op == .neg and u.operand.* == .int_lit) {
                const parsed = int_range.parseIntLiteral(u.operand.int_lit.slice(self.source)) orelse {
                    self.addError(.literal_out_of_range, u.span, "negated integer literal out of range");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                };
                const neg_rng: ?IntRange = if (parsed.value == @as(u128, 1) << 127)
                    IntRange.singleton(std.math.minInt(i128))
                else if (parsed.value <= @as(u128, @intCast(std.math.maxInt(i128))))
                    IntRange.singleton(-@as(i128, @intCast(parsed.value)))
                else
                    null;
                if (expected != null and (expected.?.* == .f32 or expected.?.* == .f64)) {
                    if (neg_rng == null or !intRangeFitsFloat(neg_rng.?, expected.?.* == .f64)) {
                        self.addError(.literal_out_of_range, u.span, "negated integer literal exceeds exact float precision; use explicit 'as'");
                    }
                    return .{
                        .ty = expected.?,
                        .range = neg_rng,
                        .unsized_literal = .{ .negative = true, .mag = parsed.value },
                    };
                }
                if (expected != null and isTraitDispatchableScalarTarget(expected.?)) {
                    if (try self.resolveNumeralFromInt(expr, u.span, parsed.value, true, expected.?)) |res_ty| {
                        return .{ .ty = res_ty, .range = null };
                    }
                }
                const ty = if (expected != null and expected.?.isInteger() != null)
                    expected.?
                else if (neg_rng) |nr| blk: {
                    const it = int_range.inferIntegerType(nr) orelse return .{ .ty = try self.allocTy(.err), .range = null };
                    break :blk try self.allocTy(.{ .int = it });
                } else try self.allocTy(.err);
                return .{
                    .ty = ty,
                    .range = neg_rng,
                    .unsized_literal = .{ .negative = true, .mag = parsed.value },
                };
            }
            if (u.op == .move_op) {
                const op_res = try self.checkExpr(u.operand, expected);
                if (!self.in_dead_branch and u.operand.* == .ident) {
                    const vname = u.operand.ident.slice(self.source);
                    if (self.lookupVar(vname)) |vb| {
                        const is_record = vb.ty.* == .record or
                            (vb.ty.* == .applied and vb.ty.applied.kind == .record);
                        if (!vb.ty.isCopyable() or is_record) {
                            vb.moved = true;
                            vb.explicitly_moved = true;
                        }
                    }
                }
                return op_res;
            }
            const op_res = try self.checkExpr(u.operand, expected);
            if (u.op == .neg) {
                if (isTraitDispatchableScalarTarget(op_res.ty)) {
                    if (try self.resolveNumericTraitByName(expr, u.span, "Ring", "neg", op_res.ty)) |_| {
                        return .{ .ty = op_res.ty, .range = null };
                    }
                }
                const rng = if (op_res.range) |r| r.neg() else null;
                if (op_res.range != null and rng == null) {
                    self.addError(.width_exceeded, u.span, "negation exceeds supported integer bit width");
                }
                const res_ty = if (rng) |nr| blk: {
                    const it = int_range.inferIntegerType(nr) orelse break :blk op_res.ty;
                    break :blk try self.allocTy(.{ .int_range = .{ .range = nr, .synthesized = it } });
                } else op_res.ty;
                return .{ .ty = res_ty, .range = rng };
            }
            if (u.op == .not) {
                return .{ .ty = try self.allocTy(.bool), .range = null };
            }
            return op_res;
        },
        .binary => |b| {
            if (b.op == .pipe) {
                return try self.checkPipeline(expr, b.left, b.right, expected);
            }
            const l_lit = isNumericLiteralExpr(b.left);
            const r_lit = isNumericLiteralExpr(b.right);
            var lr: ExprResult = undefined;
            var rr: ExprResult = undefined;
            if (l_lit and !r_lit) {
                rr = try self.checkExpr(b.right, null);
                const l_hint: ?*const Ty = if (rr.ty.* != .int_range and rr.ty.* != .err) rr.ty else expected;
                lr = try self.checkExpr(b.left, l_hint);
            } else {
                const l_exp: ?*const Ty = switch (b.op) {
                    .add_sat, .sub_sat, .mul_sat, .add_wrap, .sub_wrap, .mul_wrap => expected,
                    else => null,
                };
                lr = try self.checkExpr(b.left, l_exp);
                const r_hint: ?*const Ty = if (r_lit and b.op != .shl and b.op != .shr and lr.ty.* != .int_range and lr.ty.* != .err) lr.ty else null;
                rr = try self.checkExpr(b.right, r_hint);
            }
            switch (b.op) {
                .eq, .ne, .lt, .le, .gt, .ge => {
                    // Trait and top-level laws use logical equality in the law checker.
                    if (self.current_fn_ret != null and (lr.ty.* == .type_var or rr.ty.* == .type_var)) {
                        try resolveGenericComparison(self, expr, b.span, b.op, lr.ty, rr.ty);
                        return .{ .ty = try self.allocTy(.bool), .range = null };
                    }
                    const left = try self.readIntegerOperand(b.left, lr);
                    const right = try self.readIntegerOperand(b.right, rr);
                    return try self.combineBinary(b.span, b.op, left, right, expected);
                },
                .range, .range_eq, .sub_sat => {
                    const left = try self.readIntegerOperand(b.left, lr);
                    const right = try self.readIntegerOperand(b.right, rr);
                    return try self.combineBinary(b.span, b.op, left, right, expected);
                },
                else => {},
            }
            if ((b.op == .add or b.op == .sub or b.op == .mul or b.op == .div) and isTraitDispatchableScalarTarget(lr.ty)) {
                if (!lr.ty.eql(rr.ty.*)) {
                    self.addError(.type_mismatch, b.span, "binary operator operand types do not match");
                }
                if (try self.resolveNumericOpTrait(expr, b.span, b.op, lr.ty)) |_| {
                    return .{ .ty = lr.ty, .range = null };
                }
            }
            return try self.combineBinary(b.span, b.op, lr, rr, expected);
        },
        .cast => |c| {
            if (c.ty.* == .named and c.ty.named.path.len == 1 and c.ty.named.args.len == 0) {
                const probe = try self.checkExpr(c.expr, null);
                const vname = c.ty.named.path[0].slice(self.source);
                const adt_idx_opt: ?usize = switch (probe.ty.*) {
                    .adt => |ai| ai,
                    .applied => |ap| if (ap.kind == .adt) ap.decl_idx else null,
                    else => null,
                };
                if (adt_idx_opt) |ai| {
                    for (self.adt_defs.items[ai].variants) |v| {
                        if (std.mem.eql(u8, v.name, vname)) {
                            if (!self.in_dead_branch and c.expr.* == .ident) {
                                if (self.lookupVar(c.expr.ident.slice(self.source))) |binding| {
                                    if (binding.known_variant) |active| {
                                        if (!std.mem.eql(u8, active, vname)) {
                                            self.addError(.type_mismatch, c.span, "projection names an inactive variant");
                                        }
                                    }
                                }
                            }
                            return .{ .ty = try self.allocTy(.{ .tuple = v.field_types }), .range = null };
                        }
                    }
                }
            }
            const target_ty = try self.resolveType(c.ty);
            const inner = try self.checkExpr(c.expr, target_ty);
            const is_explicit_float_conv =
                ((target_ty.* == .f32 or target_ty.* == .f64) and
                    (inner.ty.isInteger() != null or inner.ty.* == .f32 or inner.ty.* == .f64)) or
                (target_ty.isInteger() != null and (inner.ty.* == .f32 or inner.ty.* == .f64));
            if (!is_explicit_float_conv) {
                try self.checkAssignmentValue(c.span, target_ty, inner);
            }
            return .{
                .ty = target_ty,
                .range = if (target_ty.isInteger() != null) (inner.range orelse target_ty.rangeOf()) else null,
            };
        },
        .call => |call_expr| {
            return try self.checkCall(expr, call_expr.span, call_expr.callee, call_expr.args, null, null, expected);
        },
        .field => |fld| {
            const fname = fld.name.slice(self.source);
            // Module-qualified member access: `math.SCALE`, `math.clamp`, `v2.Status.Idle`, `v2.Idle`.
            if (fld.target.* == .ident and self.lookupVar(fld.target.ident.slice(self.source)) == null) {
                const mod_alias = fld.target.ident.slice(self.source);
                if (self.resolveImportedModule(self.current_module_id, mod_alias)) |target_mod| {
                    const module_key = self.moduleKeyOf(target_mod) orelse "";
                    if (std.mem.eql(u8, module_key, "std/pool") and
                        (std.mem.eql(u8, fname, "with_capacity") or std.mem.eql(u8, fname, "spawn") or
                            std.mem.eql(u8, fname, "despawn") or std.mem.eql(u8, fname, "lookup") or
                            std.mem.eql(u8, fname, "get") or std.mem.eql(u8, fname, "contains") or
                            std.mem.eql(u8, fname, "len")))
                    {
                        return .{ .ty = try self.allocTy(.err), .range = null };
                    }
                    if (self.findConstInModule(target_mod, fname)) |ce| {
                        if (!ce.is_pub and target_mod != self.current_module_id) {
                            self.addError(.visibility_error, fld.name, "constant is private in imported module");
                        }
                        try self.resolved_idents.put(self.alloc, expr, ce.name);
                        return .{ .ty = ce.ty, .range = ce.range };
                    }
                    if (self.findFnInModule(target_mod, fname)) |fidx| {
                        const fs = self.fn_sigs.items[fidx];
                        if (!fs.is_pub and target_mod != self.current_module_id) {
                            self.addError(.visibility_error, fld.name, "function is private in imported module");
                        }
                        try self.resolved_idents.put(self.alloc, expr, fs.name);
                        return .{ .ty = try self.allocTy(.{ .fn_ty = .{ .params = fs.params, .ret = fs.ret } }), .range = null };
                    }
                    if (self.findADTInModule(target_mod, fname)) |aidx| {
                        if (!self.adt_defs.items[aidx].is_pub and target_mod != self.current_module_id) {
                            self.addError(.visibility_error, fld.name, "type is private in imported module");
                        }
                        return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
                    }
                    for (self.adt_defs.items, 0..) |adt_def, aidx| {
                        if (adt_def.module_id != target_mod) continue;
                        for (adt_def.variants) |v| {
                            if (std.mem.eql(u8, v.name, fname)) {
                                if (!adt_def.is_pub and target_mod != self.current_module_id) {
                                    self.addError(.visibility_error, fld.name, "type variant is private in imported module");
                                }
                                return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
                            }
                        }
                    }
                    self.addError(.unknown_ident, fld.name, "unknown symbol in imported module");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                }
            }
            if (fld.target.* == .field and fld.target.field.target.* == .ident and
                self.lookupVar(fld.target.field.target.ident.slice(self.source)) == null)
            {
                const mod_alias = fld.target.field.target.ident.slice(self.source);
                const adt_name = fld.target.field.name.slice(self.source);
                if (self.resolveImportedModule(self.current_module_id, mod_alias)) |target_mod| {
                    if (self.findADTInModule(target_mod, adt_name)) |aidx| {
                        if (!self.adt_defs.items[aidx].is_pub and target_mod != self.current_module_id) {
                            self.addError(.visibility_error, fld.target.field.name, "ADT type is private in imported module");
                        }
                        return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
                    }
                }
            }
            if (fld.target.* == .upper_ident) {
                const adt_name = fld.target.upper_ident.slice(self.source);
                if (self.resolveVisibleADTIndex(adt_name, fld.target.upper_ident)) |aidx| {
                    return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
                }
            }

            var base: ExprResult = undefined;
            var idx_key: ?AccessIndex = null;
            var resolved: ResolvedRoot = .{};
            const prev_proj = self.in_projection_base;
            self.in_projection_base = fld.target.* == .ident or fld.target.* == .index;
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
            if (self.pool_projections.get(fld.target)) |parent_projection| {
                const ridx = recordOfType(parent_projection.value_ty) orelse {
                    self.addError(.type_mismatch, fld.name, "nested Pool projection requires a record field");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                };
                const fidx = self.findRecordField(ridx, fname) orelse {
                    self.addError(.type_mismatch, fld.name, "unknown projected Pool field");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                };
                const next_ty = self.record_defs.items[ridx].fields[fidx].ty;
                const next_path = try self.alloc.alloc([]const u8, parent_projection.field_path.len + 1);
                @memcpy(next_path[0..parent_projection.field_path.len], parent_projection.field_path);
                next_path[parent_projection.field_path.len] = fname;
                try self.pool_projections.put(self.alloc, expr, .{
                    .pool_expr = parent_projection.pool_expr,
                    .pool_ty = parent_projection.pool_ty,
                    .field_path = next_path,
                    .value_ty = next_ty,
                });
                return .{ .ty = try self.allocTy(.{ .slice = .{ .mutable = false, .elem = next_ty } }), .range = null };
            }
            const pool_base_ty = switch (base.ty.*) {
                .view => base.ty.view.target,
                .path_borrow => base.ty.path_borrow.base,
                else => base.ty,
            };
            if (pool_base_ty.* == .pool) {
                const ridx = pool_base_ty.pool.elem_record orelse {
                    self.addError(.type_mismatch, fld.name, "Pool field projection requires a record payload");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                };
                const fidx = self.findRecordField(ridx, fname) orelse {
                    self.addError(.type_mismatch, fld.name, "unknown Pool payload field");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                };
                const projected_ty = self.record_defs.items[ridx].fields[fidx].ty;
                try self.pool_projections.put(self.alloc, expr, .{
                    .pool_expr = fld.target,
                    .pool_ty = pool_base_ty,
                    .field_path = try self.alloc.dupe([]const u8, &.{fname}),
                    .value_ty = projected_ty,
                });
                return .{ .ty = try self.allocTy(.{ .slice = .{ .mutable = false, .elem = projected_ty } }), .range = null };
            }
            if (std.mem.eql(u8, fname, "len")) {
                const is_len_container = switch (base.ty.*) {
                    .slice, .collection, .vec, .map, .set, .deque, .string => true,
                    .view => |v| v.target.* == .slice or v.target.* == .collection or v.target.* == .vec or v.target.* == .map or v.target.* == .set or v.target.* == .deque or v.target.* == .string,
                    else => false,
                };
                if (is_len_container) {
                    return .{
                        .ty = try self.allocTy(.{ .int = .{ .signed = false, .bits = 64 } }),
                        .range = if (self.knownCollectionLength(fld.target)) |length| IntRange.singleton(@intCast(length)) else null,
                    };
                }
            }
            if (recordOfType(base.ty)) |ridx| {
                if (self.findRecordField(ridx, fname)) |fidx| {
                    if (self.extractRootIdent(fld.target)) |raw_rn| {
                        self.checkAuthorizedPathAccess(raw_rn, fidx, false, false, fld.name);
                    }
                    if (resolved.root_name) |rn| {
                        try self.recordAccess(rn, ridx, fidx, false, fld.span, idx_key, resolved.through_view_id);
                    }
                    const rdef = self.record_defs.items[ridx];
                    const cf = rdef.fields[fidx];
                    var field_ty = cf.ty;
                    if (base.ty.* == .applied and rdef.type_params.len > 0) {
                        var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
                        for (rdef.type_params, 0..) |tp, ti| {
                            if (ti < base.ty.applied.args.len) try subst.put(self.alloc, tp, base.ty.applied.args[ti]);
                        }
                        field_ty = try self.substituteType(field_ty, &subst);
                    }
                    if (base.ty.* == .collection) {
                        return .{
                            .ty = try self.allocTy(.{ .slice = .{ .mutable = false, .elem = field_ty } }),
                            .range = null,
                        };
                    }
                    const narrowed_rng = if (fld.target.* == .ident)
                        self.lookupFieldRange(fld.target.ident.slice(self.source), fname)
                    else
                        null;
                    return .{ .ty = field_ty, .range = narrowed_rng orelse field_ty.rangeOf() };
                }
                self.addError(.unknown_ident, fld.name, "unknown field on record");
            }
            const tup_elems: ?[]const *const Ty = switch (base.ty.*) {
                .tuple => |ts| ts,
                .view => |v| if (v.target.* == .tuple) v.target.tuple else null,
                else => null,
            };
            if (tup_elems) |ts| {
                if (std.fmt.parseInt(usize, fname, 10) catch null) |tidx| {
                    if (tidx < ts.len) {
                        return .{ .ty = ts[tidx], .range = ts[tidx].rangeOf() };
                    }
                    self.addError(.unknown_ident, fld.name, "tuple index out of bounds");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                }
            }
            if (base.ty.isInteger() != null or base.ty.* == .int_range or
                base.ty.* == .f32 or base.ty.* == .f64 or base.ty.* == .bool or
                base.ty.* == .unit or base.ty.* == .string)
            {
                self.addError(.type_mismatch, fld.name, "cannot access field on non-record, non-tuple type");
            }
            return .{ .ty = try self.allocTy(.err), .range = null };
        },
        .index => |ix| {
            const prev_proj = self.in_projection_base;
            self.in_projection_base = true;
            const base = try self.checkExpr(ix.target, null);
            self.in_projection_base = false;
            if (self.pool_projections.get(ix.target)) |projection| {
                const index_res = try self.checkExpr(ix.idx, null);
                const identity_ty = try self.allocTy(.{ .hkt_app = .{ .ctor = "AethelIdentity", .arg = projection.pool_ty.pool.elem_ty } });
                const indexed_identity = if (index_res.ty.* == .option) index_res.ty.option else index_res.ty;
                if (!indexed_identity.eql(identity_ty.*) and indexed_identity.* != .err) {
                    self.addError(.type_mismatch, ix.idx.getSpan(), "Pool field indexing requires an identity of the pool payload type, optionally wrapped in Option");
                }
                try self.pool_projections.put(self.alloc, expr, projection);
                self.in_projection_base = prev_proj;
                return .{ .ty = try self.allocTy(.{ .option = projection.value_ty }), .range = null };
            }
            if (ix.idx.* == .binary and (ix.idx.binary.op == .range or ix.idx.binary.op == .range_eq)) {
                const interval = ix.idx.binary;
                const start = try self.checkExpr(interval.left, null);
                const end = try self.checkExpr(interval.right, null);
                const half_open = interval.op == .range;
                self.checkFixedCollectionBound(ix.target, interval.left, start, half_open);
                self.checkFixedCollectionBound(ix.target, interval.right, end, half_open);
                self.in_projection_base = prev_proj;
                const elem: *const Ty = switch (base.ty.*) {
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
                const is_mut = switch (base.ty.*) {
                    .slice => |sl| sl.mutable,
                    .collection, .vec => blk: {
                        if (self.extractRootIdent(ix.target)) |rn| {
                            if (self.lookupVar(rn)) |vb| {
                                if (vb.mutable or vb.authorized_paths != null) break :blk true;
                            }
                        }
                        break :blk false;
                    },
                    .view => |v| v.mode == .exclusive,
                    else => false,
                };
                if (base.ty.* == .collection or base.ty.* == .vec or
                    (base.ty.* == .view and (base.ty.view.target.* == .collection or base.ty.view.target.* == .vec)))
                {
                    const ridx_c = recordOfType(elem);
                    if (ridx_c != null and self.record_defs.items[ridx_c.?].collection_layout != null) {
                        const cl = self.record_defs.items[ridx_c.?].collection_layout.?;
                        if (cl == .soa or cl == .aosoa) {
                            return .{ .ty = try self.allocTy(.{ .collection = .{ .elem_record = ridx_c, .elem_ty = elem } }), .range = null };
                        }
                    }
                }
                return .{ .ty = try self.allocTy(.{ .slice = .{ .mutable = is_mut, .elem = elem } }), .range = null };
            }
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
            const elem: *const Ty = switch (base.ty.*) {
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
            if (!self.suppress_index_access) {
                const resolved = self.resolveAccessRoot(ix.target);
                if (resolved.root_name) |rn| {
                    const idx_key = resolved.view_index_key orelse self.extractAccessIndex(ix.idx);
                    try self.recordAccess(rn, recordOfType(elem), null, false, ix.span, idx_key, resolved.through_view_id);
                }
            }
            return .{ .ty = elem, .range = elem.rangeOf() };
        },
        .try_op => |t| {
            const inner = try self.checkExpr(t.operand, null);
            return switch (inner.ty.*) {
                .option => |o| blk: {
                    if (self.current_fn_ret == null or self.current_fn_ret.?.* != .option) {
                        self.addError(.type_mismatch, t.span, "'?' on Option requires enclosing function to return Option(...)");
                    }
                    break :blk .{ .ty = o, .range = o.rangeOf() };
                },
                .result => |r| blk: {
                    if (self.current_fn_ret == null or self.current_fn_ret.?.* != .result) {
                        self.addError(.type_mismatch, t.span, "'?' on Result requires enclosing function to return Result(...)");
                    } else if (self.current_fn_ret.?.result.err.* != .err and r.err.* != .err) {
                        try self.checkAssignmentValue(t.span, self.current_fn_ret.?.result.err, .{ .ty = r.err, .range = null });
                    }
                    break :blk .{ .ty = r.ok, .range = r.ok.rangeOf() };
                },
                .err => inner,
                else => blk: {
                    self.addError(.type_mismatch, t.span, "'?' operator requires Option(...) or Result(...) operand");
                    break :blk inner;
                },
            };
        },
        .record_lit => |rl| {
            const resolved_ridx: ?usize = blk: {
                if (rl.path.len >= 2) {
                    const mod_alias = rl.path[0].slice(self.source);
                    const tname = rl.path[rl.path.len - 1].slice(self.source);
                    if (self.resolveImportedModule(self.current_module_id, mod_alias)) |target_mod| {
                        if (self.findRecordInModule(target_mod, tname)) |ri| {
                            if (!self.record_defs.items[ri].is_pub and target_mod != self.current_module_id) {
                                self.addError(.visibility_error, rl.span, "cannot construct private record from imported module");
                            }
                            break :blk ri;
                        }
                    }
                }
                if (rl.path.len > 0) {
                    const name = rl.path[rl.path.len - 1].slice(self.source);
                    break :blk self.resolveVisibleRecordIndex(name, rl.path[0]);
                }
                break :blk null;
            };
            if (resolved_ridx) |ridx| {
                try self.resolved_records.put(self.alloc, expr, ridx);
                const rdef = self.record_defs.items[ridx];
                var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
                if (expected) |exp| {
                    if (exp.* == .applied and exp.applied.kind == .record and exp.applied.decl_idx == ridx) {
                        for (rdef.type_params, 0..) |tp, ti| {
                            if (ti < exp.applied.args.len) try subst.put(self.alloc, tp, exp.applied.args[ti]);
                        }
                    }
                }
                const initialized = try self.alloc.alloc(bool, rdef.fields.len);
                defer self.alloc.free(initialized);
                @memset(initialized, false);
                for (rl.fields) |rf_init| {
                    const fnm = rf_init.name.slice(self.source);
                    if (self.findRecordField(ridx, fnm)) |fi| {
                        if (initialized[fi]) {
                            self.addError(.duplicate_decl, rf_init.name, "duplicate record field initializer");
                        }
                        initialized[fi] = true;
                        const raw_fty = rdef.fields[fi].ty;
                        const fty = try self.substituteType(raw_fty, &subst);
                        const has_free = containsUnresolvedTypeVar(fty, &subst);
                        if (rf_init.value) |v| {
                            const vr = try self.checkExpr(v, if (has_free) null else fty);
                            const final_vt = if (has_free) try self.finalizeInferredType(v.getSpan(), vr) else vr.ty;
                            if (rdef.type_params.len > 0) {
                                if (!try self.unifyType(raw_fty, final_vt, &subst)) {
                                    self.addError(.type_mismatch, rf_init.span, "field value does not match generic record type parameter");
                                }
                            } else {
                                try self.checkAssignmentValue(rf_init.span, fty, vr);
                            }
                        } else if (self.lookupVar(fnm)) |binding| {
                            if (binding.authorized_paths != null) {
                                self.checkAuthorizedPathAccess(fnm, null, false, false, rf_init.name);
                            }
                        }
                    } else {
                        self.addError(.unknown_ident, rf_init.name, "unknown field in record literal");
                    }
                }
                for (rdef.fields, initialized) |field, has_initializer| {
                    if (!has_initializer) {
                        const message = try std.fmt.allocPrint(self.alloc, "missing initializer for record field '{s}'", .{field.name});
                        self.addError(.type_mismatch, rl.span, message);
                    }
                }
                if (rdef.invariants.items.len > 0) {
                    var fr_buf: [64]?IntRange = @splat(null);
                    var fe_buf: [64]?*const ast.Expr = @splat(null);
                    const n = @min(rdef.fields.len, 64);
                    for (0..n) |fi| {
                        fr_buf[fi] = rdef.fields[fi].ty.rangeOf();
                    }
                    for (rl.fields) |rf_init| {
                        const fnm = rf_init.name.slice(self.source);
                        if (self.findRecordField(ridx, fnm)) |fi| {
                            if (fi < n) {
                                fe_buf[fi] = rf_init.value;
                                if (rf_init.value) |fv| {
                                    if (self.evalInitFieldRange(fv, rdef.fields[fi].ty)) |frng| {
                                        fr_buf[fi] = frng;
                                    }
                                }
                            }
                        }
                    }
                    for (rdef.invariants.items) |inv| {
                        self.checkRecordInvariantClause(inv, ridx, fr_buf[0..n], fe_buf[0..n], rl.span);
                    }
                }
                if (rdef.type_params.len > 0 or rdef.constraints.len > 0) {
                    const targs = try self.alloc.alloc(*const Ty, rdef.type_params.len);
                    for (rdef.type_params, 0..) |tp, ti| {
                        targs[ti] = subst.get(tp) orelse try self.allocTy(.{ .type_var = tp });
                    }
                    const brand = self.resolveBrandForConstraints(rdef.constraints, &subst, rl.span);
                    return .{ .ty = try self.allocTy(.{ .applied = .{
                        .kind = .record,
                        .decl_idx = ridx,
                        .args = targs,
                        .brand_inst = brand,
                    } }), .range = null };
                }
                return .{ .ty = try self.allocTy(.{ .record = ridx }), .range = null };
            }
            self.addError(.unknown_type, rl.span, "unknown record type in literal");
            for (rl.fields) |rf_init| {
                if (rf_init.value) |v| _ = try self.checkExpr(v, null);
            }
            return .{ .ty = try self.allocTy(.err), .range = null };
        },
        .tuple => |tp| {
            if (tp.elems.len == 0) return .{ .ty = try self.allocTy(.unit), .range = null };
            const exp_tup: ?[]const *const Ty = if (expected) |exp|
                if (exp.* == .tuple and exp.tuple.len == tp.elems.len) exp.tuple else null
            else
                null;
            const es = try self.alloc.alloc(*const Ty, tp.elems.len);
            for (tp.elems, 0..) |el, i| {
                const el_exp: ?*const Ty = if (exp_tup) |et| et[i] else null;
                const er = try self.checkExpr(el, el_exp);
                if (el_exp) |ee| {
                    try self.checkAssignmentValue(el.getSpan(), ee, er);
                    es[i] = ee;
                } else {
                    es[i] = try self.finalizeInferredType(el.getSpan(), er);
                }
            }
            return .{ .ty = try self.allocTy(.{ .tuple = es }), .range = null };
        },
        .list => |ls| {
            var elem_ty: ?*const Ty = if (expected) |exp| switch (exp.*) {
                .collection => |c| c.elem_ty,
                .vec => |v| v.elem_ty,
                .slice => |s| s.elem,
                else => null,
            } else null;
            for (ls.elems) |el| {
                const er = try self.checkExpr(el, elem_ty);
                if (elem_ty == null) {
                    elem_ty = try self.finalizeInferredType(el.getSpan(), er);
                } else {
                    try self.checkAssignmentValue(el.getSpan(), elem_ty.?, er);
                }
            }
            if (expected) |exp| {
                if (exp.* == .collection or exp.* == .vec) {
                    if (recordOfType(exp)) |ridx| {
                        const cur = self.record_defs.items[ridx].observed_collection_len;
                        self.record_defs.items[ridx].observed_collection_len = if (cur) |c| @max(c, ls.elems.len) else ls.elems.len;
                    }
                    return .{ .ty = exp, .range = null };
                }
                if (exp.* == .slice) {
                    return .{ .ty = exp, .range = null };
                }
            }
            return .{
                .ty = try self.allocTy(.{ .slice = .{
                    .mutable = false,
                    .elem = elem_ty orelse try self.allocTy(.err),
                } }),
                .range = null,
            };
        },
        .block => |*blk| return try self.checkBlock(blk, expected, expected != null),
        .if_expr => |ie| {
            _ = try self.checkExpr(ie.cond, try self.allocTy(.bool));
            const static_cond = self.evalStaticBoolCond(ie.cond);
            forgetKnownVariants(self);
            defer forgetKnownVariants(self);
            const saved_perms = try self.alloc.alloc(BorrowPerm, self.active_views.items.len);
            for (self.active_views.items, 0..) |av, vi| saved_perms[vi] = av.perm;
            const saved_ranges = try self.alloc.alloc(?IntRange, self.scopes.items.len);
            for (self.scopes.items, 0..) |sb, si| saved_ranges[si] = sb.range;
            const MoveState = struct { moved: bool, explicitly_moved: bool };
            const saved_moves: []MoveState = if (ie.else_branch != null)
                try self.alloc.alloc(MoveState, self.scopes.items.len)
            else
                &.{};
            defer self.alloc.free(saved_moves);
            for (saved_moves, self.scopes.items[0..saved_moves.len]) |*move, binding| {
                move.* = .{ .moved = binding.moved, .explicitly_moved = binding.explicitly_moved };
            }
            const saved_field_ranges = try self.alloc.dupe(FieldRangeEntry, self.field_ranges.items);
            defer {
                for (0..saved_ranges.len) |si| {
                    if (si < self.scopes.items.len) self.scopes.items[si].range = saved_ranges[si];
                }
                self.field_ranges.clearRetainingCapacity();
                self.field_ranges.appendSlice(self.alloc, saved_field_ranges) catch {};
            }
            self.branch_depth += 1;
            defer self.branch_depth -= 1;

            var then_res: ExprResult = undefined;
            const guard_mark = self.current_sym_guards.items.len;
            defer self.current_sym_guards.shrinkRetainingCapacity(guard_mark);
            {
                const prev_dead = self.in_dead_branch;
                if (static_cond == false) self.in_dead_branch = true;
                defer self.in_dead_branch = prev_dead;
                try self.pushScope();
                defer self.popScope();
                try self.applyBranchGuard(ie.cond, true);
                try self.current_sym_guards.append(self.alloc, ie.cond);
                then_res = try checkBlockStatements(self, &ie.then_block, expected, true, null, null);
            }
            self.current_sym_guards.shrinkRetainingCapacity(guard_mark);
            for (0..saved_ranges.len) |si| {
                if (si < self.scopes.items.len) self.scopes.items[si].range = saved_ranges[si];
            }
            self.field_ranges.clearRetainingCapacity();
            try self.field_ranges.appendSlice(self.alloc, saved_field_ranges);
            if (ie.else_branch) |eb| {
                forgetKnownVariants(self);
                for (saved_moves, self.scopes.items[0..saved_moves.len]) |*move, *binding| {
                    std.mem.swap(bool, &move.moved, &binding.moved);
                    std.mem.swap(bool, &move.explicitly_moved, &binding.explicitly_moved);
                }
                const then_perms = try self.alloc.alloc(BorrowPerm, saved_perms.len);
                for (0..saved_perms.len) |vi| {
                    then_perms[vi] = self.active_views.items[vi].perm;
                    self.active_views.items[vi].perm = saved_perms[vi];
                }
                const prev_dead = self.in_dead_branch;
                if (static_cond == true) self.in_dead_branch = true;
                defer self.in_dead_branch = prev_dead;
                try self.pushScope();
                defer self.popScope();
                try self.applyBranchGuard(ie.cond, false);
                try self.current_sym_guards.append(self.alloc, try self.invertCondExpr(ie.cond));
                const else_exp = expected orelse if (then_res.ty.* == .fn_ty) then_res.ty else null;
                const else_res = try self.checkExpr(eb, else_exp);
                for (saved_moves, self.scopes.items[0..saved_moves.len]) |move, *binding| {
                    binding.moved = binding.moved or move.moved;
                    binding.explicitly_moved = binding.explicitly_moved or move.explicitly_moved;
                }
                for (0..saved_perms.len) |vi| {
                    if (then_perms[vi] == .active_exclusive) {
                        self.active_views.items[vi].perm = .active_exclusive;
                    }
                }
                const joined_range: ?IntRange = if (then_res.range != null and else_res.range != null)
                    then_res.range.?.join(else_res.range.?)
                else
                    null;
                if (expected == null and joined_range != null and then_res.ty.isInteger() != null and else_res.ty.isInteger() != null) {
                    if (int_range.inferIntegerType(joined_range.?)) |it| {
                        return .{
                            .ty = try self.allocTy(.{ .int_range = .{ .range = joined_range.?, .synthesized = it } }),
                            .range = joined_range,
                        };
                    }
                }
                const joined_ty = (try self.joinLosslessScalarTy(then_res.ty, else_res.ty)) orelse blk: {
                    if (then_res.ty.* != .err and else_res.ty.* != .err) {
                        try self.checkAssignmentValue(ie.span, then_res.ty, else_res);
                    }
                    break :blk then_res.ty;
                };
                return .{
                    .ty = joined_ty,
                    .range = joined_range,
                };
            }
            return then_res;
        },
        .case_expr => |ce| {
            const sub_types = try self.alloc.alloc(*const Ty, ce.subjects.len);
            for (ce.subjects, 0..) |subj, i| {
                const subject = try self.checkExpr(subj, null);
                sub_types[i] = if (hasIntegerPattern(ce.arms, i))
                    (try self.readIntegerOperand(subj, subject)).ty
                else
                    subject.ty;
            }
            const saved_perms = try self.alloc.alloc(BorrowPerm, self.active_views.items.len);
            const joined_perms = try self.alloc.alloc(BorrowPerm, self.active_views.items.len);
            for (self.active_views.items, 0..) |av, vi| {
                saved_perms[vi] = av.perm;
                joined_perms[vi] = av.perm;
            }
            self.branch_depth += 1;
            defer self.branch_depth -= 1;

            var out: ExprResult = .{ .ty = expected orelse try self.allocTy(.unit), .range = null };
            var joined_int_range: ?IntRange = null;
            var all_int_arms = ce.arms.len > 0;
            defer forgetKnownVariants(self);
            for (ce.arms, 0..) |arm, ai| {
                forgetKnownVariants(self);
                for (0..saved_perms.len) |vi| self.active_views.items[vi].perm = saved_perms[vi];
                try self.pushScope();
                defer self.popScope();
                if (arm.alternatives.len > 0) {
                    for (arm.alternatives[0], 0..) |pat, pi| {
                        const st = if (pi < sub_types.len) sub_types[pi] else try self.allocTy(.err);
                        try self.bindPattern(pat, st, st.rangeOf(), false);
                    }
                }
                if (arm.guard) |g| _ = try self.checkExpr(g, try self.allocTy(.bool));
                const arm_expected = expected orelse if (ai > 0 and out.ty.* == .fn_ty) out.ty else null;
                var capture_check: analyzer_mod.CaseCaptureCheck = .{
                    .first_arm_binding = self.scope_marks.items[self.scope_marks.items.len - 1],
                    .parent = self.case_capture_check,
                };
                self.case_capture_check = &capture_check;
                defer self.case_capture_check = capture_check.parent;
                const br = try self.checkExpr(arm.body, arm_expected);
                if (br.ty.* == .fn_ty) {
                    if (capture_check.capture) |capture_span| {
                        self.addError(.affine_capture, capture_span, "case callback cannot capture an arm-local mutable binding or borrow");
                    }
                }
                for (0..saved_perms.len) |vi| {
                    if (self.active_views.items[vi].perm == .active_exclusive) {
                        joined_perms[vi] = .active_exclusive;
                    }
                }
                if (br.ty.isInteger() == null) {
                    all_int_arms = false;
                } else if (br.range orelse br.ty.rangeOf()) |r| {
                    joined_int_range = if (joined_int_range) |jr| jr.join(r) else r;
                } else {
                    all_int_arms = false;
                }
                if (ai == 0) {
                    out = br;
                } else {
                    if (out.ty.* != .err and br.ty.* != .err and (try self.joinLosslessScalarTy(out.ty, br.ty)) == null) {
                        try self.checkAssignmentValue(arm.body.getSpan(), out.ty, br);
                    }
                    out.ty = try self.mergeCaseArmTy(out.ty, br.ty);
                    if (out.range != null and br.range != null) {
                        out.range = out.range.?.join(br.range.?);
                    }
                }
            }
            for (0..joined_perms.len) |vi| self.active_views.items[vi].perm = joined_perms[vi];
            if (expected == null and all_int_arms) {
                if (joined_int_range) |jr| {
                    if (int_range.inferIntegerType(jr)) |it| {
                        out.ty = try self.allocTy(.{ .int_range = .{ .range = jr, .synthesized = it } });
                        out.range = jr;
                    }
                }
            }
            try self.checkCaseExhaustiveness(ce.span, sub_types, ce.arms);
            return out;
        },
        .lambda => |lam| {
            const exp_fn = if (expected) |e| if (e.* == .fn_ty) e.fn_ty else null else null;
            const outer_scope_end = self.scopes.items.len;
            var free_refs: std.ArrayList(FreeVarRef) = .empty;
            try self.collectFreeRefsBlock(&lam.body, &free_refs);

            var affine_captures: std.ArrayList(struct { index: usize, span: ast.Span }) = .empty;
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
                            if (ob.mutable or ob.ty.* == .view or ob.ty.* == .slice or ob.ty.* == .path_borrow) {
                                var current_check = self.case_capture_check;
                                while (current_check) |capture_check| : (current_check = capture_check.parent) {
                                    if (si >= capture_check.first_arm_binding and capture_check.capture == null) {
                                        capture_check.capture = fref.span;
                                    }
                                }
                            }
                            if (!ob.ty.isCopyable()) {
                                if (ob.moved) {
                                    self.addError(.use_after_move, fref.span, "use of moved affine resource in closure capture");
                                }
                                try affine_captures.append(self.alloc, .{ .index = si, .span = fref.span });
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
                const pname = p.name.slice(self.source);
                for (lam.params[0..pi]) |prev_p| {
                    if (std.mem.eql(u8, prev_p.name.slice(self.source), pname)) {
                        self.addError(.duplicate_decl, p.span, "duplicate lambda parameter name");
                        break;
                    }
                }
                const pty = if (p.ty) |t|
                    try self.resolveType(t)
                else if (exp_fn != null and pi < exp_fn.?.params.len and !containsUnresolvedTypeVar(exp_fn.?.params[pi], &.empty))
                    exp_fn.?.params[pi]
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
            const ret_exp: ?*const Ty = if (lam.ret) |rt|
                try self.resolveType(rt)
            else if (exp_fn != null and !containsUnresolvedTypeVar(exp_fn.?.ret, &.empty))
                exp_fn.?.ret
            else
                null;
            const saved_lam_dec = self.current_fn_decreases;
            self.current_fn_decreases = null;
            defer self.current_fn_decreases = saved_lam_dec;
            forgetKnownVariants(self);
            const body_res = try self.checkBlock(&lam.body, ret_exp, ret_exp != null);
            forgetKnownVariants(self);
            if (ret_exp) |re| {
                if (re.* != .unit or lam.body.tail != null) {
                    try self.checkAssignmentValue(lam.body.span, re, body_res);
                }
            }
            var ret = ret_exp orelse try self.finalizeInferredType(lam.body.span, body_res);
            if (ret.* == .int_range) {
                const inferred = ret.int_range;
                if (inferred.range.containsRange(IntRange.ofType(inferred.synthesized))) {
                    ret = try self.allocTy(.{ .int = inferred.synthesized });
                }
            }

            var is_once = lam.is_once;
            var captures = seen_outer.keyIterator();
            while (captures.next()) |index| {
                if (self.scopes.items[index.*].explicitly_moved) {
                    is_once = true;
                    break;
                }
            }
            for (affine_captures.items) |capture| {
                const binding = &self.scopes.items[capture.index];
                if (is_once) {
                    binding.moved = true;
                } else if (!(self.in_scoped_callback_arg and
                    (binding.ty.* == .view or binding.ty.* == .slice or binding.ty.* == .path_borrow or
                        binding.ty.* == .collection or binding.ty.* == .vec)))
                {
                    self.addError(.affine_capture, capture.span, "reusable 'fn' closure cannot capture affine resource; use 'once fn'");
                }
            }

            return .{ .ty = try self.allocTy(.{ .fn_ty = .{ .params = ps, .ret = ret, .is_once = is_once } }), .range = null };
        },
        .view_expr => |vw| {
            const prev_sup = self.suppress_index_access;
            if (vw.target.* == .index) self.suppress_index_access = true;
            const target_res = try self.checkExpr(vw.target, null);
            self.suppress_index_access = prev_sup;

            const mode = vw.mode orelse .shared;
            const is_scalar_field_view = vw.target.* == .field and
                (target_res.ty.isInteger() != null or target_res.ty.* == .bool or
                    target_res.ty.* == .f32 or target_res.ty.* == .f64);
            const is_fixed_collection_view = vw.target.* == .index and
                self.knownCollectionLength(vw.target.index.target) != null;
            const init_perm: BorrowPerm = if (mode == .shared)
                .shared
            else if (is_scalar_field_view or is_fixed_collection_view)
                .active_exclusive
            else
                .reserved;

            const target_resolved = if (vw.target.* == .index)
                self.resolveAccessRoot(vw.target.index.target)
            else
                self.resolveAccessRoot(vw.target);
            const root_name = target_resolved.root_name orelse "";
            if (mode == .exclusive and root_name.len > 0) {
                if (self.lookupVar(root_name)) |binding| binding.known_variant = null;
                self.invalidateRootFieldRanges(root_name);
            }

            var field_idx: ?usize = target_resolved.view_field_idx;
            var idx_key: ?AccessIndex = target_resolved.view_index_key;
            if (vw.target.* == .index and idx_key == null) {
                idx_key = self.extractAccessIndex(vw.target.index.idx);
            }

            const ridx: ?usize = if (target_res.ty.* == .slice or target_res.ty.* == .collection or
                (target_res.ty.* == .view and (target_res.ty.view.target.* == .slice or target_res.ty.view.target.* == .collection)))
                null
            else if (vw.target.* == .field) blk_fld: {
                if (self.expr_types.get(vw.target.field.target)) |ft| {
                    if (recordOfType(ft)) |ri| {
                        field_idx = self.findRecordField(ri, vw.target.field.name.slice(self.source));
                        if (field_idx) |fi| {
                            if (fi < self.record_defs.items[ri].address_taken_fields.len) {
                                self.record_defs.items[ri].address_taken_fields[fi] = true;
                            }
                        }
                        if (vw.target.field.target.* == .index and idx_key == null) {
                            idx_key = self.extractAccessIndex(vw.target.field.target.index.idx);
                        }
                        break :blk_fld ri;
                    }
                }
                break :blk_fld recordOfType(target_res.ty) orelse target_resolved.view_record_idx;
            } else recordOfType(target_res.ty) orelse target_resolved.view_record_idx;

            if (self.extractRootIdent(vw.target)) |raw_rn| {
                self.checkAuthorizedPathAccess(raw_rn, field_idx, false, mode == .exclusive, vw.span);
            }

            // Hierarchical view reborrowing: validate parent view mode & suspend parent.
            const parent_view_id = target_resolved.through_view_id;
            if (self.hasAlternativeViewFootprint(parent_view_id) and
                (vw.target.* != .ident or target_res.ty.* != .view or target_res.ty.view.target.isInteger() == null))
            {
                self.addError(.borrow_conflict, vw.span, "cannot project an ambiguous returned view");
                return .{ .ty = try self.allocTy(.err), .range = null };
            }
            var root_decl_start: ?usize = if (self.lookupVar(root_name)) |owner| owner.decl_span.start else null;
            if (parent_view_id) |pvid| {
                for (self.active_views.items) |pav| {
                    if (pav.id == pvid) {
                        root_decl_start = pav.root_decl_start orelse root_decl_start;
                        if (pav.frozen_by != null) {
                            self.addError(.borrow_conflict, vw.span, "cannot reborrow from an already suspended parent view");
                        }
                        if (mode == .exclusive and (pav.perm == .shared or pav.perm == .frozen)) {
                            self.addError(.borrow_conflict, vw.span, "cannot reborrow an exclusive view from a shared parent view");
                        }
                        break;
                    }
                }
            }

            // Detect conflict with currently active views using the 4-state permission lattice + AffineIndex disjointness.
            for (self.active_views.items) |av| {
                if (!av.active or (av.is_sentinel and av.perm != .shared)) continue;
                if (self.isViewAncestor(av.id, parent_view_id)) continue;
                if (std.mem.eql(u8, av.root_name, root_name) and root_name.len > 0) {
                    if (av.index_key != null and idx_key != null) {
                        if (self.accessIndicesDisjoint(av.index_key.?, idx_key.?, true)) continue;
                    }
                    const overlaps = fieldsMayOverlap(av.field_idx, field_idx);
                    if (overlaps and !BorrowPerm.compatible(init_perm, av.perm)) {
                        self.addError(.borrow_conflict, vw.span, "scoped view conflicts with active exclusive or reserved view on the same path");
                    } else if (!overlaps and (mode == .exclusive or av.perm == .reserved or av.perm == .active_exclusive) and ridx != null and av.field_idx != null and field_idx != null) {
                        try self.addConflictEdge(ridx.?, av.field_idx.?, field_idx.?);
                    }
                }
            }

            try self.pushScope();
            defer self.popScope();

            const vid = self.next_view_id;
            self.next_view_id += 1;

            var early_rel_idx: ?usize = null;
            var is_sentinel = false;
            var bname_opt: ?[]const u8 = null;
            if (vw.binding) |bspan| {
                const bn = bspan.slice(self.source);
                bname_opt = bn;
                if (self.lookupVar(bn)) |previous| {
                    if (previous.view_id != null) {
                        self.addError(.duplicate_decl, bspan, "cannot shadow a scoped view binding");
                    }
                }
                if (self.blockMentionsIdent(&vw.body, bn)) {
                    early_rel_idx = self.lastUseStmtInBlock(&vw.body, bn);
                } else {
                    is_sentinel = init_perm == .reserved or init_perm == .shared;
                }
            }

            const in_trace = (self.branch_depth == 0 and ridx != null and idx_key == null and self.current_perm_trace != null);
            if (parent_view_id) |pvid| {
                for (self.active_views.items) |*pav| {
                    if (pav.id == pvid and pav.active) {
                        pav.frozen_by = vid;
                        if (pav.in_trace and self.current_perm_trace != null) {
                            try self.current_perm_trace.?.append(self.alloc, .{ .freeze = .{ .view_id = pvid } });
                        }
                        break;
                    }
                }
            }
            if (in_trace) {
                try self.current_perm_trace.?.append(self.alloc, .{ .reserve = .{
                    .view_id = vid,
                    .root_name = root_name,
                    .record_idx = ridx.?,
                    .field_idx = field_idx,
                    .perm = init_perm,
                } });
            }

            try self.active_views.append(self.alloc, .{
                .id = vid,
                .binding_name = bname_opt,
                .root_name = root_name,
                .root_decl_start = root_decl_start,
                .record_idx = ridx,
                .field_idx = field_idx,
                .index_key = idx_key,
                .perm = init_perm,
                .active = true,
                .is_sentinel = is_sentinel,
                .in_trace = in_trace,
                .parent_view_id = parent_view_id,
                .returned_group = if (self.hasAlternativeViewFootprint(parent_view_id)) vid else null,
            });

            if (parent_view_id) |parent| {
                try self.reborrowAlternativeFootprints(parent, vid, bname_opt, mode, vw.span);
            }

            if (bname_opt) |bn| {
                const bspan = vw.binding.?;
                var target_is_caller_rooted = false;
                var caller_param_idx: ?usize = null;
                if (self.extractRootIdent(vw.target)) |rn| {
                    if (self.lookupVar(rn)) |src_vb| {
                        if (src_vb.view_is_caller_rooted or (src_vb.is_param and (src_vb.ty.* == .path_borrow or src_vb.ty.* == .view or src_vb.ty.* == .slice or src_vb.ty.* == .collection))) {
                            target_is_caller_rooted = true;
                            caller_param_idx = src_vb.param_index;
                        }
                    }
                }
                const elem_target_ty = if (target_res.ty.* == .view) target_res.ty.view.target else target_res.ty;
                const known_extent = self.knownCollectionLength(vw.target);
                const view_ty = try self.allocTy(.{ .view = .{
                    .mode = mode,
                    .target = elem_target_ty,
                    .target_record = ridx,
                } });
                try self.scopes.append(self.alloc, .{
                    .name = bn,
                    .ty = view_ty,
                    .range = null,
                    .mutable = mode == .exclusive,
                    .moved = false,
                    .authorized_paths = null,
                    .decl_span = bspan,
                    .param_index = caller_param_idx,
                    .view_id = vid,
                    .view_root = if (root_name.len > 0) root_name else null,
                    .view_record_idx = ridx,
                    .view_field_idx = field_idx,
                    .view_index_key = idx_key,
                    .view_is_caller_rooted = target_is_caller_rooted,
                    .known_collection_len = known_extent,
                });
            }

            return try self.checkBlockWithViewRelease(&vw.body, expected, false, vid, early_rel_idx);
        },
        .fork_expr => |fk| {
            // Collect footprints independently for every concurrent branch.
            const branch_lists = try self.alloc.alloc(std.ArrayList(AccessRecord), fk.branches.len);
            const prev_acc = self.current_accesses;
            const prev_fork_start = self.active_fork_start;
            defer {
                self.current_accesses = prev_acc;
                self.active_fork_start = prev_fork_start;
            }

            defer forgetKnownVariants(self);
            for (fk.branches, 0..) |*br, bi| {
                forgetKnownVariants(self);
                branch_lists[bi] = .empty;
                self.current_accesses = &branch_lists[bi];
                self.active_fork_start = fk.span.start;
                _ = try self.checkBlock(br, null, false);
            }
            self.active_fork_start = prev_fork_start;

            // Pairwise disjointness check (ScopedForkJoin.lean + AffineIndex.lean).
            var had_race = false;
            var i: usize = 0;
            while (i < branch_lists.len) : (i += 1) {
                var j: usize = i + 1;
                while (j < branch_lists.len) : (j += 1) {
                    for (branch_lists[i].items) |a| {
                        for (branch_lists[j].items) |b| {
                            if (!std.mem.eql(u8, a.root_name, b.root_name)) continue;
                            if (!a.is_write and !b.is_write) continue; // Read-read safe!
                            if (a.index_key != null and b.index_key != null) {
                                if (self.accessIndicesDisjoint(a.index_key.?, b.index_key.?, true)) continue;
                            }
                            const same_field = fieldsMayOverlap(a.field_idx, b.field_idx);
                            if (same_field) {
                                had_race = true;
                                self.addError(.fork_data_race, b.span, "fork/join data race: concurrent branches share conflicting read/write or write/write access");
                            } else if (a.record_idx != null and a.field_idx != null and b.field_idx != null) {
                                // Distinct sibling fields written concurrently forbid same-byte packing!
                                try self.addConflictEdge(a.record_idx.?, a.field_idx.?, b.field_idx.?);
                            }
                        }
                    }
                }
            }

            if (!had_race) {
                if (self.current_fork_certs) |fc_list| {
                    var idx_keys: std.ArrayList(AccessIndex) = .empty;
                    const tasks = try self.alloc.alloc(ForkTaskEmit, branch_lists.len);
                    for (branch_lists, 0..) |bl, bi| {
                        const task_acc = try self.alloc.alloc(ForkAccessEmit, bl.items.len);
                        for (bl.items, 0..) |acc, ai| {
                            var idx_slot: usize = 0;
                            if (acc.index_key) |ik| {
                                var found: ?usize = null;
                                for (idx_keys.items, 0..) |prev_ik, ki| {
                                    if (accessIndexEql(prev_ik, ik)) {
                                        found = ki + 1;
                                        break;
                                    }
                                }
                                if (found) |fslot| {
                                    idx_slot = fslot;
                                } else {
                                    try idx_keys.append(self.alloc, ik);
                                    idx_slot = idx_keys.items.len;
                                }
                            }
                            task_acc[ai] = .{
                                .root_name = acc.root_name,
                                .record_idx = acc.record_idx,
                                .field_idx = acc.field_idx,
                                .index_slot = idx_slot,
                                .is_write = acc.is_write,
                            };
                        }
                        tasks[bi] = .{ .accesses = task_acc };
                    }
                    try fc_list.append(self.alloc, .{ .tasks = tasks });
                }
            }

            // Propagate combined accesses to enclosing function effect list.
            if (prev_acc) |outer| {
                for (branch_lists) |bl| {
                    for (bl.items) |acc| try outer.append(self.alloc, acc);
                }
            }

            return .{ .ty = try self.allocTy(.unit), .range = null };
        },
        .using_expr => |ue| {
            const pushed = try self.pushUsingInstances(ue.span, ue.instances);
            defer if (pushed) {
                _ = self.active_using_stack.pop();
            };
            return try self.checkExpr(ue.target, expected);
        },
        .todo_expr => |td| {
            if (td.message) |m| _ = try self.checkExpr(m, try self.allocTy(.string));
            return .{ .ty = expected orelse try self.allocTy(.err), .range = null };
        },
        .panic_expr => |pn| {
            if (pn.message) |m| _ = try self.checkExpr(m, try self.allocTy(.string));
            return .{ .ty = expected orelse try self.allocTy(.err), .range = null };
        },
        .err => return .{ .ty = try self.allocTy(.err), .range = null },
    }
}


pub fn resolveVisibleRecordIndex(self: *Analyzer, local_name: []const u8, err_span: ast.Span) ?usize {
    if (self.findRecordInModule(self.current_module_id, local_name)) |ri| return ri;
    if (self.memberImportTarget(self.current_module_id, local_name)) |target_mod| {
        if (self.findRecordInModule(target_mod, local_name)) |ri| {
            if (!self.record_defs.items[ri].is_pub and target_mod != self.current_module_id) {
                self.addError(.visibility_error, err_span, "cannot access private record from imported module");
            }
            return ri;
        }
    }
    if (self.resolveImportedModule(self.current_module_id, local_name)) |target_mod| {
        if (self.findRecordInModule(target_mod, local_name)) |ri| return ri;
    }
    if (self.module_slices.len == 0) return self.findRecordIndex(local_name);
    return null;
}


pub fn resolveVisibleADTIndex(self: *Analyzer, local_name: []const u8, err_span: ast.Span) ?usize {
    if (self.findADTInModule(self.current_module_id, local_name)) |ai| return ai;
    if (self.memberImportTarget(self.current_module_id, local_name)) |target_mod| {
        if (self.findADTInModule(target_mod, local_name)) |ai| {
            if (!self.adt_defs.items[ai].is_pub and target_mod != self.current_module_id) {
                self.addError(.visibility_error, err_span, "cannot access private ADT from imported module");
            }
            return ai;
        }
    }
    if (self.module_slices.len == 0) return self.findADTIndex(local_name);
    return null;
}


pub fn mergeCaseArmTy(self: *Analyzer, acc: *const Ty, nxt: *const Ty) std.mem.Allocator.Error!*const Ty {
    if (acc.* == .err) return nxt;
    if (acc.* == .option and nxt.* == .option) {
        if (acc.option.* == .err and nxt.option.* != .err) return nxt;
    }
    if (acc.* == .result and nxt.* == .result) {
        const ok_ty = if (acc.result.ok.* == .err) nxt.result.ok else acc.result.ok;
        const err_ty = if (acc.result.err.* == .err) nxt.result.err else acc.result.err;
        return try self.allocTy(.{ .result = .{ .ok = ok_ty, .err = err_ty } });
    }
    return acc;
}

pub const CaseIntInterval = struct {
    lo: i128,
    hi: i128,
};


pub fn patIsCatchAll(pat: *const ast.Pattern) bool {
    return switch (pat.*) {
        .wildcard, .ident => true,
        .alias => |al| patIsCatchAll(al.inner),
        .or_pat => |op| blk: {
            for (op.alternatives) |alt| {
                if (patIsCatchAll(alt)) break :blk true;
            }
            break :blk false;
        },
        .tuple => |tp| blk: {
            for (tp.elems) |el| {
                if (!patIsCatchAll(el)) break :blk false;
            }
            break :blk true;
        },
        else => false,
    };
}


pub fn flattenPat(self: *Analyzer, pat: *const ast.Pattern, out: *std.ArrayList(*const ast.Pattern)) std.mem.Allocator.Error!void {
    switch (pat.*) {
        .alias => |al| try self.flattenPat(al.inner, out),
        .or_pat => |op| {
            for (op.alternatives) |alt| {
                try self.flattenPat(alt, out);
            }
        },
        else => try out.append(self.alloc, pat),
    }
}


pub fn evalPatInt(source: [:0]const u8, pat: *const ast.Pattern) ?i128 {
    if (pat.* != .literal) return null;
    const lit = pat.literal;
    if (lit.tok.tag != .int_literal) return null;
    const parsed = int_range.parseIntLiteral(lit.tok.loc.slice(source)) orelse return null;
    if (!lit.negative) {
        if (parsed.value > @as(u128, @intCast(std.math.maxInt(i128)))) return null;
        return @intCast(parsed.value);
    }
    if (parsed.value == @as(u128, 1) << 127) return std.math.minInt(i128);
    if (parsed.value > @as(u128, @intCast(std.math.maxInt(i128)))) return null;
    return -@as(i128, @intCast(parsed.value));
}


pub fn checkCaseExhaustiveness(
    self: *Analyzer,
    span: ast.Span,
    sub_types: []const *const Ty,
    arms: []const ast.CaseArm,
) std.mem.Allocator.Error!void {
    if (sub_types.len == 0) return;

    if (sub_types.len > 1) {
        var has_catch_all = false;
        for (arms) |arm| {
            if (arm.guard != null) continue;
            for (arm.alternatives) |row| {
                var row_all = row.len == sub_types.len;
                if (row_all) {
                    for (row) |p| {
                        if (!patIsCatchAll(p)) {
                            row_all = false;
                            break;
                        }
                    }
                }
                if (row_all) {
                    has_catch_all = true;
                    break;
                }
            }
            if (has_catch_all) break;
        }
        if (!has_catch_all) {
            self.addError(.non_exhaustive_match, span, "non-exhaustive multi-subject case expression: add a wildcard '_' arm");
        }
        return;
    }

    const st = sub_types[0];
    if (st.* == .err) return;

    var flat_pats: std.ArrayList(*const ast.Pattern) = .empty;
    for (arms) |arm| {
        if (arm.guard != null) continue;
        for (arm.alternatives) |row| {
            if (row.len == 0) continue;
            if (patIsCatchAll(row[0])) return;
            try self.flattenPat(row[0], &flat_pats);
        }
    }
    for (flat_pats.items) |fp| {
        if (patIsCatchAll(fp)) return;
    }

    switch (st.*) {
        .bool => {
            var seen_true = false;
            var seen_false = false;
            for (flat_pats.items) |fp| {
                if (fp.* == .literal) {
                    if (fp.literal.tok.tag == .kw_true) seen_true = true;
                    if (fp.literal.tok.tag == .kw_false) seen_false = true;
                }
            }
            if (!seen_true or !seen_false) {
                const missing: []const u8 = if (!seen_true and !seen_false)
                    "true, false"
                else if (!seen_true)
                    "true"
                else
                    "false";
                const msg = try std.fmt.allocPrint(self.alloc, "non-exhaustive case on bool: missing pattern(s): {s}", .{missing});
                self.addError(.non_exhaustive_match, span, msg);
            }
        },
        .option => {
            var seen_some = false;
            var seen_none = false;
            for (flat_pats.items) |fp| {
                if (fp.* == .constructor) {
                    const c = fp.constructor;
                    const vn = if (c.path.len > 0) c.path[c.path.len - 1].slice(self.source) else "";
                    if (std.mem.eql(u8, vn, "None")) {
                        seen_none = true;
                    } else if (std.mem.eql(u8, vn, "Some")) {
                        if (c.args.len == 0 or patIsCatchAll(c.args[0].pattern)) {
                            seen_some = true;
                        }
                    }
                }
            }
            if (!seen_some or !seen_none) {
                const missing: []const u8 = if (!seen_some and !seen_none)
                    "Some(_), None"
                else if (!seen_some)
                    "Some(_)"
                else
                    "None";
                const msg = try std.fmt.allocPrint(self.alloc, "non-exhaustive case on Option: missing pattern(s): {s}", .{missing});
                self.addError(.non_exhaustive_match, span, msg);
            }
        },
        .result => {
            var seen_ok = false;
            var seen_err = false;
            for (flat_pats.items) |fp| {
                if (fp.* == .constructor) {
                    const c = fp.constructor;
                    const vn = if (c.path.len > 0) c.path[c.path.len - 1].slice(self.source) else "";
                    if (std.mem.eql(u8, vn, "Ok")) {
                        if (c.args.len == 0 or patIsCatchAll(c.args[0].pattern)) seen_ok = true;
                    } else if (std.mem.eql(u8, vn, "Err")) {
                        if (c.args.len == 0 or patIsCatchAll(c.args[0].pattern)) seen_err = true;
                    }
                }
            }
            if (!seen_ok or !seen_err) {
                const missing: []const u8 = if (!seen_ok and !seen_err)
                    "Ok(_), Err(_)"
                else if (!seen_ok)
                    "Ok(_)"
                else
                    "Err(_)";
                const msg = try std.fmt.allocPrint(self.alloc, "non-exhaustive case on Result: missing pattern(s): {s}", .{missing});
                self.addError(.non_exhaustive_match, span, msg);
            }
        },
        .adt, .applied => {
            const aidx_opt: ?usize = switch (st.*) {
                .adt => |aidx| aidx,
                .applied => |ap| if (ap.kind == .adt) ap.decl_idx else null,
                else => null,
            };
            if (aidx_opt) |aidx| {
                const adt_def = self.adt_defs.items[aidx];
                const covered = try self.alloc.alloc(bool, adt_def.variants.len);
                @memset(covered, false);
                for (flat_pats.items) |fp| {
                    if (fp.* == .constructor) {
                        const c = fp.constructor;
                        const vn = if (c.path.len > 0) c.path[c.path.len - 1].slice(self.source) else "";
                        var args_ok = true;
                        for (c.args) |pa| {
                            if (!patIsCatchAll(pa.pattern)) {
                                args_ok = false;
                                break;
                            }
                        }
                        if (args_ok) {
                            for (adt_def.variants, 0..) |v, vi| {
                                if (std.mem.eql(u8, v.name, vn)) covered[vi] = true;
                            }
                        }
                    }
                }
                var missing_buf: std.ArrayList(u8) = .empty;
                for (adt_def.variants, 0..) |v, vi| {
                    if (!covered[vi]) {
                        if (missing_buf.items.len > 0) try missing_buf.appendSlice(self.alloc, ", ");
                        try missing_buf.appendSlice(self.alloc, v.name);
                    }
                }
                if (missing_buf.items.len > 0) {
                    const msg = try std.fmt.allocPrint(self.alloc, "non-exhaustive case on {s}: missing variant(s): {s}", .{ adt_def.local_name, missing_buf.items });
                    self.addError(.non_exhaustive_match, span, msg);
                }
            } else {
                self.addError(.non_exhaustive_match, span, "non-exhaustive case expression: add a wildcard '_' arm");
            }
        },
        .int, .int_range => {
            const dom_opt = st.rangeOf();
            if (dom_opt != null and dom_opt.? == .bounded) {
                const dom = dom_opt.?.bounded;
                var intervals: std.ArrayList(CaseIntInterval) = .empty;
                for (flat_pats.items) |fp| {
                    switch (fp.*) {
                        .literal => {
                            if (evalPatInt(self.source, fp)) |v| {
                                try intervals.append(self.alloc, .{ .lo = v, .hi = v });
                            }
                        },
                        .range => |rg| {
                            const lo_v = evalPatInt(self.source, rg.lo) orelse continue;
                            const raw_hi = evalPatInt(self.source, rg.hi) orelse continue;
                            const hi_v = if (rg.inclusive)
                                raw_hi
                            else if (raw_hi > std.math.minInt(i128))
                                raw_hi - 1
                            else
                                continue;
                            if (lo_v <= hi_v) {
                                try intervals.append(self.alloc, .{ .lo = lo_v, .hi = hi_v });
                            }
                        },
                        else => {},
                    }
                }
                std.mem.sort(CaseIntInterval, intervals.items, {}, struct {
                    fn lessThan(_: void, a: CaseIntInterval, b: CaseIntInterval) bool {
                        if (a.lo != b.lo) return a.lo < b.lo;
                        return a.hi < b.hi;
                    }
                }.lessThan);
                var cur: i128 = dom.lo;
                var all_covered = false;
                for (intervals.items) |iv| {
                    if (iv.hi < cur) continue;
                    if (iv.lo > cur) break;
                    if (iv.hi >= dom.hi) {
                        all_covered = true;
                        break;
                    }
                    cur = iv.hi + 1;
                }
                if (!all_covered) {
                    const msg = try std.fmt.allocPrint(self.alloc, "non-exhaustive case on integer range {d}..={d}: missing value {d}", .{ dom.lo, dom.hi, cur });
                    self.addError(.non_exhaustive_match, span, msg);
                }
            } else {
                self.addError(.non_exhaustive_match, span, "non-exhaustive case on integer type: add a wildcard '_' arm");
            }
        },
        else => {
            self.addError(.non_exhaustive_match, span, "non-exhaustive case expression: add a wildcard '_' arm");
        },
    }
}


pub fn lookupConstructorVariant(self: *const Analyzer, path: []const ast.Span, expected_ty: *const Ty) ?VariantInfo {
    if (path.len == 0) return null;
    const vname = path[path.len - 1].slice(self.source);
    if (path.len >= 3) {
        const mod_alias = path[0].slice(self.source);
        const adt_name = path[path.len - 2].slice(self.source);
        if (self.resolveImportedModule(self.current_module_id, mod_alias)) |target_mod| {
            if (self.findADTInModule(target_mod, adt_name)) |aidx| {
                for (self.adt_defs.items[aidx].variants) |v| {
                    if (std.mem.eql(u8, v.name, vname)) return v;
                }
            }
        }
    }
    if (path.len >= 2) {
        const qname = path[path.len - 2].slice(self.source);
        if (self.resolveImportedModule(self.current_module_id, qname)) |target_mod| {
            for (self.adt_defs.items) |adt_def| {
                if (adt_def.module_id != target_mod) continue;
                for (adt_def.variants) |v| {
                    if (std.mem.eql(u8, v.name, vname)) return v;
                }
            }
        }
        if (self.findADTInModule(self.current_module_id, qname)) |aidx| {
            for (self.adt_defs.items[aidx].variants) |v| {
                if (std.mem.eql(u8, v.name, vname)) return v;
            }
        }
        if (self.findADTIndex(qname)) |aidx| {
            for (self.adt_defs.items[aidx].variants) |v| {
                if (std.mem.eql(u8, v.name, vname)) return v;
            }
        }
    }
    const exp_adt_idx: ?usize = switch (expected_ty.*) {
        .adt => |aidx| aidx,
        .applied => |ap| if (ap.kind == .adt) ap.decl_idx else null,
        else => null,
    };
    if (exp_adt_idx) |aidx| {
        for (self.adt_defs.items[aidx].variants) |v| {
            if (std.mem.eql(u8, v.name, vname)) return v;
        }
    }
    for (self.adt_defs.items) |adt_def| {
        if (self.module_slices.len > 0 and adt_def.module_id != self.current_module_id) {
            if (!adt_def.is_pub) continue;
        }
        for (adt_def.variants) |v| {
            if (std.mem.eql(u8, v.name, vname)) return v;
        }
    }
    return null;
}


pub fn builtinPrintKind(self: *const Analyzer, callee: *const ast.Expr) bool {
    const name: []const u8 = switch (callee.*) {
        .ident => |sp| sp.slice(self.source),
        .field => |fld| blk: {
            if (fld.target.* == .ident and std.mem.eql(u8, fld.target.ident.slice(self.source), "io")) {
                break :blk fld.name.slice(self.source);
            }
            return false;
        },
        else => return false,
    };
    return std.mem.eql(u8, name, "println") or
        std.mem.eql(u8, name, "print") or
        std.mem.eql(u8, name, "eprintln") or
        std.mem.eql(u8, name, "eprint");
}


pub fn lookupADTVariantType(self: *Analyzer, variant_name: []const u8) ?*const Ty {
    for (self.adt_defs.items, 0..) |adt_def, aidx| {
        if (adt_def.module_id != self.current_module_id) continue;
        for (adt_def.variants) |v| {
            if (std.mem.eql(u8, v.name, variant_name)) {
                return self.allocTy(.{ .adt = aidx }) catch null;
            }
        }
    }
    if (self.memberImportTarget(self.current_module_id, variant_name)) |target_mod| {
        for (self.adt_defs.items, 0..) |adt_def, aidx| {
            if (adt_def.module_id != target_mod) continue;
            for (adt_def.variants) |v| {
                if (std.mem.eql(u8, v.name, variant_name)) {
                    return self.allocTy(.{ .adt = aidx }) catch null;
                }
            }
        }
    }
    if (self.module_slices.len == 0) {
        for (self.adt_defs.items, 0..) |adt_def, aidx| {
            for (adt_def.variants) |v| {
                if (std.mem.eql(u8, v.name, variant_name)) {
                    return self.allocTy(.{ .adt = aidx }) catch null;
                }
            }
        }
    }
    return null;
}

pub const FreeVarRef = struct {
    name: []const u8,
    span: ast.Span,
};


pub fn isInLocals(locals: []const []const u8, name: []const u8) bool {
    for (locals) |l| if (std.mem.eql(u8, l, name)) return true;
    return false;
}


pub fn collectPatNames(self: *const Analyzer, pat: *const ast.Pattern, locals: *std.ArrayList([]const u8)) std.mem.Allocator.Error!void {
    switch (pat.*) {
        .ident => |id| try locals.append(self.alloc, id.name.slice(self.source)),
        .tuple => |tp| for (tp.elems) |el| try self.collectPatNames(el, locals),
        .constructor => |c| for (c.args) |a| try self.collectPatNames(a.pattern, locals),
        .alias => |al| {
            try self.collectPatNames(al.inner, locals);
            try locals.append(self.alloc, al.name.slice(self.source));
        },
        .list => |lp| {
            for (lp.elems) |el| try self.collectPatNames(el, locals);
            if (lp.rest) |rsp| try locals.append(self.alloc, rsp.slice(self.source));
        },
        .or_pat => |op| if (op.alternatives.len > 0) try self.collectPatNames(op.alternatives[0], locals),
        else => {},
    }
}


pub fn collectFreeRefsBlock(self: *const Analyzer, blk: *const ast.Block, out: *std.ArrayList(FreeVarRef)) std.mem.Allocator.Error!void {
    var locals: std.ArrayList([]const u8) = .empty;
    try self.collectFreeRefsBlockScoped(blk, &locals, out);
}


pub fn collectFreeRefsBlockScoped(
    self: *const Analyzer,
    blk: *const ast.Block,
    locals: *std.ArrayList([]const u8),
    out: *std.ArrayList(FreeVarRef),
) std.mem.Allocator.Error!void {
    const lmark = locals.items.len;
    defer locals.shrinkRetainingCapacity(lmark);
    for (blk.stmts) |*st| {
        switch (st.*) {
            .proof_stmt => {},
            .let_stmt => |ls| {
                try self.collectFreeRefsExprScoped(ls.value, locals, out);
                try self.collectPatNames(ls.pattern, locals);
            },
            .use_stmt => |us| {
                try self.collectFreeRefsExprScoped(us.expr, locals, out);
                for (us.patterns) |p| try self.collectPatNames(p, locals);
            },
            .assign_stmt => |asg| {
                try self.collectFreeRefsExprScoped(asg.target, locals, out);
                try self.collectFreeRefsExprScoped(asg.value, locals, out);
            },
            .return_stmt => |rs| if (rs.value) |v| try self.collectFreeRefsExprScoped(v, locals, out),
            .while_stmt => |ws| {
                try self.collectFreeRefsExprScoped(ws.cond, locals, out);
                try self.collectFreeRefsBlockScoped(&ws.body, locals, out);
            },
            .for_stmt => |fs| {
                try self.collectFreeRefsExprScoped(fs.iter, locals, out);
                const fmark = locals.items.len;
                defer locals.shrinkRetainingCapacity(fmark);
                try self.collectPatNames(fs.pattern, locals);
                try self.collectFreeRefsBlockScoped(&fs.body, locals, out);
            },
            .expr_stmt => |es| try self.collectFreeRefsExprScoped(es.expr, locals, out),
        }
    }
    if (blk.tail) |t| try self.collectFreeRefsExprScoped(t, locals, out);
}


pub fn collectFreeRefsExprScoped(
    self: *const Analyzer,
    expr: *const ast.Expr,
    locals: *std.ArrayList([]const u8),
    out: *std.ArrayList(FreeVarRef),
) std.mem.Allocator.Error!void {
    switch (expr.*) {
        .ident => |sp| {
            const name = sp.slice(self.source);
            if (!isInLocals(locals.items, name)) {
                try out.append(self.alloc, .{ .name = name, .span = sp });
            }
        },
        .unary => |u| try self.collectFreeRefsExprScoped(u.operand, locals, out),
        .binary => |b| {
            try self.collectFreeRefsExprScoped(b.left, locals, out);
            try self.collectFreeRefsExprScoped(b.right, locals, out);
        },
        .cast => |c| try self.collectFreeRefsExprScoped(c.expr, locals, out),
        .call => |c| {
            try self.collectFreeRefsExprScoped(c.callee, locals, out);
            for (c.args) |a| try self.collectFreeRefsExprScoped(a.value, locals, out);
        },
        .field => |fld| try self.collectFreeRefsExprScoped(fld.target, locals, out),
        .index => |ix| {
            try self.collectFreeRefsExprScoped(ix.target, locals, out);
            try self.collectFreeRefsExprScoped(ix.idx, locals, out);
        },
        .try_op => |t| try self.collectFreeRefsExprScoped(t.operand, locals, out),
        .record_lit => |rl| {
            for (rl.fields) |rf| {
                if (rf.value) |v| {
                    try self.collectFreeRefsExprScoped(v, locals, out);
                } else {
                    const name = rf.name.slice(self.source);
                    if (!isInLocals(locals.items, name)) {
                        try out.append(self.alloc, .{ .name = name, .span = rf.name });
                    }
                }
            }
        },
        .tuple => |tp| for (tp.elems) |el| try self.collectFreeRefsExprScoped(el, locals, out),
        .list => |ls| for (ls.elems) |el| try self.collectFreeRefsExprScoped(el, locals, out),
        .block => |*blk| try self.collectFreeRefsBlockScoped(blk, locals, out),
        .if_expr => |ie| {
            try self.collectFreeRefsExprScoped(ie.cond, locals, out);
            try self.collectFreeRefsBlockScoped(&ie.then_block, locals, out);
            if (ie.else_branch) |eb| try self.collectFreeRefsExprScoped(eb, locals, out);
        },
        .case_expr => |ce| {
            for (ce.subjects) |s| try self.collectFreeRefsExprScoped(s, locals, out);
            for (ce.arms) |arm| {
                const amark = locals.items.len;
                defer locals.shrinkRetainingCapacity(amark);
                if (arm.alternatives.len > 0) {
                    for (arm.alternatives[0]) |p| try self.collectPatNames(p, locals);
                }
                if (arm.guard) |g| try self.collectFreeRefsExprScoped(g, locals, out);
                try self.collectFreeRefsExprScoped(arm.body, locals, out);
            }
        },
        .lambda => |lam| {
            const lmark = locals.items.len;
            defer locals.shrinkRetainingCapacity(lmark);
            for (lam.params) |p| try locals.append(self.alloc, p.name.slice(self.source));
            try self.collectFreeRefsBlockScoped(&lam.body, locals, out);
        },
        .view_expr => |vw| {
            try self.collectFreeRefsExprScoped(vw.target, locals, out);
            const vmark = locals.items.len;
            defer locals.shrinkRetainingCapacity(vmark);
            if (vw.binding) |bs| try locals.append(self.alloc, bs.slice(self.source));
            try self.collectFreeRefsBlockScoped(&vw.body, locals, out);
        },
        .fork_expr => |fk| for (fk.branches) |*br| try self.collectFreeRefsBlockScoped(br, locals, out),
        .using_expr => |ue| try self.collectFreeRefsExprScoped(ue.target, locals, out),
        .todo_expr => |td| if (td.message) |m| try self.collectFreeRefsExprScoped(m, locals, out),
        .panic_expr => |pn| if (pn.message) |m| try self.collectFreeRefsExprScoped(m, locals, out),
        else => {},
    }
}


pub fn collectionElemTy(ty: *const Ty) ?*const Ty {
    return switch (ty.*) {
        .collection => |c| c.elem_ty,
        .vec => |v| v.elem_ty,
        .pool => |p| p.elem_ty,
        .slice => |s| s.elem,
        .view => |v| switch (v.target.*) {
            .collection => |c| c.elem_ty,
            .vec => |vc| vc.elem_ty,
            .pool => |pc| pc.elem_ty,
            .slice => |s| s.elem,
            else => null,
        },
        .path_borrow => |pb| switch (pb.base.*) {
            .collection => |c| c.elem_ty,
            .vec => |vc| vc.elem_ty,
            .pool => |pc| pc.elem_ty,
            .slice => |s| s.elem,
            else => null,
        },
        else => null,
    };
}


pub fn moduleKeyOf(self: *const Analyzer, mod_id: usize) ?[]const u8 {
    for (self.module_slices) |sl| {
        if (sl.module_id == mod_id) return sl.module_key;
    }
    return null;
}

pub const StdModuleNs = enum { vec, map, set, deque, str, pool };


pub fn stdModuleNsOfKey(mkey: []const u8) ?StdModuleNs {
    if (std.mem.eql(u8, mkey, "std/vec")) return .vec;
    if (std.mem.eql(u8, mkey, "std/map")) return .map;
    if (std.mem.eql(u8, mkey, "std/set")) return .set;
    if (std.mem.eql(u8, mkey, "std/deque")) return .deque;
    if (std.mem.eql(u8, mkey, "std/str")) return .str;
    if (std.mem.eql(u8, mkey, "std/pool")) return .pool;
    return null;
}


pub fn resolveStdNsForCall(self: *Analyzer, callee: *const ast.Expr) ?struct { ns: StdModuleNs, method: []const u8 } {
    switch (callee.*) {
        .field => |fld| {
            if (fld.target.* == .call) {
                const ctor = fld.target.call.callee;
                const is_pool = switch (ctor.*) {
                    .ident => std.mem.eql(u8, ctor.ident.slice(self.source), "Pool"),
                    .upper_ident => std.mem.eql(u8, ctor.upper_ident.slice(self.source), "Pool"),
                    else => false,
                };
                if (is_pool) return .{ .ns = .pool, .method = fld.name.slice(self.source) };
            }
            if (fld.target.* != .ident) return null;
            const qname = fld.target.ident.slice(self.source);
            const mname = fld.name.slice(self.source);
            if (self.resolveImportedModule(self.current_module_id, qname)) |target_mod| {
                const mkey = self.moduleKeyOf(target_mod) orelse return null;
                const ns = stdModuleNsOfKey(mkey) orelse return null;
                return .{ .ns = ns, .method = mname };
            }
            if (self.lookupVar(qname) == null) {
                if (std.mem.eql(u8, qname, "vec")) return .{ .ns = .vec, .method = mname };
                if (std.mem.eql(u8, qname, "map")) return .{ .ns = .map, .method = mname };
                if (std.mem.eql(u8, qname, "set")) return .{ .ns = .set, .method = mname };
                if (std.mem.eql(u8, qname, "deque")) return .{ .ns = .deque, .method = mname };
                if (std.mem.eql(u8, qname, "str")) return .{ .ns = .str, .method = mname };
            }
            return null;
        },
        .ident => |sp| {
            const mname = sp.slice(self.source);
            if (self.memberImportTarget(self.current_module_id, mname)) |target_mod| {
                const mkey = self.moduleKeyOf(target_mod) orelse return null;
                const ns = stdModuleNsOfKey(mkey) orelse return null;
                return .{ .ns = ns, .method = mname };
            }
            return null;
        },
        else => return null,
    }
}


fn rejectScopedKeyDictionary(self: *Analyzer, span: ast.Span, key: *const Ty, dictionary: []const u8) void {
    if (self.active_using_stack.items.len == 0) return;
    const hash_trait = self.findTraitIndex("mod__std_cmp__Hash") orelse return;
    for (self.active_using_stack.items) |scope| {
        for (scope) |inst| {
            var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
            if (self.instanceMatchesRequirement(inst, hash_trait, &.{key}, &.{null}, &subst)) {
                if (!std.mem.eql(u8, self.instance_defs.items[inst].name, dictionary)) {
                    self.addError(.type_mismatch, span, "scoped Hash selection must match the instance named in the Map or Set type");
                }
                return;
            }
        }
    }
}

pub fn tryCheckStdIntrinsicCall(
    self: *Analyzer,
    call_expr: *const ast.Expr,
    span: ast.Span,
    callee: *const ast.Expr,
    args: []const ast.CallArg,
    piped_recv: ?ExprResult,
    piped_recv_expr: ?*const ast.Expr,
    expected: ?*const Ty,
) std.mem.Allocator.Error!?ExprResult {
    const ns_info = self.resolveStdNsForCall(callee) orelse return null;
    const mname = ns_info.method;
    const unit_ty = try self.allocTy(.unit);
    const bool_ty = try self.allocTy(.bool);
    const u64_ty = try self.allocTy(.{ .int = .{ .signed = false, .bits = 64 } });
    const u8_ty = try self.allocTy(.{ .int = .{ .signed = false, .bits = 8 } });
    const str_ty = try self.allocTy(.string);

    switch (ns_info.ns) {
        .pool => return try self.tryCheckPoolIntrinsicCall(call_expr, span, callee, args, piped_recv, piped_recv_expr, expected),
        .str => {
            const recv_offset: usize = if (piped_recv != null) 0 else 1;
            const s0_res = piped_recv orelse blk: {
                if (args.len < 1) return null;
                break :blk try self.checkExpr(args[0].value, str_ty);
            };
            try self.checkAssignmentValue(span, str_ty, s0_res);
            if (std.mem.eql(u8, mname, "len") and args.len == recv_offset) {
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .str_len, .container_ty = str_ty });
                return .{ .ty = u64_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "is_empty") and args.len == recv_offset) {
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .str_is_empty, .container_ty = str_ty });
                return .{ .ty = bool_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "eq") and args.len == recv_offset + 1) {
                const s1 = try self.checkExpr(args[recv_offset].value, str_ty);
                try self.checkAssignmentValue(args[recv_offset].span, str_ty, s1);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .str_eq, .container_ty = str_ty });
                return .{ .ty = bool_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "concat") and args.len == recv_offset + 1) {
                const s1 = try self.checkExpr(args[recv_offset].value, str_ty);
                try self.checkAssignmentValue(args[recv_offset].span, str_ty, s1);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .str_concat, .container_ty = str_ty });
                return .{ .ty = str_ty, .range = null };
            } else if ((std.mem.eql(u8, mname, "starts_with") or std.mem.eql(u8, mname, "ends_with") or std.mem.eql(u8, mname, "contains")) and args.len == recv_offset + 1) {
                const s1 = try self.checkExpr(args[recv_offset].value, str_ty);
                try self.checkAssignmentValue(args[recv_offset].span, str_ty, s1);
                const kind: StdIntrinsicKind = if (std.mem.eql(u8, mname, "starts_with"))
                    .str_starts_with
                else if (std.mem.eql(u8, mname, "ends_with"))
                    .str_ends_with
                else
                    .str_contains;
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = kind, .container_ty = str_ty });
                return .{ .ty = bool_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "byte_at") and args.len == recv_offset + 1) {
                _ = try self.checkExpr(args[recv_offset].value, null);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .str_byte_at, .container_ty = str_ty });
                return .{ .ty = try self.allocTy(.{ .option = u8_ty }), .range = null };
            } else if (std.mem.eql(u8, mname, "slice_bytes") and args.len == recv_offset + 2) {
                _ = try self.checkExpr(args[recv_offset].value, null);
                _ = try self.checkExpr(args[recv_offset + 1].value, null);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .str_slice_bytes, .container_ty = str_ty });
                return .{ .ty = str_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "repeat") and args.len == recv_offset + 1) {
                const cnt_res = try self.checkExpr(args[recv_offset].value, null);
                try self.checkAssignmentValue(args[recv_offset].span, u64_ty, cnt_res);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .str_repeat, .container_ty = str_ty });
                return .{ .ty = str_ty, .range = null };
            }
            return null;
        },
        .vec => {
            if (piped_recv == null and (std.mem.eql(u8, mname, "new") or std.mem.eql(u8, mname, "with_capacity"))) {
                const is_cap = std.mem.eql(u8, mname, "with_capacity");
                if ((is_cap and args.len != 1) or (!is_cap and args.len != 0)) {
                    self.addError(.type_mismatch, span, "invalid argument count for vec constructor");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                }
                const cap_res = if (is_cap) try self.checkExpr(args[0].value, null) else null;
                if (expected != null and expected.?.* == .vec) {
                    if (cap_res) |cr_val| {
                        if (cr_val.range) |cr| {
                            if (cr == .bounded and cr.bounded.lo == cr.bounded.hi and cr.bounded.lo >= 0) {
                                if (std.math.cast(usize, cr.bounded.lo)) |n| {
                                    if (recordOfType(expected.?.vec.elem_ty)) |ridx| {
                                        const cur = self.record_defs.items[ridx].observed_collection_len;
                                        self.record_defs.items[ridx].observed_collection_len = if (cur) |c| @max(c, n) else n;
                                    }
                                }
                            }
                        }
                    }
                    try self.std_intrinsic_calls.put(self.alloc, call_expr, .{
                        .kind = if (is_cap) .vec_with_capacity else .vec_new,
                        .container_ty = expected.?,
                    });
                    return .{ .ty = expected.?, .range = null };
                }
                self.addError(.type_mismatch, span, "cannot infer element type of vec constructor; add annotation like 'let mut xs: Vec(u32) = vec.new()'");
                return .{ .ty = try self.allocTy(.err), .range = null };
            }
            const recv_offset: usize = if (piped_recv != null) 0 else 1;
            if (piped_recv == null and args.len < 1) return null;
            const recv_expr = piped_recv_expr orelse args[0].value;
            const recv_res = piped_recv orelse try self.checkExpr(args[0].value, null);
            const recv_is_ptr = recv_res.ty.* == .view;
            const inner_ty = if (recv_res.ty.* == .view) recv_res.ty.view.target else recv_res.ty;
            if (inner_ty.* != .vec) {
                if (inner_ty.* != .err) {
                    self.addError(.type_mismatch, recv_expr.getSpan(), "vec operation requires a Vec(T) or View(Vec(T), ...)");
                }
                return .{ .ty = try self.allocTy(.err), .range = null };
            }
            const elem_ty = inner_ty.vec.elem_ty;

            if (std.mem.eql(u8, mname, "len") and args.len == recv_offset) {
                try self.recordDynamicContainerRead(span, recv_expr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_len, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = u64_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "capacity") and args.len == recv_offset) {
                try self.recordDynamicContainerRead(span, recv_expr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_capacity, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = u64_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "is_empty") and args.len == recv_offset) {
                try self.recordDynamicContainerRead(span, recv_expr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_is_empty, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = bool_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "get") and args.len == recv_offset + 1) {
                try self.recordDynamicContainerRead(span, recv_expr);
                _ = try self.checkExpr(args[recv_offset].value, null);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_get, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = try self.allocTy(.{ .option = elem_ty }), .range = null };
            } else if (std.mem.eql(u8, mname, "as_slice") and args.len == recv_offset) {
                if (inner_ty.vec.elem_record) |ri| {
                    if (self.record_defs.items[ri].collection_layout) |cl| {
                        if (cl == .soa or cl == .aosoa) {
                            self.addError(.invalid_ffi_type, span, "vec.as_slice requires AoS backing; use vec.as_collection(...) for @layout(soa)/@layout(aosoa) vectors");
                        }
                    }
                }
                try self.recordDynamicContainerRead(span, recv_expr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_as_slice, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = try self.allocTy(.{ .slice = .{ .mutable = false, .elem = elem_ty } }), .range = null };
            } else if (std.mem.eql(u8, mname, "as_mut_slice") and args.len == recv_offset) {
                if (inner_ty.vec.elem_record) |ri| {
                    if (self.record_defs.items[ri].collection_layout) |cl| {
                        if (cl == .soa or cl == .aosoa) {
                            self.addError(.invalid_ffi_type, span, "vec.as_mut_slice requires AoS backing; use vec.as_collection(...) for @layout(soa)/@layout(aosoa) vectors");
                        }
                    }
                }
                _ = try self.checkDynamicContainerMut(span, recv_expr, true);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_as_mut_slice, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = try self.allocTy(.{ .slice = .{ .mutable = true, .elem = elem_ty } }), .range = null };
            } else if (std.mem.eql(u8, mname, "as_collection") and args.len == recv_offset) {
                try self.recordDynamicContainerRead(span, recv_expr);
                const col_ty = try self.allocTy(.{ .collection = .{ .elem_record = inner_ty.vec.elem_record, .elem_ty = elem_ty } });
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_as_collection, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = col_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "push") and args.len == recv_offset + 1) {
                var within_cap = false;
                if (recv_expr.* == .ident) {
                    if (self.lookupVar(recv_expr.ident.slice(self.source))) |vb| {
                        if (vb.known_vec_len != null and vb.known_vec_cap != null and vb.known_vec_len.? < vb.known_vec_cap.?) {
                            within_cap = true;
                        }
                    }
                }
                _ = try self.checkDynamicContainerMut(span, recv_expr, within_cap);
                if (recv_expr.* == .ident) {
                    if (self.lookupVar(recv_expr.ident.slice(self.source))) |vb| {
                        if (vb.known_vec_len != null) {
                            vb.known_vec_len.? += 1;
                            if (!within_cap) vb.known_vec_cap = null;
                        }
                    }
                }
                const vr = try self.checkExpr(args[recv_offset].value, elem_ty);
                try self.checkAssignmentValue(args[recv_offset].span, elem_ty, vr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_push, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = unit_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "pop") and args.len == recv_offset) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_pop, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = try self.allocTy(.{ .option = elem_ty }), .range = null };
            } else if (std.mem.eql(u8, mname, "set") and args.len == recv_offset + 2) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, true);
                _ = try self.checkExpr(args[recv_offset].value, null);
                const vr = try self.checkExpr(args[recv_offset + 1].value, elem_ty);
                try self.checkAssignmentValue(args[recv_offset + 1].span, elem_ty, vr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_set, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = bool_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "swap_remove") and args.len == recv_offset + 1) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                _ = try self.checkExpr(args[recv_offset].value, null);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_swap_remove, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = try self.allocTy(.{ .option = elem_ty }), .range = null };
            } else if (std.mem.eql(u8, mname, "reserve") and args.len == recv_offset + 1) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                _ = try self.checkExpr(args[recv_offset].value, null);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_reserve, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = unit_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "clear") and args.len == recv_offset) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .vec_clear, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = unit_ty, .range = null };
            }
            return null;
        },
        .map => {
            if (piped_recv == null and (std.mem.eql(u8, mname, "new") or std.mem.eql(u8, mname, "with_capacity"))) {
                const is_cap = std.mem.eql(u8, mname, "with_capacity");
                if ((is_cap and args.len != 1) or (!is_cap and args.len != 0)) {
                    self.addError(.type_mismatch, span, "invalid argument count for map constructor");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                }
                if (is_cap) _ = try self.checkExpr(args[0].value, null);
                if (expected != null and expected.?.* == .map) {
                    rejectScopedKeyDictionary(self, span, expected.?.map.key_ty, expected.?.map.key_dictionary);
                    try self.std_intrinsic_calls.put(self.alloc, call_expr, .{
                        .kind = if (is_cap) .map_with_capacity else .map_new,
                        .container_ty = expected.?,
                    });
                    return .{ .ty = expected.?, .range = null };
                }
                self.addError(.type_mismatch, span, "cannot infer Map(K, V) type; add annotation like 'let mut m: Map(String, u32) = map.new()'");
                return .{ .ty = try self.allocTy(.err), .range = null };
            }
            const recv_offset: usize = if (piped_recv != null) 0 else 1;
            if (piped_recv == null and args.len < 1) return null;
            const recv_expr = piped_recv_expr orelse args[0].value;
            const recv_res = piped_recv orelse try self.checkExpr(args[0].value, null);
            const recv_is_ptr = recv_res.ty.* == .view;
            const inner_ty = if (recv_res.ty.* == .view) recv_res.ty.view.target else recv_res.ty;
            if (inner_ty.* != .map) {
                if (inner_ty.* != .err) {
                    self.addError(.type_mismatch, recv_expr.getSpan(), "map operation requires a Map(K, V) or View(Map(K, V), ...)");
                }
                return .{ .ty = try self.allocTy(.err), .range = null };
            }
            const key_ty = inner_ty.map.key_ty;
            const val_ty = inner_ty.map.val_ty;

            if (std.mem.eql(u8, mname, "len") and args.len == recv_offset) {
                try self.recordDynamicContainerRead(span, recv_expr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .map_len, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = u64_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "is_empty") and args.len == recv_offset) {
                try self.recordDynamicContainerRead(span, recv_expr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .map_is_empty, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = bool_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "get") and args.len == recv_offset + 1) {
                try self.recordDynamicContainerRead(span, recv_expr);
                const kr = try self.checkExpr(args[recv_offset].value, key_ty);
                try self.checkAssignmentValue(args[recv_offset].span, key_ty, kr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .map_get, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = try self.allocTy(.{ .option = val_ty }), .range = null };
            } else if (std.mem.eql(u8, mname, "contains") and args.len == recv_offset + 1) {
                try self.recordDynamicContainerRead(span, recv_expr);
                const kr = try self.checkExpr(args[recv_offset].value, key_ty);
                try self.checkAssignmentValue(args[recv_offset].span, key_ty, kr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .map_contains, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = bool_ty, .range = null };
            } else if ((std.mem.eql(u8, mname, "insert") or std.mem.eql(u8, mname, "put")) and args.len == recv_offset + 2) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                const kr = try self.checkExpr(args[recv_offset].value, key_ty);
                try self.checkAssignmentValue(args[recv_offset].span, key_ty, kr);
                const vr = try self.checkExpr(args[recv_offset + 1].value, val_ty);
                try self.checkAssignmentValue(args[recv_offset + 1].span, val_ty, vr);
                const is_put = std.mem.eql(u8, mname, "put");
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{
                    .kind = if (is_put) .map_put else .map_insert,
                    .container_ty = inner_ty,
                    .recv_is_ptr = recv_is_ptr,
                });
                return .{ .ty = if (is_put) unit_ty else try self.allocTy(.{ .option = val_ty }), .range = null };
            } else if (std.mem.eql(u8, mname, "remove") and args.len == recv_offset + 1) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                const kr = try self.checkExpr(args[recv_offset].value, key_ty);
                try self.checkAssignmentValue(args[recv_offset].span, key_ty, kr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .map_remove, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = try self.allocTy(.{ .option = val_ty }), .range = null };
            } else if (std.mem.eql(u8, mname, "clear") and args.len == recv_offset) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .map_clear, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = unit_ty, .range = null };
            }
            return null;
        },
        .set => {
            if (piped_recv == null and (std.mem.eql(u8, mname, "new") or std.mem.eql(u8, mname, "with_capacity"))) {
                const is_cap = std.mem.eql(u8, mname, "with_capacity");
                if ((is_cap and args.len != 1) or (!is_cap and args.len != 0)) {
                    self.addError(.type_mismatch, span, "invalid argument count for set constructor");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                }
                if (is_cap) _ = try self.checkExpr(args[0].value, null);
                if (expected != null and expected.?.* == .set) {
                    rejectScopedKeyDictionary(self, span, expected.?.set.elem_ty, expected.?.set.key_dictionary);
                    try self.std_intrinsic_calls.put(self.alloc, call_expr, .{
                        .kind = if (is_cap) .set_with_capacity else .set_new,
                        .container_ty = expected.?,
                    });
                    return .{ .ty = expected.?, .range = null };
                }
                self.addError(.type_mismatch, span, "cannot infer Set(T) element type; add annotation like 'let mut s: Set(u32) = set.new()'");
                return .{ .ty = try self.allocTy(.err), .range = null };
            }
            const recv_offset: usize = if (piped_recv != null) 0 else 1;
            if (piped_recv == null and args.len < 1) return null;
            const recv_expr = piped_recv_expr orelse args[0].value;
            const recv_res = piped_recv orelse try self.checkExpr(args[0].value, null);
            const recv_is_ptr = recv_res.ty.* == .view;
            const inner_ty = if (recv_res.ty.* == .view) recv_res.ty.view.target else recv_res.ty;
            if (inner_ty.* != .set) {
                if (inner_ty.* != .err) {
                    self.addError(.type_mismatch, recv_expr.getSpan(), "set operation requires a Set(T) or View(Set(T), ...)");
                }
                return .{ .ty = try self.allocTy(.err), .range = null };
            }
            const elem_ty = inner_ty.set.elem_ty;

            if (std.mem.eql(u8, mname, "len") and args.len == recv_offset) {
                try self.recordDynamicContainerRead(span, recv_expr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .set_len, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = u64_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "is_empty") and args.len == recv_offset) {
                try self.recordDynamicContainerRead(span, recv_expr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .set_is_empty, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = bool_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "contains") and args.len == recv_offset + 1) {
                try self.recordDynamicContainerRead(span, recv_expr);
                const er = try self.checkExpr(args[recv_offset].value, elem_ty);
                try self.checkAssignmentValue(args[recv_offset].span, elem_ty, er);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .set_contains, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = bool_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "insert") and args.len == recv_offset + 1) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                const er = try self.checkExpr(args[recv_offset].value, elem_ty);
                try self.checkAssignmentValue(args[recv_offset].span, elem_ty, er);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .set_insert, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = bool_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "remove") and args.len == recv_offset + 1) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                const er = try self.checkExpr(args[recv_offset].value, elem_ty);
                try self.checkAssignmentValue(args[recv_offset].span, elem_ty, er);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .set_remove, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = bool_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "clear") and args.len == recv_offset) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .set_clear, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = unit_ty, .range = null };
            }
            return null;
        },
        .deque => {
            if (piped_recv == null and (std.mem.eql(u8, mname, "new") or std.mem.eql(u8, mname, "with_capacity"))) {
                const is_cap = std.mem.eql(u8, mname, "with_capacity");
                if ((is_cap and args.len != 1) or (!is_cap and args.len != 0)) {
                    self.addError(.type_mismatch, span, "invalid argument count for deque constructor");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                }
                if (is_cap) _ = try self.checkExpr(args[0].value, null);
                if (expected != null and expected.?.* == .deque) {
                    try self.std_intrinsic_calls.put(self.alloc, call_expr, .{
                        .kind = if (is_cap) .deque_with_capacity else .deque_new,
                        .container_ty = expected.?,
                    });
                    return .{ .ty = expected.?, .range = null };
                }
                self.addError(.type_mismatch, span, "cannot infer Deque(T) element type; add annotation like 'let mut dq: Deque(i32) = deque.new()'");
                return .{ .ty = try self.allocTy(.err), .range = null };
            }
            const recv_offset: usize = if (piped_recv != null) 0 else 1;
            if (piped_recv == null and args.len < 1) return null;
            const recv_expr = piped_recv_expr orelse args[0].value;
            const recv_res = piped_recv orelse try self.checkExpr(args[0].value, null);
            const recv_is_ptr = recv_res.ty.* == .view;
            const inner_ty = if (recv_res.ty.* == .view) recv_res.ty.view.target else recv_res.ty;
            if (inner_ty.* != .deque) {
                if (inner_ty.* != .err) {
                    self.addError(.type_mismatch, recv_expr.getSpan(), "deque operation requires a Deque(T) or View(Deque(T), ...)");
                }
                return .{ .ty = try self.allocTy(.err), .range = null };
            }
            const elem_ty = inner_ty.deque.elem_ty;

            if (std.mem.eql(u8, mname, "len") and args.len == recv_offset) {
                try self.recordDynamicContainerRead(span, recv_expr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .deque_len, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = u64_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "is_empty") and args.len == recv_offset) {
                try self.recordDynamicContainerRead(span, recv_expr);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .deque_is_empty, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = bool_ty, .range = null };
            } else if (std.mem.eql(u8, mname, "get") and args.len == recv_offset + 1) {
                try self.recordDynamicContainerRead(span, recv_expr);
                _ = try self.checkExpr(args[recv_offset].value, null);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .deque_get, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = try self.allocTy(.{ .option = elem_ty }), .range = null };
            } else if ((std.mem.eql(u8, mname, "push_back") or std.mem.eql(u8, mname, "push_front")) and args.len == recv_offset + 1) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                const er = try self.checkExpr(args[recv_offset].value, elem_ty);
                try self.checkAssignmentValue(args[recv_offset].span, elem_ty, er);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{
                    .kind = if (std.mem.eql(u8, mname, "push_back")) .deque_push_back else .deque_push_front,
                    .container_ty = inner_ty,
                    .recv_is_ptr = recv_is_ptr,
                });
                return .{ .ty = unit_ty, .range = null };
            } else if ((std.mem.eql(u8, mname, "pop_front") or std.mem.eql(u8, mname, "pop_back")) and args.len == recv_offset) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{
                    .kind = if (std.mem.eql(u8, mname, "pop_front")) .deque_pop_front else .deque_pop_back,
                    .container_ty = inner_ty,
                    .recv_is_ptr = recv_is_ptr,
                });
                return .{ .ty = try self.allocTy(.{ .option = elem_ty }), .range = null };
            } else if (std.mem.eql(u8, mname, "clear") and args.len == recv_offset) {
                _ = try self.checkDynamicContainerMut(span, recv_expr, false);
                try self.std_intrinsic_calls.put(self.alloc, call_expr, .{ .kind = .deque_clear, .container_ty = inner_ty, .recv_is_ptr = recv_is_ptr });
                return .{ .ty = unit_ty, .range = null };
            }
            return null;
        },
    }
}


fn checkIsoCallArgs(
    self: *Analyzer,
    span: ast.Span,
    params: []const *const Ty,
    args: []const ast.CallArg,
) std.mem.Allocator.Error!void {
    if (args.len == 0 and params.len == 1 and params[0].* == .unit) {
        return;
    }
    if (args.len == 1 and params.len == 0) {
        const unit_ty = try self.allocTy(.unit);
        const ar = try self.checkExpr(args[0].value, unit_ty);
        try self.checkAssignmentValue(args[0].span, unit_ty, ar);
        return;
    }
    if (args.len > 1 and params.len == 1 and params[0].* == .tuple) {
        const tup = params[0].tuple;
        if (tup.len == args.len) {
            for (args, 0..) |arg, i| {
                const ar = try self.checkExpr(arg.value, tup[i]);
                try self.checkAssignmentValue(arg.span, tup[i], ar);
            }
            return;
        }
        if (tup.len == 2) {
            var cur: *const Ty = params[0];
            var ok = true;
            for (args, 0..) |arg, i| {
                if (i + 1 < args.len) {
                    if (cur.* == .tuple and cur.tuple.len == 2) {
                        const ar = try self.checkExpr(arg.value, cur.tuple[0]);
                        try self.checkAssignmentValue(arg.span, cur.tuple[0], ar);
                        cur = cur.tuple[1];
                    } else {
                        ok = false;
                        _ = try self.checkExpr(arg.value, null);
                    }
                } else if (ok) {
                    const ar = try self.checkExpr(arg.value, cur);
                    try self.checkAssignmentValue(arg.span, cur, ar);
                } else {
                    _ = try self.checkExpr(arg.value, null);
                }
            }
            if (!ok) self.addError(.type_mismatch, span, "wrong number of arguments in call");
            return;
        }
    }
    if (args.len == 1 and params.len > 1) {
        const ar = try self.checkExpr(args[0].value, null);
        if (ar.ty.* == .tuple) {
            if (!types.matchParamsAgainstTy(params, ar.ty) and ar.ty.* != .err) {
                self.addError(.type_mismatch, args[0].span, "tuple argument does not match parameter types");
            }
            return;
        }
        if (ar.ty.* != .err) {
            self.addError(.type_mismatch, span, "wrong number of arguments in call");
        }
        return;
    }
    self.addError(.type_mismatch, span, "wrong number of arguments in call");
    for (args) |arg| _ = try self.checkExpr(arg.value, null);
}

pub fn checkCall(
    self: *Analyzer,
    call_expr: *const ast.Expr,
    span: ast.Span,
    callee: *const ast.Expr,
    args: []const ast.CallArg,
    piped_recv: ?ExprResult,
    piped_recv_expr: ?*const ast.Expr,
    expected: ?*const Ty,
) std.mem.Allocator.Error!ExprResult {
    defer forgetKnownVariants(self);
    // Built-in I/O (`println`, `print`, `eprintln`, `eprint` and `io.*` forms).
    if (self.builtinPrintKind(callee)) {
        for (args) |arg| {
            _ = try self.checkExpr(arg.value, null);
        }
        return .{ .ty = try self.allocTy(.unit), .range = null };
    }

    // Standard library compiler-managed dynamic containers & String intrinsics (`std/vec`, `std/map`, `std/set`, `std/deque`, `std/str`).
    if (try self.tryCheckStdIntrinsicCall(call_expr, span, callee, args, piped_recv, piped_recv_expr, expected)) |std_res| {
        return std_res;
    }

    // Special-case collection/option/result higher-order combinators (`map_in_place`, `fold`, `map`, `and_then`, `unwrap_or`, `ok_or`).
    if (callee.* == .ident) {
        const cname = callee.ident.slice(self.source);
        if (self.active_using_stack.items.len > 0) {
            if (self.findTraitMethodCandidate(cname, args.len + (if (piped_recv != null) @as(usize, 1) else 0)) != null) {
                if (try self.tryCheckTraitMethodCall(call_expr, span, cname, args, piped_recv, expected)) |tres| {
                    return tres;
                }
            }
        }
        if (std.mem.eql(u8, cname, "drop") and piped_recv == null and args.len == 1) {
            if (args[0].value.* == .ident) {
                const target_name = args[0].value.ident.slice(self.source);
                if (self.lookupVar(target_name)) |vb| {
                    if (vb.moved) {
                        self.addError(.use_after_move, span, "use of moved affine resource");
                    } else {
                        for (self.active_views.items) |av| {
                            if (av.active and std.mem.eql(u8, av.root_name, target_name)) {
                                self.addError(.borrow_conflict, span, "cannot drop owner while a view is active");
                                break;
                            }
                        }
                        vb.moved = true;
                    }
                } else {
                    self.addError(.unknown_ident, span, "use of undeclared identifier");
                }
            } else {
                _ = try self.checkExpr(args[0].value, null);
            }
            return .{ .ty = try self.allocTy(.unit), .range = null };
        }
        if (std.mem.eql(u8, cname, "map_in_place") and piped_recv != null and args.len == 1 and args[0].value.* == .lambda) {
            const lam = args[0].value.lambda;
            if (recordOfType(piped_recv.?.ty)) |ridx| {
                var auth: ?[]const usize = null;
                if (piped_recv.?.ty.* == .path_borrow) {
                    auth = try self.extractAuthorizedPaths(span, piped_recv.?.ty);
                }
                try self.pushScope();
                defer self.popScope();
                if (lam.params.len > 0) {
                    const elem_ty = try self.allocTy(.{ .record = ridx });
                    try self.scopes.append(self.alloc, .{
                        .name = lam.params[0].name.slice(self.source),
                        .ty = elem_ty,
                        .range = null,
                        .mutable = true,
                        .moved = false,
                        .authorized_paths = auth,
                        .decl_span = lam.params[0].span,
                    });
                }
                const acc_start = if (self.current_accesses) |al| al.items.len else 0;
                _ = try self.checkBlock(&lam.body, null, false);
                self.markHotFieldsSince(ridx, acc_start);
                if (lam.params.len == 1 and self.isSimdVectorizableLambda(ridx, lam.params[0].name.slice(self.source), &lam.body)) {
                    self.record_defs.items[ridx].simd_loop_seen = true;
                }
                return .{ .ty = piped_recv.?.ty, .range = null };
            }
        }
        if (std.mem.eql(u8, cname, "try_map_in_place") and ((piped_recv != null and args.len == 1) or (piped_recv == null and args.len == 2))) {
            const recv_res = if (piped_recv) |pr| pr else try self.checkExpr(args[0].value, null);
            const fn_expr = if (piped_recv != null) args[0].value else args[1].value;
            const elem_ty_opt: ?*const Ty = if (recordOfType(recv_res.ty)) |ri|
                try self.allocTy(.{ .record = ri })
            else
                collectionElemTy(recv_res.ty);
            if (elem_ty_opt) |elem_ty| {
                var err_ty: *const Ty = try self.allocTy(.err);
                if (fn_expr.* == .lambda) {
                    const lam = fn_expr.lambda;
                    try self.pushScope();
                    defer self.popScope();
                    if (lam.params.len > 0) {
                        try self.scopes.append(self.alloc, .{
                            .name = lam.params[0].name.slice(self.source),
                            .ty = elem_ty,
                            .range = elem_ty.rangeOf(),
                            .mutable = true,
                            .moved = false,
                            .authorized_paths = null,
                            .decl_span = lam.params[0].span,
                        });
                    }
                    const body_res = try self.checkBlock(&lam.body, null, false);
                    if (body_res.ty.* == .result) {
                        err_ty = body_res.ty.result.err;
                    } else if (body_res.ty.* != .err) {
                        self.addError(.type_mismatch, span, "try_map_in_place callback must return Result(..., E)");
                    }
                } else {
                    const fn_res = try self.checkExpr(fn_expr, null);
                    if (fn_res.ty.* == .fn_ty and fn_res.ty.fn_ty.ret.* == .result) {
                        err_ty = fn_res.ty.fn_ty.ret.result.err;
                    } else if (fn_res.ty.* != .err) {
                        self.addError(.type_mismatch, span, "try_map_in_place callback must return Result(..., E)");
                    }
                }
                return .{
                    .ty = try self.allocTy(.{ .result = .{ .ok = try self.allocTy(.unit), .err = err_ty } }),
                    .range = null,
                };
            }
        }
        if (std.mem.eql(u8, cname, "fold") and piped_recv != null and args.len == 2) {
            if (collectionElemTy(piped_recv.?.ty)) |elem_ty| {
                const init_res = try self.checkExpr(args[0].value, expected);
                const acc_ty = expected orelse try self.finalizeInferredType(args[0].span, init_res);
                if (args[1].value.* == .lambda) {
                    const lam = args[1].value.lambda;
                    try self.pushScope();
                    defer self.popScope();
                    if (lam.params.len >= 1) {
                        try self.scopes.append(self.alloc, .{
                            .name = lam.params[0].name.slice(self.source),
                            .ty = acc_ty,
                            .range = acc_ty.rangeOf(),
                            .mutable = false,
                            .moved = false,
                            .authorized_paths = null,
                            .decl_span = lam.params[0].span,
                        });
                    }
                    if (lam.params.len >= 2) {
                        try self.scopes.append(self.alloc, .{
                            .name = lam.params[1].name.slice(self.source),
                            .ty = elem_ty,
                            .range = elem_ty.rangeOf(),
                            .mutable = false,
                            .moved = false,
                            .authorized_paths = null,
                            .decl_span = lam.params[1].span,
                        });
                    }
                    const acc_start = if (self.current_accesses) |al| al.items.len else 0;
                    const body_res = try self.checkBlock(&lam.body, acc_ty, true);
                    try self.checkAssignmentValue(args[1].span, acc_ty, body_res);
                    if (recordOfType(elem_ty)) |ridx| self.markHotFieldsSince(ridx, acc_start);
                    try self.expr_types.put(self.alloc, args[1].value, try self.allocTy(.{ .fn_ty = .{
                        .params = try self.alloc.dupe(*const Ty, &.{ acc_ty, elem_ty }),
                        .ret = acc_ty,
                        .is_once = lam.is_once,
                    } }));
                } else {
                    const fn_res = try self.checkExpr(args[1].value, null);
                    if (fn_res.ty.* == .fn_ty and fn_res.ty.fn_ty.params.len == 2) {
                        try self.checkAssignmentValue(args[1].span, acc_ty, .{ .ty = fn_res.ty.fn_ty.ret, .range = null });
                    }
                }
                return .{ .ty = acc_ty, .range = acc_ty.rangeOf() };
            }
        }
        if ((std.mem.eql(u8, cname, "map") or std.mem.eql(u8, cname, "and_then") or
            std.mem.eql(u8, cname, "unwrap_or") or std.mem.eql(u8, cname, "ok_or")) and
            ((piped_recv != null and args.len == 1) or (piped_recv == null and args.len == 2)))
        {
            const recv_res = piped_recv orelse try self.checkExpr(args[0].value, null);
            const comb_arg = if (piped_recv != null) args[0] else args[1];
            if (recv_res.ty.* == .option) {
                const inner_ty = recv_res.ty.option;
                if (std.mem.eql(u8, cname, "map")) {
                    const exp_out = if (expected != null and expected.?.* == .option) expected.?.option else null;
                    const out_ty = try self.checkMapperFnArg(comb_arg.span, comb_arg.value, inner_ty, exp_out);
                    return .{ .ty = try self.allocTy(.{ .option = out_ty }), .range = null };
                }
                if (std.mem.eql(u8, cname, "and_then")) {
                    const out_ty = try self.checkMapperFnArg(comb_arg.span, comb_arg.value, inner_ty, expected);
                    if (out_ty.* != .option and out_ty.* != .err) {
                        self.addError(.type_mismatch, comb_arg.span, "Option and_then callback must return Option(...)");
                        return .{ .ty = try self.allocTy(.{ .option = try self.allocTy(.err) }), .range = null };
                    }
                    return .{ .ty = out_ty, .range = null };
                }
                if (std.mem.eql(u8, cname, "unwrap_or")) {
                    const def_res = try self.checkExpr(comb_arg.value, inner_ty);
                    try self.checkAssignmentValue(comb_arg.span, inner_ty, def_res);
                    return .{ .ty = inner_ty, .range = inner_ty.rangeOf() };
                }
                if (std.mem.eql(u8, cname, "ok_or")) {
                    const exp_err = if (expected != null and expected.?.* == .result) expected.?.result.err else null;
                    const err_res = try self.checkExpr(comb_arg.value, exp_err);
                    const err_ty = exp_err orelse try self.finalizeInferredType(comb_arg.span, err_res);
                    if (exp_err) |ee| try self.checkAssignmentValue(comb_arg.span, ee, err_res);
                    return .{ .ty = try self.allocTy(.{ .result = .{ .ok = inner_ty, .err = err_ty } }), .range = null };
                }
            }
            if (recv_res.ty.* == .result) {
                const res_ty = recv_res.ty.result;
                if (std.mem.eql(u8, cname, "map")) {
                    const exp_ok = if (expected != null and expected.?.* == .result) expected.?.result.ok else null;
                    const out_ok = try self.checkMapperFnArg(comb_arg.span, comb_arg.value, res_ty.ok, exp_ok);
                    return .{ .ty = try self.allocTy(.{ .result = .{ .ok = out_ok, .err = res_ty.err } }), .range = null };
                }
                if (std.mem.eql(u8, cname, "and_then")) {
                    const out_ty = try self.checkMapperFnArg(comb_arg.span, comb_arg.value, res_ty.ok, expected);
                    if (out_ty.* != .result and out_ty.* != .err) {
                        self.addError(.type_mismatch, comb_arg.span, "Result and_then callback must return Result(...)");
                        return .{ .ty = try self.allocTy(.{ .result = .{ .ok = try self.allocTy(.err), .err = res_ty.err } }), .range = null };
                    }
                    if (out_ty.* == .result) {
                        const out_r = out_ty.result;
                        if (res_ty.err.* != .err and out_r.err.* != .err) {
                            try self.checkAssignmentValue(comb_arg.span, res_ty.err, .{ .ty = out_r.err, .range = null });
                        }
                        const final_err = if (res_ty.err.* != .err) res_ty.err else out_r.err;
                        return .{ .ty = try self.allocTy(.{ .result = .{ .ok = out_r.ok, .err = final_err } }), .range = null };
                    }
                    return .{ .ty = out_ty, .range = null };
                }
                if (std.mem.eql(u8, cname, "unwrap_or")) {
                    const def_res = try self.checkExpr(comb_arg.value, res_ty.ok);
                    try self.checkAssignmentValue(comb_arg.span, res_ty.ok, def_res);
                    return .{ .ty = res_ty.ok, .range = res_ty.ok.rangeOf() };
                }
            }
        }
        if ((std.mem.eql(u8, cname, "min") or std.mem.eql(u8, cname, "max")) and piped_recv == null and args.len == 2) {
            const ar0 = try self.checkExpr(args[0].value, expected);
            const ar1 = try self.checkExpr(args[1].value, ar0.ty);
            const r0 = ar0.range orelse ar0.ty.rangeOf();
            const r1 = ar1.range orelse ar1.ty.rangeOf();
            const res_ty = if (ar0.ty.* != .err and ar0.ty.* != .int_range) ar0.ty else ar1.ty;
            const rng: ?IntRange = if (r0 != null and r1 != null and r0.? == .bounded and r1.? == .bounded) blk: {
                const b0 = r0.?.bounded;
                const b1 = r1.?.bounded;
                break :blk if (std.mem.eql(u8, cname, "min"))
                    .{ .bounded = .{ .lo = @min(b0.lo, b1.lo), .hi = @min(b0.hi, b1.hi) } }
                else
                    .{ .bounded = .{ .lo = @max(b0.lo, b1.lo), .hi = @max(b0.hi, b1.hi) } };
            } else r0 orelse r1;
            return .{ .ty = res_ty, .range = rng };
        }
    }

    if (self.resolveCalleeFnIndex(callee, true)) |fidx| {
        const fsig = self.fn_sigs.items[fidx];
        if (self.current_fn_idx) |cur_idx| {
            if (fidx == cur_idx and self.current_fn_decreases == null) {
                self.addError(.type_mismatch, span, "recursive function call requires a 'decreases' termination measure");
            } else if (fidx != cur_idx and fsig.module_id == self.current_module_id and !fsig.is_extern and
                fsig.decl_index != null and self.current_fn_decl_index != null and
                fsig.decl_index.? > self.current_fn_decl_index.?)
            {
                if (self.fn_sigs.items[cur_idx].measured_byte_body and fsig.measured_byte_body) {
                    self.fn_sigs.items[cur_idx].has_recursive_forward_call = true;
                } else {
                    self.addError(.unknown_ident, span, "cannot call function before its declaration");
                }
            }
        }
        try self.resolved_fn_calls.put(self.alloc, callee, fsig.name);
        const recv_offset: usize = if (piped_recv != null) 1 else 0;
        var subst: std.StringHashMapUnmanaged(*const Ty) = .empty;
        const is_poly_fn = fsig.type_params.len > 0 or fsig.hkt_params.len > 0;
        if (is_poly_fn) {
            const total_args = args.len + recv_offset;
            const unit_iso = (total_args == 0 and fsig.params.len == 1 and fsig.params[0].* == .unit);
            if (total_args != fsig.params.len and !unit_iso) {
                self.addError(.type_mismatch, span, "wrong number of arguments in call");
            }
        } else if (piped_recv == null and args.len != fsig.params.len) {
            try checkIsoCallArgs(self, span, fsig.params, args);
            if (self.current_fn_idx) |cur_idx| {
                if (self.fn_sigs.items[cur_idx].measured_byte_body) {
                    try recursion.verifyEdge(self, cur_idx, fidx, span, args);
                }
            }
            return .{ .ty = fsig.ret, .range = fsig.ret.rangeOf() };
        } else if (piped_recv != null and args.len + recv_offset != fsig.params.len) {
            self.addError(.type_mismatch, span, "wrong number of arguments in call");
        }
        if (piped_recv) |pr| {
            if (fsig.params.len > 0) {
                if (is_poly_fn) {
                    if (!try self.unifyType(fsig.params[0], pr.ty, &subst)) {
                        self.addError(.type_mismatch, span, "generic receiver type mismatch");
                    }
                } else {
                    const lent_byte = fsig.rust_target != null and piped_recv_expr != null and
                        try self.checkRustByteFieldArgument(piped_recv_expr.?, fsig.params[0], pr.ty);
                    if (!lent_byte) try self.checkAssignmentValue(span, fsig.params[0], pr);
                }
            }
        }
        for (args, 0..) |arg, ai| {
            const param_idx = ai + recv_offset;
            const expected_p = if (param_idx < fsig.params.len) fsig.params[param_idx] else null;
            if (is_poly_fn and expected_p != null) {
                if (isNumericLiteralExpr(arg.value)) continue;
                const ep_sub = try self.substituteType(expected_p.?, &subst);
                const has_free = containsUnresolvedTypeVar(ep_sub, &subst);
                const pass_expected: ?*const Ty = if (!has_free or (arg.value.* == .lambda and ep_sub.* == .fn_ty)) ep_sub else null;
                const saved_sc = self.in_scoped_callback_arg;
                if (arg.value.* == .lambda and !arg.value.lambda.is_once) {
                    self.in_scoped_callback_arg = fsig.ret.* != .fn_ty;
                }
                const ar = try self.checkExpr(arg.value, pass_expected);
                self.in_scoped_callback_arg = saved_sc;
                const final_ar_ty = if (has_free)
                    try self.finalizeInferredType(arg.value.getSpan(), ar)
                else
                    ar.ty;
                if (ep_sub.* == .view and arg.value.* == .field) {
                    if (self.expr_types.get(arg.value.field.target)) |ft| {
                        if (recordOfType(ft)) |ri| {
                            if (self.findRecordField(ri, arg.value.field.name.slice(self.source))) |fi| {
                                if (fi < self.record_defs.items[ri].address_taken_fields.len) {
                                    self.record_defs.items[ri].address_taken_fields[fi] = true;
                                }
                            }
                        }
                    }
                }
                if (!ep_sub.isCopyable() and arg.value.* == .ident) {
                    const vname = arg.value.ident.slice(self.source);
                    if (self.lookupVar(vname)) |vb| {
                        if (ep_sub.* != .view and ep_sub.* != .slice and ep_sub.* != .path_borrow) {
                            vb.moved = true;
                        }
                    }
                }
                if (expected_p.?.* == .type_var) {
                    const tv = expected_p.?.type_var;
                    if (subst.get(tv)) |bound| {
                        if (bound.* != .err and !bound.eql(final_ar_ty.*)) {
                            if (try self.joinLosslessScalarTy(bound, final_ar_ty)) |joined| {
                                try subst.put(self.alloc, tv, joined);
                                continue;
                            }
                        }
                    }
                }
                if (!try self.unifyType(expected_p.?, final_ar_ty, &subst)) {
                    self.addError(.type_mismatch, arg.span, "argument does not match generic function type parameter");
                }
            } else {
                const saved_sc = self.in_scoped_callback_arg;
                if (arg.value.* == .lambda and !arg.value.lambda.is_once) {
                    self.in_scoped_callback_arg = fsig.ret.* != .fn_ty;
                }
                const ar = try self.checkExpr(arg.value, expected_p);
                self.in_scoped_callback_arg = saved_sc;
                if (expected_p) |ep| {
                    if (ep.* == .view and arg.value.* == .field) {
                        if (self.expr_types.get(arg.value.field.target)) |ft| {
                            if (recordOfType(ft)) |ri| {
                                if (self.findRecordField(ri, arg.value.field.name.slice(self.source))) |fi| {
                                    if (fi < self.record_defs.items[ri].address_taken_fields.len) {
                                        self.record_defs.items[ri].address_taken_fields[fi] = true;
                                    }
                                }
                            }
                        }
                    }
                    if (!ep.isCopyable() and arg.value.* == .ident) {
                        const vname = arg.value.ident.slice(self.source);
                        if (self.lookupVar(vname)) |vb| {
                            if (ep.* != .view and ep.* != .slice and ep.* != .path_borrow) {
                                vb.moved = true;
                            }
                        }
                    }
                    const lent_byte = fsig.rust_target != null and
                        try self.checkRustByteFieldArgument(arg.value, ep, ar.ty);
                    if (!lent_byte) try self.checkAssignmentValue(arg.span, ep, ar);
                }
            }
        }
        if (is_poly_fn) {
            for (args, 0..) |arg, ai| {
                const param_idx = ai + recv_offset;
                const expected_p = if (param_idx < fsig.params.len) fsig.params[param_idx] else null;
                if (expected_p == null) continue;
                const ep_sub = try self.substituteType(expected_p.?, &subst);
                if (isNumericLiteralExpr(arg.value)) {
                    const has_free = containsUnresolvedTypeVar(ep_sub, &subst);
                    const ar = try self.checkExpr(arg.value, if (has_free) null else ep_sub);
                    const final_ar_ty = if (has_free)
                        try self.finalizeInferredType(arg.value.getSpan(), ar)
                    else
                        ar.ty;
                    if (expected_p.?.* == .type_var) {
                        const tv = expected_p.?.type_var;
                        if (subst.get(tv)) |bound| {
                            if (bound.* != .err and !bound.eql(final_ar_ty.*)) {
                                if (try self.joinLosslessScalarTy(bound, final_ar_ty)) |joined| {
                                    try subst.put(self.alloc, tv, joined);
                                    continue;
                                }
                            }
                        }
                    }
                    if (!try self.unifyType(expected_p.?, final_ar_ty, &subst)) {
                        self.addError(.type_mismatch, arg.span, "argument does not match generic function type parameter");
                    }
                } else {
                    const ar_ty = self.expr_types.get(arg.value) orelse continue;
                    if (ep_sub.* != .type_var and !ep_sub.eql(ar_ty.*)) {
                        try self.checkAssignmentValue(arg.span, ep_sub, .{ .ty = ar_ty, .range = ar_ty.rangeOf() });
                    }
                }
            }
        }
        if (is_poly_fn and expected != null and expected.?.* != .err) {
            _ = self.unifyType(fsig.ret, expected.?, &subst) catch false;
        }
        if (fsig.type_params.len > 0) {
            const concrete = try self.alloc.alloc(*const Ty, fsig.type_params.len);
            for (fsig.type_params, 0..) |tp, ti| {
                concrete[ti] = subst.get(tp) orelse try self.allocTy(.{ .type_var = tp });
            }
            try self.call_type_args.put(self.alloc, call_expr, concrete);
        }
        var resolved_ws: []const ResolvedWitness = &.{};
        if (fsig.constraints.len > 0 or fsig.hkt_params.len > 0) {
            resolved_ws = try self.resolveConstraintsList(fsig.constraints, &subst, span);
            const hkt_concrete = try self.alloc.alloc(?[]const u8, fsig.hkt_params.len);
            for (fsig.hkt_params, 0..) |hp, hi| {
                const hkey = try std.fmt.allocPrint(self.alloc, "__hkt__{s}", .{hp});
                hkt_concrete[hi] = if (subst.get(hkey)) |bt| self.hktNameFromTy(bt) else hp;
            }
            const fn_targs = self.call_type_args.get(call_expr) orelse &.{};
            try self.call_trait_resolutions.put(self.alloc, call_expr, .{
                .kind = .{ .constrained_fn = fsig.name },
                .witnesses = resolved_ws,
                .type_args = fn_targs,
                .hkt_args = hkt_concrete,
            });
        }
        if (fsig.is_extern) {
            try self.checkRustFFISliceAliasing(span, fsig.params, piped_recv_expr, args);
            try self.checkRustFFICallbackArgs(fsig.params, piped_recv_expr, args);
        }
        // Propagate transitive callee reads/writes onto actual arguments (InterprocBorrow.lean).
        for (fsig.param_writes.items) |pw| {
            const actual_expr: ?*const ast.Expr = if (piped_recv != null and pw.param_idx == 0)
                piped_recv_expr
            else if (pw.param_idx >= recv_offset and (pw.param_idx - recv_offset) < args.len)
                args[pw.param_idx - recv_offset].value
            else
                null;
            if (actual_expr) |ae| {
                try self.propagateArgEffect(ae, pw.record_idx, pw.field_idx, true, span);
            }
        }
        for (fsig.param_reads.items) |pr| {
            const actual_expr: ?*const ast.Expr = if (piped_recv != null and pr.param_idx == 0)
                piped_recv_expr
            else if (pr.param_idx >= recv_offset and (pr.param_idx - recv_offset) < args.len)
                args[pr.param_idx - recv_offset].value
            else
                null;
            if (actual_expr) |ae| {
                try self.propagateArgEffect(ae, pr.record_idx, pr.field_idx, false, span);
            }
        }
        // Also track non-record slice/view arguments inside fork/view checks when callee takes mutable/shared view or slice.
        for (fsig.params, 0..) |ep, pidx| {
            const ae: ?*const ast.Expr = if (piped_recv != null and pidx == 0)
                piped_recv_expr
            else if (pidx >= recv_offset and (pidx - recv_offset) < args.len)
                args[pidx - recv_offset].value
            else
                null;
            if (ae) |actual| {
                if (fsig.rust_target != null) {
                    if (self.expr_types.get(actual)) |actual_ty| {
                        if (self.rustByteFieldArgument(actual, ep, actual_ty) != null) continue;
                    }
                }
                if (recordOfType(ep) == null) {
                    const is_slice_mut = ep.* == .slice and ep.slice.mutable;
                    const is_view_mut = ep.* == .view and ep.view.mode == .exclusive;
                    const is_slice_ro = ep.* == .slice and !ep.slice.mutable;
                    const is_view_ro = ep.* == .view and ep.view.mode == .shared;
                    if (is_slice_mut or is_view_mut or is_slice_ro or is_view_ro) {
                        const resolved = self.resolveAccessRoot(actual);
                        if (resolved.root_name) |rn| {
                            const idx_key: ?AccessIndex = resolved.view_index_key orelse if (actual.* == .index)
                                self.extractAccessIndex(actual.index.idx)
                            else
                                null;
                            try self.recordAccess(rn, null, null, is_slice_mut or is_view_mut, span, idx_key, resolved.through_view_id);
                        }
                    }
                }
            }
        }
        if (self.current_fn_idx) |cur_idx| {
            if (self.fn_sigs.items[cur_idx].measured_byte_body) {
                try recursion.verifyEdge(self, cur_idx, fidx, span, args);
            }
        }
        if (piped_recv == null and self.current_fn_idx == fidx and self.current_fn_decreases != null and !fsig.measured_byte_body) {
            const arg_exprs = try self.alloc.alloc(*const ast.Expr, args.len);
            for (args, 0..) |a, ai| arg_exprs[ai] = a.value;
            try self.verifyRecursiveDecreasesCall(span, arg_exprs);
        }
        const raw_ret = if (fsig.type_params.len > 0 or fsig.hkt_params.len > 0) try self.substituteType(fsig.ret, &subst) else fsig.ret;
        const final_ret = try self.instantiateReturnBrand(raw_ret, resolved_ws);
        return .{ .ty = final_ret, .range = final_ret.rangeOf() };
    }

    if (callee.* == .ident and self.lookupVar(callee.ident.slice(self.source)) == null) {
        if (try self.tryCheckTraitMethodCall(call_expr, span, callee.ident.slice(self.source), args, piped_recv, expected)) |tres| {
            return tres;
        }
    }

    if (callee.* == .upper_ident) {
        const cname = callee.upper_ident.slice(self.source);
        if (std.mem.eql(u8, cname, "Some") and args.len == 1) {
            const exp_inner: ?*const Ty = if (expected != null and expected.?.* == .option) expected.?.option else null;
            const inner = try self.checkExpr(args[0].value, exp_inner);
            const inner_ty = exp_inner orelse try self.finalizeInferredType(args[0].span, inner);
            if (exp_inner) |ei| try self.checkAssignmentValue(args[0].span, ei, inner);
            return .{ .ty = try self.allocTy(.{ .option = inner_ty }), .range = null };
        }
        if (std.mem.eql(u8, cname, "Ok") and args.len == 1) {
            const exp_ok: ?*const Ty = if (expected != null and expected.?.* == .result) expected.?.result.ok else null;
            const exp_err: ?*const Ty = if (expected != null and expected.?.* == .result) expected.?.result.err else null;
            const inner = try self.checkExpr(args[0].value, exp_ok);
            const ok_ty = exp_ok orelse try self.finalizeInferredType(args[0].span, inner);
            if (exp_ok) |eo| try self.checkAssignmentValue(args[0].span, eo, inner);
            return .{ .ty = try self.allocTy(.{ .result = .{ .ok = ok_ty, .err = exp_err orelse try self.allocTy(.err) } }), .range = null };
        }
        if (std.mem.eql(u8, cname, "Err") and args.len == 1) {
            const exp_ok: ?*const Ty = if (expected != null and expected.?.* == .result) expected.?.result.ok else null;
            const exp_err: ?*const Ty = if (expected != null and expected.?.* == .result) expected.?.result.err else null;
            const inner = try self.checkExpr(args[0].value, exp_err);
            const err_ty = exp_err orelse try self.finalizeInferredType(args[0].span, inner);
            if (exp_err) |ee| try self.checkAssignmentValue(args[0].span, ee, inner);
            return .{ .ty = try self.allocTy(.{ .result = .{ .ok = exp_ok orelse try self.allocTy(.err), .err = err_ty } }), .range = null };
        }
        for (self.adt_defs.items, 0..) |adt_def, aidx| {
            if (self.module_slices.len > 0 and adt_def.module_id != self.current_module_id and !adt_def.is_pub) continue;
            for (adt_def.variants) |v| {
                if (std.mem.eql(u8, v.name, cname)) {
                    for (args, 0..) |arg, ai| {
                        const exp_ft: ?*const Ty = if (ai < v.field_types.len) v.field_types[ai] else null;
                        const ar = try self.checkExpr(arg.value, exp_ft);
                        if (exp_ft) |ft| try self.checkAssignmentValue(arg.span, ft, ar);
                    }
                    return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
                }
            }
        }
    }

    // Handle qualified constructors `Status.Moving(...)`, `v2.Status.Moving(...)`, `v2.Moving(...)`.
    if (callee.* == .field and callee.field.target.* == .field and callee.field.target.field.target.* == .ident) {
        const mod_alias = callee.field.target.field.target.ident.slice(self.source);
        const adt_name = callee.field.target.field.name.slice(self.source);
        const var_name = callee.field.name.slice(self.source);
        if (self.resolveImportedModule(self.current_module_id, mod_alias)) |target_mod| {
            if (self.findADTInModule(target_mod, adt_name)) |aidx| {
                if (!self.adt_defs.items[aidx].is_pub and target_mod != self.current_module_id) {
                    self.addError(.visibility_error, callee.field.target.field.name, "ADT type is private in imported module");
                }
                for (self.adt_defs.items[aidx].variants) |v| {
                    if (std.mem.eql(u8, v.name, var_name)) {
                        for (args, 0..) |arg, ai| {
                            const exp_ft: ?*const Ty = if (ai < v.field_types.len) v.field_types[ai] else null;
                            const ar = try self.checkExpr(arg.value, exp_ft);
                            if (exp_ft) |ft| try self.checkAssignmentValue(arg.span, ft, ar);
                        }
                        return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
                    }
                }
            }
        }
    }
    if (callee.* == .field and callee.field.target.* == .ident and self.lookupVar(callee.field.target.ident.slice(self.source)) == null) {
        const mod_alias = callee.field.target.ident.slice(self.source);
        const var_name = callee.field.name.slice(self.source);
        if (self.resolveImportedModule(self.current_module_id, mod_alias)) |target_mod| {
            for (self.adt_defs.items, 0..) |adt_def, aidx| {
                if (adt_def.module_id != target_mod) continue;
                for (adt_def.variants) |v| {
                    if (std.mem.eql(u8, v.name, var_name)) {
                        if (!adt_def.is_pub and target_mod != self.current_module_id) {
                            self.addError(.visibility_error, callee.field.name, "ADT variant is private in imported module");
                        }
                        for (args, 0..) |arg, ai| {
                            const exp_ft: ?*const Ty = if (ai < v.field_types.len) v.field_types[ai] else null;
                            const ar = try self.checkExpr(arg.value, exp_ft);
                            if (exp_ft) |ft| try self.checkAssignmentValue(arg.span, ft, ar);
                        }
                        return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
                    }
                }
            }
        }
    }
    if (callee.* == .field and callee.field.target.* == .upper_ident) {
        const adt_name = callee.field.target.upper_ident.slice(self.source);
        const var_name = callee.field.name.slice(self.source);
        if (self.resolveVisibleADTIndex(adt_name, callee.field.target.upper_ident)) |aidx| {
            for (self.adt_defs.items[aidx].variants) |v| {
                if (std.mem.eql(u8, v.name, var_name)) {
                    for (args, 0..) |arg, ai| {
                        const exp_ft: ?*const Ty = if (ai < v.field_types.len) v.field_types[ai] else null;
                        const ar = try self.checkExpr(arg.value, exp_ft);
                        if (exp_ft) |ft| try self.checkAssignmentValue(arg.span, ft, ar);
                    }
                    return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
                }
            }
            for (args) |arg| _ = try self.checkExpr(arg.value, null);
            return .{ .ty = try self.allocTy(.{ .adt = aidx }), .range = null };
        }
    }

    const saved_callee_sc = self.in_scoped_callback_arg;
    if (callee.* == .lambda and !callee.lambda.is_once) self.in_scoped_callback_arg = true;
    const callee_res = try self.checkExpr(callee, null);
    self.in_scoped_callback_arg = saved_callee_sc;
    if (callee_res.ty.* == .fn_ty) {
        const ft = callee_res.ty.fn_ty;
        if (callee.* == .ident and ft.is_once) {
            if (self.lookupVar(callee.ident.slice(self.source))) |vb| {
                vb.moved = true;
            }
        }
        const recv_off: usize = if (piped_recv != null) 1 else 0;
        if (piped_recv) |pr| {
            if (ft.params.len > 0) try self.checkAssignmentValue(span, ft.params[0], pr);
            if (args.len + recv_off != ft.params.len) {
                self.addError(.type_mismatch, span, "wrong number of arguments in call");
            }
        } else if (args.len != ft.params.len) {
            try checkIsoCallArgs(self, span, ft.params, args);
            return .{ .ty = ft.ret, .range = ft.ret.rangeOf() };
        }
        for (args, 0..) |arg, ai| {
            const pidx = ai + recv_off;
            const exp_p: ?*const Ty = if (pidx < ft.params.len) ft.params[pidx] else null;
            const ar = try self.checkExpr(arg.value, exp_p);
            if (exp_p) |ep| {
                if (!ep.isCopyable() and arg.value.* == .ident) {
                    if (self.lookupVar(arg.value.ident.slice(self.source))) |vb| {
                        if (ep.* != .view and ep.* != .slice and ep.* != .path_borrow) vb.moved = true;
                    }
                }
                try self.checkAssignmentValue(arg.span, ep, ar);
            }
        }
        return .{ .ty = ft.ret, .range = ft.ret.rangeOf() };
    }
    if (callee_res.ty.* != .err) {
        self.addError(.type_mismatch, callee.getSpan(), "cannot call a non-function value");
    }

    for (args) |arg| {
        _ = try self.checkExpr(arg.value, null);
    }
    return .{ .ty = try self.allocTy(.err), .range = null };
}

/// Pool(T) is a compiler supplied affine container. Its surface operations
/// are checked here and retained for the backend in the same way as the
/// standard dynamic container intrinsics.
pub fn tryCheckPoolIntrinsicCall(
    self: *Analyzer,
    call_expr: *const ast.Expr,
    span: ast.Span,
    callee: *const ast.Expr,
    args: []const ast.CallArg,
    piped_recv: ?ExprResult,
    piped_recv_expr: ?*const ast.Expr,
    expected: ?*const Ty,
) std.mem.Allocator.Error!?ExprResult {
    const method = switch (callee.*) {
        .field => |field| field.name.slice(self.source),
        .ident => |name| name.slice(self.source),
        else => return null,
    };
    const u64_ty = try self.allocTy(.{ .int = .{ .signed = false, .bits = 64 } });
    const bool_ty = try self.allocTy(.bool);

    // The constructor gets its payload type from the destination annotation.
    const field_target = if (callee.* == .field) callee.field.target else null;
    const is_pool_constructor = if (field_target) |target| if (target.* == .call) blk: {
        const ctor = target.call.callee;
        break :blk switch (ctor.*) {
            .ident => std.mem.eql(u8, ctor.ident.slice(self.source), "Pool"),
            .upper_ident => std.mem.eql(u8, ctor.upper_ident.slice(self.source), "Pool"),
            else => false,
        };
    } else false else false;
    if (is_pool_constructor) {
        if (!std.mem.eql(u8, method, "with_capacity")) return null;
        const annotated_ty = expected orelse {
            self.addError(.type_mismatch, span, "Pool(T).with_capacity needs an annotated Pool(T) destination");
            return .{ .ty = try self.allocTy(.err), .range = null };
        };
        const pool_ty = poolPayloadType(annotated_ty) orelse {
            self.addError(.type_mismatch, span, "Pool(T).with_capacity destination must be Pool(T) or Result(Pool(T), PoolError)");
            return .{ .ty = try self.allocTy(.err), .range = null };
        };
        if (args.len != 1) {
            self.addError(.type_mismatch, span, "Pool(T).with_capacity expects one capacity argument");
            return .{ .ty = try self.allocTy(.err), .range = null };
        }
        const cap = try self.checkExpr(args[0].value, null);
        try self.checkAssignmentValue(args[0].span, u64_ty, cap);
        const err_ty = try poolErrorType(self, callee);
        const result_ty = try self.allocTy(.{ .result = .{ .ok = pool_ty, .err = err_ty } });
        if (annotated_ty.* == .result and !annotated_ty.eql(result_ty.*)) {
            self.addError(.type_mismatch, span, "Pool(T).with_capacity result error type must be pool.PoolError");
        }
        try self.pool_intrinsic_calls.put(self.alloc, call_expr, .{
            .operation = .with_capacity,
            .pool_ty = pool_ty,
            .payload_ty = pool_ty.pool.elem_ty,
        });
        return .{ .ty = result_ty, .range = null };
    }

    if (std.mem.eql(u8, method, "with_capacity") and piped_recv == null) {
        const annotated_ty = expected orelse {
            self.addError(.type_mismatch, span, "pool.with_capacity needs an annotated Pool(T) destination");
            return .{ .ty = try self.allocTy(.err), .range = null };
        };
        const pool_ty = poolPayloadType(annotated_ty) orelse {
            self.addError(.type_mismatch, span, "pool.with_capacity expects one capacity argument and a Pool(T) or Result(Pool(T), PoolError) destination");
            return .{ .ty = try self.allocTy(.err), .range = null };
        };
        if (args.len != 1) {
            self.addError(.type_mismatch, span, "pool.with_capacity expects one capacity argument");
            return .{ .ty = try self.allocTy(.err), .range = null };
        }
        const cap = try self.checkExpr(args[0].value, null);
        try self.checkAssignmentValue(args[0].span, u64_ty, cap);
        const err_ty = try poolErrorType(self, callee);
        const result_ty = try self.allocTy(.{ .result = .{ .ok = pool_ty, .err = err_ty } });
        if (annotated_ty.* == .result and !annotated_ty.eql(result_ty.*)) {
            self.addError(.type_mismatch, span, "pool.with_capacity result error type must be pool.PoolError");
        }
        try self.pool_intrinsic_calls.put(self.alloc, call_expr, .{ .operation = .with_capacity, .pool_ty = pool_ty, .payload_ty = pool_ty.pool.elem_ty });
        return .{ .ty = result_ty, .range = null };
    }

    const recv_offset: usize = if (piped_recv != null) 0 else 1;
    if (piped_recv == null and args.len == 0) return null;
    const recv_expr = piped_recv_expr orelse args[0].value;
    const receiver = piped_recv orelse try self.checkExpr(args[0].value, null);
    const receiver_ty = switch (receiver.ty.*) {
        .view => receiver.ty.view.target,
        .path_borrow => receiver.ty.path_borrow.base,
        else => receiver.ty,
    };
    if (receiver_ty.* != .pool) return null;
    const pool_ty = receiver_ty;
    const payload_ty = pool_ty.pool.elem_ty;
    const identity_ty = try self.allocTy(.{ .hkt_app = .{ .ctor = "AethelIdentity", .arg = payload_ty } });

    if (std.mem.eql(u8, method, "deinit")) {
        self.addError(.type_mismatch, span, "Pool storage is cleaned up automatically; explicit deinit is not supported");
        return .{ .ty = try self.allocTy(.err), .range = null };
    }

    if (std.mem.eql(u8, method, "spawn")) {
        _ = try self.checkDynamicContainerMut(span, recv_expr, false);
        if (args.len != recv_offset + 1) {
            self.addError(.type_mismatch, span, "Pool.spawn expects one payload argument");
            return .{ .ty = try self.allocTy(.err), .range = null };
        }
        const payload = try self.checkExpr(args[recv_offset].value, payload_ty);
        try self.checkAssignmentValue(args[recv_offset].span, payload_ty, payload);
        const err_ty = if (callee.* == .field and callee.field.target.* == .ident) blk: {
            const module_alias = callee.field.target.ident.slice(self.source);
            if (self.resolveImportedModule(self.current_module_id, module_alias)) |pool_module| {
                if (self.findADTInModule(pool_module, "PoolError")) |pool_error| {
                    break :blk try self.allocTy(.{ .adt = pool_error });
                }
            }
            break :blk try self.allocTy(.unit);
        } else try self.allocTy(.unit);
        const result_ty = try self.allocTy(.{ .result = .{ .ok = identity_ty, .err = err_ty } });
        try self.pool_intrinsic_calls.put(self.alloc, call_expr, .{ .operation = .spawn, .pool_ty = pool_ty, .payload_ty = payload_ty, .receiver_is_mutable = true });
        return .{ .ty = result_ty, .range = null };
    }

    if (std.mem.eql(u8, method, "despawn")) {
        _ = try self.checkDynamicContainerMut(span, recv_expr, false);
        if (args.len != recv_offset + 1) {
            self.addError(.type_mismatch, span, "Pool.despawn expects one identity argument");
            return .{ .ty = try self.allocTy(.err), .range = null };
        }
        const id = try self.checkExpr(args[recv_offset].value, identity_ty);
        try self.checkAssignmentValue(args[recv_offset].span, identity_ty, id);
        try self.pool_intrinsic_calls.put(self.alloc, call_expr, .{ .operation = .despawn, .pool_ty = pool_ty, .payload_ty = payload_ty, .receiver_is_mutable = true });
        return .{ .ty = try self.allocTy(.{ .option = payload_ty }), .range = null };
    }

    if (std.mem.eql(u8, method, "get") or std.mem.eql(u8, method, "lookup")) {
        if (args.len != recv_offset + 1) {
            self.addError(.type_mismatch, span, "Pool.get expects one identity argument");
            return .{ .ty = try self.allocTy(.err), .range = null };
        }
        const id = try self.checkExpr(args[recv_offset].value, identity_ty);
        try self.checkAssignmentValue(args[recv_offset].span, identity_ty, id);
        try self.pool_intrinsic_calls.put(self.alloc, call_expr, .{ .operation = .get, .pool_ty = pool_ty, .payload_ty = payload_ty });
        return .{ .ty = try self.allocTy(.{ .option = payload_ty }), .range = null };
    }
    if (std.mem.eql(u8, method, "contains")) {
        if (args.len != recv_offset + 1) {
            self.addError(.type_mismatch, span, "Pool.contains expects one identity argument");
            return .{ .ty = try self.allocTy(.err), .range = null };
        }
        const id = try self.checkExpr(args[recv_offset].value, identity_ty);
        try self.checkAssignmentValue(args[recv_offset].span, identity_ty, id);
        try self.pool_intrinsic_calls.put(self.alloc, call_expr, .{ .operation = .contains, .pool_ty = pool_ty, .payload_ty = payload_ty });
        return .{ .ty = bool_ty, .range = null };
    }
    if (std.mem.eql(u8, method, "len") and args.len == recv_offset) {
        try self.pool_intrinsic_calls.put(self.alloc, call_expr, .{ .operation = .len, .pool_ty = pool_ty, .payload_ty = payload_ty });
        return .{ .ty = u64_ty, .range = null };
    }
    return null;
}

fn poolPayloadType(ty: *const Ty) ?*const Ty {
    return switch (ty.*) {
        .pool => ty,
        .result => if (ty.result.ok.* == .pool) ty.result.ok else null,
        else => null,
    };
}

fn poolErrorType(self: *Analyzer, callee: *const ast.Expr) std.mem.Allocator.Error!*const Ty {
    var module_id: ?usize = null;
    if (callee.* == .field and callee.field.target.* == .ident) {
        module_id = self.resolveImportedModule(self.current_module_id, callee.field.target.ident.slice(self.source));
    }
    const adt_id = if (module_id) |mid|
        self.findADTInModule(mid, "PoolError") orelse self.findADTIndex("PoolError")
    else
        self.findADTIndex("PoolError");
    if (adt_id) |id| return try self.allocTy(.{ .adt = id });
    self.addError(.type_mismatch, callee.getSpan(), "pool.PoolError is unavailable; import std/pool as pool");
    return try self.allocTy(.err);
}


pub fn combineBinary(
    self: *Analyzer,
    span: ast.Span,
    op: ast.BinaryOp,
    lr: ExprResult,
    rr: ExprResult,
    expected: ?*const Ty,
) std.mem.Allocator.Error!ExprResult {
    switch (op) {
        .eq, .ne, .lt, .le, .gt, .ge, .and_op, .or_op => {
            return .{ .ty = try self.allocTy(.bool), .range = null };
        },
        .concat => {
            return .{ .ty = try self.allocTy(.string), .range = null };
        },
        .range, .range_eq => {
            const r1 = lr.range orelse lr.ty.rangeOf();
            const r2 = rr.range orelse rr.ty.rangeOf();
            if (r1 != null and r2 != null) {
                const jr = r1.?.join(r2.?);
                if (int_range.inferIntegerType(jr)) |it| {
                    return .{
                        .ty = try self.allocTy(.{ .int_range = .{ .range = jr, .synthesized = it } }),
                        .range = jr,
                    };
                }
                return .{ .ty = expected orelse lr.ty, .range = jr };
            }
            return .{ .ty = expected orelse lr.ty, .range = lr.range };
        },
        .add_sat, .sub_sat, .mul_sat, .add_wrap, .sub_wrap, .mul_wrap => {
            // Saturating and wrapping operators are always total: pick lhs integer type or expected!
            const target_ty = if (expected != null and expected.?.isInteger() != null)
                expected.?
            else if (lr.ty.isInteger() != null)
                lr.ty
            else
                rr.ty;
            var res_range = target_ty.rangeOf();
            if ((op == .add_sat or op == .sub_sat) and res_range != null and res_range.? == .bounded) {
                const r1 = lr.range orelse lr.ty.rangeOf();
                const r2 = rr.range orelse rr.ty.rangeOf();
                if (r1 != null and r2 != null and r1.? == .bounded and r2.? == .bounded) {
                    const raw = if (op == .add_sat) r1.?.add(r2.?) else r1.?.sub(r2.?);
                    if (raw != null and raw.? == .bounded) {
                        const tb = res_range.?.bounded;
                        const rb = raw.?.bounded;
                        res_range = .{ .bounded = .{
                            .lo = @min(tb.hi, @max(tb.lo, rb.lo)),
                            .hi = @min(tb.hi, @max(tb.lo, rb.hi)),
                        } };
                    }
                }
            }
            return .{ .ty = target_ty, .range = res_range };
        },
        .div_checked, .rem_checked => {
            if (lr.ty.* == .f32 or lr.ty.* == .f64 or rr.ty.* == .f32 or rr.ty.* == .f64) {
                self.addError(.type_mismatch, span, "'/?' and '%?' require integer operands");
                return .{ .ty = try self.allocTy(.err), .range = null };
            }
            const r1 = lr.range orelse lr.ty.rangeOf();
            const r2 = rr.range orelse rr.ty.rangeOf();
            var inner_it: ?IntType = null;
            if (expected) |exp| {
                if (exp.* == .option) {
                    if (exp.option.isInteger()) |eit| {
                        if (r1 != null and r2 != null and r1.?.fitsType(eit) and r2.?.fitsType(eit)) {
                            inner_it = eit;
                        }
                    }
                }
            }
            if (inner_it == null and r1 != null and r2 != null) {
                inner_it = int_range.inferIntegerType(r1.?.join(r2.?));
            }
            const final_it = inner_it orelse blk: {
                const li = lr.ty.isInteger();
                const ri = rr.ty.isInteger();
                if (li != null and ri != null) {
                    const signed = li.?.signed or ri.?.signed;
                    const a_need: u16 = if (signed and !li.?.signed) @min(lexer.max_int_bits, li.?.bits +| 1) else li.?.bits;
                    const b_need: u16 = if (signed and !ri.?.signed) @min(lexer.max_int_bits, ri.?.bits +| 1) else ri.?.bits;
                    break :blk IntType{ .signed = signed, .bits = @max(a_need, b_need) };
                }
                break :blk li orelse ri orelse IntType{ .signed = false, .bits = 64 };
            };
            const inner_ty = try self.allocTy(.{ .int = final_it });
            return .{ .ty = try self.allocTy(.{ .option = inner_ty }), .range = null };
        },
        .add, .sub, .mul, .div, .rem, .bit_or, .bit_xor, .bit_and, .shl, .shr => {
            if (lr.ty.* == .f32 or lr.ty.* == .f64 or rr.ty.* == .f32 or rr.ty.* == .f64) {
                const joined = try self.joinLosslessScalarTy(lr.ty, rr.ty);
                if (joined == null) {
                    self.addError(.type_mismatch, span, "cannot implicitly mix float with integer exceeding exact float precision; use explicit 'as f32' or 'as f64'");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                }
                return .{ .ty = joined.?, .range = null };
            }
            const r1 = lr.range orelse lr.ty.rangeOf();
            const r2 = rr.range orelse rr.ty.rangeOf();
            if (r1 != null and r2 != null) {
                const out_range: ?IntRange = switch (op) {
                    .add => r1.?.add(r2.?),
                    .sub => r1.?.sub(r2.?),
                    .mul => r1.?.mul(r2.?),
                    .div, .rem => blk: {
                        if (!r2.?.excludesZero()) {
                            self.addError(.potential_overflow, span, "division or remainder by a divisor whose range includes 0; guard with '!= 0' / '> 0' or use '/?' / '%?'");
                            return .{ .ty = try self.allocTy(.err), .range = null };
                        }
                        break :blk if (op == .div) r1.?.div(r2.?) else r1.?.rem(r2.?);
                    },
                    .shl, .shr => blk: {
                        if (r2.? != .bounded or r2.?.bounded.lo < 0 or r2.?.bounded.hi >= lexer.max_int_bits) {
                            self.addError(.invalid_int_range, span, "shift amount must be proven non-negative and less than 65535");
                            return .{ .ty = try self.allocTy(.err), .range = null };
                        }
                        break :blk if (op == .shl) r1.?.shl(r2.?) else r1.?.shr(r2.?);
                    },
                    .bit_and, .bit_or, .bit_xor => blk: {
                        const operation_type = int_range.inferIntegerType(r1.?.join(r2.?)) orelse break :blk null;
                        if (!r1.?.fitsType(operation_type) or !r2.?.fitsType(operation_type)) break :blk null;
                        const bit_op: IntRange.BitwiseOp = switch (op) {
                            .bit_and => .bit_and,
                            .bit_or => .bit_or,
                            .bit_xor => .bit_xor,
                            else => unreachable,
                        };
                        break :blk r1.?.bitwise(r2.?, bit_op, operation_type);
                    },
                    else => unreachable,
                };
                if (out_range == null) {
                    self.addError(.width_exceeded, span, "arithmetic interval exceeds maximum supported bit width (65535 bits)");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                }
                const inferred = int_range.inferIntegerType(out_range.?) orelse {
                    self.addError(.width_exceeded, span, "synthesized integer width exceeds 65535 bits");
                    return .{ .ty = try self.allocTy(.err), .range = null };
                };
                return .{
                    .ty = try self.allocTy(.{ .int_range = .{ .range = out_range.?, .synthesized = inferred } }),
                    .range = out_range,
                };
            }
            return .{ .ty = lr.ty, .range = lr.range };
        },
        .pipe => unreachable,
    }
}


pub fn isTraitDispatchableScalarTarget(ty: *const Ty) bool {
    return switch (ty.*) {
        .type_var, .record, .adt, .applied => true,
        else => false,
    };
}


pub fn resolveNumeralFromInt(
    self: *Analyzer,
    expr: *const ast.Expr,
    span: ast.Span,
    mag: u128,
    negative: bool,
    target_ty: *const Ty,
) std.mem.Allocator.Error!?*const Ty {
    const tidx = self.resolveVisibleTraitIndex("FromInt", span) orelse return null;
    const i32_ty = int_range.IntType{ .signed = true, .bits = 32 };
    const fits = if (negative) int_range.fitsSignedNegated(mag, i32_ty) else int_range.fitsNonNeg(mag, i32_ty);
    if (!fits) {
        self.addError(.literal_out_of_range, span, "integer literal exceeds FromInt(i32) range");
        return target_ty;
    }
    if (self.resolveTraitWitness(tidx, &.{target_ty}, &.{null}, span, true)) |w| {
        try self.numeral_trait_resolutions.put(self.alloc, expr, w);
    }
    return target_ty;
}


fn resolveGenericComparison(
    self: *Analyzer,
    expr: *const ast.Expr,
    span: ast.Span,
    op: ast.BinaryOp,
    left: *const Ty,
    right: *const Ty,
) std.mem.Allocator.Error!void {
    if (!left.eql(right.*)) {
        self.addError(.type_mismatch, span, "comparison operands must have the same generic type");
        return;
    }
    const equality = op == .eq or op == .ne;
    const trait_name = if (equality) "Eq" else "Ord";
    const method_name = if (equality) "eq" else "compare";
    const trait_idx = self.resolveVisibleTraitIndex(trait_name, span) orelse {
        self.addError(.type_mismatch, span, if (equality)
            "generic equality requires an Eq constraint"
        else
            "generic ordering requires an Ord constraint");
        return;
    };
    const trait = self.trait_defs.items[trait_idx];
    for (trait.methods) |method| {
        if (!std.mem.eql(u8, method.name, method_name)) continue;
        if (trait.params.len != 1 or trait.params[0].arity != 0 or method.params.len != 2 or
            method.type_params.len != 0 or
            method.params[0].* != .type_var or method.params[1].* != .type_var or
            !std.mem.eql(u8, method.params[0].type_var, trait.params[0].name) or
            !std.mem.eql(u8, method.params[1].type_var, trait.params[0].name) or
            !(if (equality) method.ret.* == .bool else hasOrderingVariants(self, method.ret))) break;

        const witness = self.resolveTraitWitness(trait_idx, &.{left}, &.{null}, span, true) orelse return;
        try self.call_trait_resolutions.put(self.alloc, expr, .{
            .kind = .{ .trait_method = .{ .method_name = method_name, .witness = witness } },
            .witnesses = &.{},
            .type_args = &.{},
        });
        return;
    }
    self.addError(.type_mismatch, span, "comparison trait has an invalid method signature");
}

fn hasOrderingVariants(self: *const Analyzer, ty: *const Ty) bool {
    if (ty.* != .adt) return false;
    const variants = self.adt_defs.items[ty.adt].variants;
    if (variants.len != 3) return false;
    for ([_][]const u8{ "Lt", "Eq", "Gt" }) |name| {
        for (variants) |variant| {
            if (variant.field_types.len == 0 and std.mem.eql(u8, variant.name, name)) break;
        } else return false;
    }
    return true;
}

pub fn resolveNumericTraitByName(
    self: *Analyzer,
    expr: ?*const ast.Expr,
    span: ast.Span,
    trait_name: []const u8,
    method_name: []const u8,
    target_ty: *const Ty,
) std.mem.Allocator.Error!?CallTraitResolution {
    const tidx = self.resolveVisibleTraitIndex(trait_name, span) orelse return null;
    const w = self.resolveTraitWitness(tidx, &.{target_ty}, &.{null}, span, true) orelse return null;
    const ctr = CallTraitResolution{
        .kind = .{ .trait_method = .{ .method_name = method_name, .witness = w } },
        .witnesses = &.{},
        .type_args = &.{},
    };
    if (expr) |e| {
        try self.call_trait_resolutions.put(self.alloc, e, ctr);
    }
    return ctr;
}


pub fn resolveNumericOpTrait(
    self: *Analyzer,
    expr: ?*const ast.Expr,
    span: ast.Span,
    op: ast.BinaryOp,
    target_ty: *const Ty,
) std.mem.Allocator.Error!?CallTraitResolution {
    return switch (op) {
        .add => try self.resolveNumericTraitByName(expr, span, "Semiring", "add", target_ty),
        .mul => try self.resolveNumericTraitByName(expr, span, "Semiring", "mul", target_ty),
        .sub => try self.resolveNumericTraitByName(expr, span, "Ring", "sub", target_ty),
        .div => try self.resolveNumericTraitByName(expr, span, "Field", "div", target_ty),
        else => null,
    };
}


pub fn isNumericLiteralExpr(expr: *const ast.Expr) bool {
    return switch (expr.*) {
        .int_lit, .float_lit => true,
        .unary => |u| u.op == .neg and (u.operand.* == .int_lit or u.operand.* == .float_lit),
        else => false,
    };
}


pub fn invertCmpOp(op: ast.BinaryOp) ?ast.BinaryOp {
    return switch (op) {
        .lt => .ge,
        .le => .gt,
        .gt => .le,
        .ge => .lt,
        .eq => .ne,
        .ne => .eq,
        else => null,
    };
}


pub fn flipCmpOp(op: ast.BinaryOp) ?ast.BinaryOp {
    return switch (op) {
        .lt => .gt,
        .le => .ge,
        .gt => .lt,
        .ge => .le,
        .eq => .eq,
        .ne => .ne,
        else => null,
    };
}


pub fn narrowByCmp(cur: IntRange, op: ast.BinaryOp, bound: i128) ?IntRange {
    return switch (op) {
        .le => cur.narrowUpper(bound),
        .lt => if (bound > std.math.minInt(i128)) cur.narrowUpper(bound - 1) else null,
        .ge => cur.narrowLower(bound),
        .gt => if (bound < std.math.maxInt(i128)) cur.narrowLower(bound + 1) else null,
        .eq => if (cur.narrowLower(bound)) |c1| c1.narrowUpper(bound) else null,
        .ne => if (cur == .bounded and cur.bounded.lo == bound and cur.bounded.lo < cur.bounded.hi)
            cur.narrowLower(bound + 1)
        else if (cur == .bounded and cur.bounded.hi == bound and cur.bounded.lo < cur.bounded.hi)
            cur.narrowUpper(bound - 1)
        else
            null,
        else => null,
    };
}


pub fn markHotFieldsSince(self: *Analyzer, ridx: usize, acc_start: usize) void {
    if (self.current_accesses) |al| {
        for (al.items[acc_start..]) |acc| {
            if (acc.record_idx != null and acc.record_idx.? == ridx and acc.field_idx != null) {
                const fi = acc.field_idx.?;
                if (fi < self.record_defs.items[ridx].hot_fields.len) {
                    self.record_defs.items[ridx].hot_fields[fi] = true;
                }
            }
        }
    }
}


pub fn isSimdFieldTy(ty: *const Ty) bool {
    return switch (ty.*) {
        .f32, .f64 => true,
        .int => |it| it.bits == 8 or it.bits == 16 or it.bits == 32 or it.bits == 64,
        .int_range => |ir| ir.synthesized.bits == 8 or ir.synthesized.bits == 16 or ir.synthesized.bits == 32 or ir.synthesized.bits == 64,
        else => false,
    };
}


pub fn isSimdCmpOp(op: ast.BinaryOp) bool {
    return switch (op) {
        .eq, .ne, .lt, .le, .gt, .ge => true,
        else => false,
    };
}


pub fn isSimdCmpExpr(self: *const Analyzer, ridx: usize, elem_param: []const u8, cond: *const ast.Expr) bool {
    if (cond.* != .binary) return false;
    const b = cond.binary;
    if (!isSimdCmpOp(b.op)) return false;
    return self.isSimdVectorExpr(ridx, elem_param, b.left) and
        self.isSimdVectorExpr(ridx, elem_param, b.right);
}


pub fn isSimdVectorExpr(self: *const Analyzer, ridx: usize, elem_param: []const u8, expr: *const ast.Expr) bool {
    return switch (expr.*) {
        .int_lit, .float_lit => true,
        .ident => |sp| !std.mem.eql(u8, sp.slice(self.source), elem_param),
        .unary => |u| (u.op == .neg) and self.isSimdVectorExpr(ridx, elem_param, u.operand),
        .binary => |b| switch (b.op) {
            .add, .sub, .mul, .div => self.isSimdVectorExpr(ridx, elem_param, b.left) and
                self.isSimdVectorExpr(ridx, elem_param, b.right),
            else => false,
        },
        .field => |fld| blk: {
            if (fld.target.* != .ident) break :blk false;
            if (!std.mem.eql(u8, fld.target.ident.slice(self.source), elem_param)) break :blk false;
            const fi = self.findRecordField(ridx, fld.name.slice(self.source)) orelse break :blk false;
            break :blk isSimdFieldTy(self.record_defs.items[ridx].fields[fi].ty);
        },
        .if_expr => |ie| blk: {
            const eb = ie.else_branch orelse break :blk false;
            if (eb.* != .block) break :blk false;
            if (ie.then_block.stmts.len != 0 or ie.then_block.tail == null) break :blk false;
            if (eb.block.stmts.len != 0 or eb.block.tail == null) break :blk false;
            break :blk self.isSimdCmpExpr(ridx, elem_param, ie.cond) and
                self.isSimdVectorExpr(ridx, elem_param, ie.then_block.tail.?) and
                self.isSimdVectorExpr(ridx, elem_param, eb.block.tail.?);
        },
        .cast => |c| self.isSimdVectorExpr(ridx, elem_param, c.expr),
        else => false,
    };
}


pub fn isSimdAssignStmt(self: *const Analyzer, ridx: usize, elem_param: []const u8, st: ast.Stmt, allow_ident_target: bool) ?bool {
    if (st != .assign_stmt) return null;
    const asg = st.assign_stmt;
    switch (asg.op) {
        .assign, .add_assign, .sub_assign, .mul_assign, .div_assign => {},
        else => return null,
    }
    if (!self.isSimdVectorExpr(ridx, elem_param, asg.value)) return null;
    if (asg.target.* == .field) {
        const fld = asg.target.field;
        if (fld.target.* != .ident) return null;
        if (!std.mem.eql(u8, fld.target.ident.slice(self.source), elem_param)) return null;
        const fi = self.findRecordField(ridx, fld.name.slice(self.source)) orelse return null;
        if (!isSimdFieldTy(self.record_defs.items[ridx].fields[fi].ty)) return null;
        return true;
    }
    if (allow_ident_target and asg.target.* == .ident) return false;
    return null;
}


pub fn isSimdIfExpr(self: *const Analyzer, ridx: usize, elem_param: []const u8, ie: anytype) ?bool {
    if (!self.isSimdCmpExpr(ridx, elem_param, ie.cond)) return null;
    if (ie.then_block.tail != null or ie.then_block.stmts.len == 0) return null;
    var has_field_write = false;
    for (ie.then_block.stmts) |tst| {
        const wf = self.isSimdAssignStmt(ridx, elem_param, tst, false) orelse return null;
        if (wf) has_field_write = true;
    }
    if (ie.else_branch) |eb| {
        if (eb.* != .block or eb.block.tail != null or eb.block.stmts.len == 0) return null;
        for (eb.block.stmts) |est| {
            const wf = self.isSimdAssignStmt(ridx, elem_param, est, false) orelse return null;
            if (wf) has_field_write = true;
        }
    }
    return has_field_write;
}


pub fn isSimdVectorizableLambda(self: *const Analyzer, ridx: usize, elem_param: []const u8, body: *const ast.Block) bool {
    if (body.stmts.len == 0 and body.tail == null) return false;
    var has_field_write = false;
    for (body.stmts) |st| {
        switch (st) {
            .let_stmt => |ls| {
                if (ls.pattern.* != .ident) return false;
                if (!self.isSimdVectorExpr(ridx, elem_param, ls.value)) return false;
            },
            .assign_stmt => {
                const wf = self.isSimdAssignStmt(ridx, elem_param, st, true) orelse return false;
                if (wf) has_field_write = true;
            },
            .expr_stmt => |es| {
                if (es.expr.* != .if_expr) return false;
                const wf = self.isSimdIfExpr(ridx, elem_param, es.expr.if_expr) orelse return false;
                if (wf) has_field_write = true;
            },
            else => return false,
        }
    }
    if (body.tail) |tail| {
        if (tail.* != .if_expr) return false;
        const wf = self.isSimdIfExpr(ridx, elem_param, tail.if_expr) orelse return false;
        if (wf) has_field_write = true;
    }
    return has_field_write;
}


pub fn evalIntervalPredicate(self: *Analyzer, expr: *const ast.Expr, has_symbolic_guard: bool) std.mem.Allocator.Error!IntervalTruth {
    if (expr.* != .binary) return .unknown;
    const b = expr.binary;
    const lres = try self.checkExpr(b.left, null);
    const rres = try self.checkExpr(b.right, null);
    const lr = lres.range orelse lres.ty.rangeOf() orelse return .unknown;
    const rr = rres.range orelse rres.ty.rangeOf() orelse return .unknown;
    if (lr != .bounded or rr != .bounded) return .unknown;

    const lb = lr.bounded;
    const rb = rr.bounded;
    const one_side_const = (lb.lo == lb.hi) or (rb.lo == rb.hi);
    const raw: IntervalTruth = switch (b.op) {
        .le => if (lb.hi <= rb.lo) .always_true else if (lb.lo > rb.hi) .always_false else .can_fail,
        .lt => if (lb.hi < rb.lo) .always_true else if (lb.lo >= rb.hi) .always_false else .can_fail,
        .ge => if (lb.lo >= rb.hi) .always_true else if (lb.hi < rb.lo) .always_false else .can_fail,
        .gt => if (lb.lo > rb.hi) .always_true else if (lb.hi <= rb.lo) .always_false else .can_fail,
        .eq => if (lb.lo == lb.hi and rb.lo == rb.hi and lb.lo == rb.lo) .always_true else if (lb.hi < rb.lo or rb.hi < lb.lo) .always_false else .unknown,
        else => .unknown,
    };
    if (raw == .can_fail and (has_symbolic_guard or !one_side_const)) {
        return .unknown;
    }
    return raw;
}

/// Check whether a pattern binds/matches an integer literal or range.
pub fn isIntegerPattern(pattern: *const ast.Pattern) bool {
return switch (pattern.*) {
    .literal => |literal| literal.tok.tag == .int_literal,
    .range => |range| isIntegerPattern(range.lo) and isIntegerPattern(range.hi),
    .or_pat => |alternatives| blk: {
        for (alternatives.alternatives) |p| {
            if (isIntegerPattern(p)) break :blk true;
        }
        break :blk false;
    },
    else => false,
    };
}

/// Check whether any `case` arm uses an integer pattern at `index`.
pub fn hasIntegerPattern(arms: []const ast.CaseArm, index: usize) bool {
    for (arms) |arm| {
        for (arm.alternatives) |alt| {
            if (index < alt.len and isIntegerPattern(alt[index])) return true;
        }
    }
    return false;
}

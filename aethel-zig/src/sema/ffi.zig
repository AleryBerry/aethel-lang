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
const ReturnField = analyzer_mod.ReturnField;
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
const IntervalTruth = traits_mod.IntervalTruth;

pub fn isFlatCABIScalarOrRecord(self: *Analyzer, span: ast.Span, ty: *const Ty, depth: u8) bool {
    if (depth > 8) return false;
    return switch (ty.*) {
        .bool, .f32, .f64, .opaque_ty, .err => true,
        .int => |it| blk: {
            if (it.bits != 8 and it.bits != 16 and it.bits != 32 and it.bits != 64 and it.bits != 128) {
                self.addError(.invalid_ffi_type, span, "Rust FFI scalar integer must be ABI byte width (8, 16, 32, 64, or 128 bits)");
                break :blk false;
            }
            break :blk true;
        },
        .int_range => {
            self.addError(.invalid_ffi_type, span, "Rust FFI flat struct forbids sub-byte Int(...) range fields; use fixed-width scalars (u8..u128, i8..i128)");
            return false;
        },
        .record => |ridx| blk: {
            const rdef = &self.record_defs.items[ridx];
            if (rdef.is_packed_attr) {
                self.addError(.invalid_ffi_type, span, "Rust FFI forbids @layout(packed) records; use @layout(flat), @layout(soa), or @layout(aosoa(W))");
                break :blk false;
            }
            for (rdef.fields) |f| {
                if (!self.isFlatCABIScalarOrRecord(span, f.ty, depth + 1)) break :blk false;
            }
            rdef.participates_in_rust = true;
            break :blk true;
        },
        else => false,
    };
}


pub fn unescapeRustAttrString(self: *Analyzer, raw_quoted: []const u8) std.mem.Allocator.Error![]const u8 {
    const inner = stripStringQuotes(raw_quoted);
    var buf: std.ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < inner.len) : (i += 1) {
        if (inner[i] == '\\' and i + 1 < inner.len) {
            i += 1;
            switch (inner[i]) {
                'n' => try buf.append(self.alloc, '\n'),
                'r' => try buf.append(self.alloc, '\r'),
                't' => try buf.append(self.alloc, '\t'),
                '\\' => try buf.append(self.alloc, '\\'),
                '"' => try buf.append(self.alloc, '"'),
                else => try buf.append(self.alloc, inner[i]),
            }
        } else {
            try buf.append(self.alloc, inner[i]);
        }
    }
    return try buf.toOwnedSlice(self.alloc);
}


pub fn isAllowedRustHelperNamespace(ns: []const u8) bool {
    return std.mem.eql(u8, ns, "serde") or
        std.mem.eql(u8, ns, "component") or
        std.mem.eql(u8, ns, "bytemuck") or
        std.mem.eql(u8, ns, "reflect") or
        std.mem.eql(u8, ns, "bincode");
}


pub fn extractRustAttrNamespace(attr_text: []const u8) []const u8 {
    const trimmed = std.mem.trim(u8, attr_text, " \t\r\n");
    var end: usize = 0;
    while (end < trimmed.len) : (end += 1) {
        const c = trimmed[end];
        if (c == '(' or c == '=' or c == ' ' or c == '\t' or c == ':') break;
    }
    return trimmed[0..end];
}


pub fn isValidRustTraitPath(s: []const u8) bool {
    if (s.len == 0) return false;
    for (s) |c| {
        const ok = (c >= 'a' and c <= 'z') or
            (c >= 'A' and c <= 'Z') or
            (c >= '0' and c <= '9') or
            c == '_' or c == ':';
        if (!ok) return false;
    }
    return true;
}

pub const ParsedRustRecordAttrs = struct {
    derives: []const []const u8,
    attrs: []const []const u8,
    has_pod_derive: bool,
};


pub fn parseRustHelperAttrs(
    self: *Analyzer,
    attrs: []const ast.Attribute,
    is_flat_record: bool,
) std.mem.Allocator.Error![]const []const u8 {
    var out: std.ArrayList([]const u8) = .empty;
    for (attrs) |attr| {
        const aname = attr.name.slice(self.source);
        if (!std.mem.eql(u8, aname, "rust_attr")) continue;
        if (!is_flat_record) {
            self.addError(.invalid_ffi_type, attr.span, "@rust_attr requires enclosing @layout(flat) record");
            continue;
        }
        if (attr.payload != .args or attr.payload.args.len == 0) {
            self.addError(.invalid_ffi_type, attr.span, "@rust_attr expects one or more string helper attributes");
            continue;
        }
        for (attr.payload.args) |arg_expr| {
            if (arg_expr.* != .string_lit) {
                self.addError(.invalid_ffi_type, arg_expr.getSpan(), "@rust_attr arguments must be string literals");
                continue;
            }
            const txt = try self.unescapeRustAttrString(arg_expr.string_lit.slice(self.source));
            const ns = extractRustAttrNamespace(txt);
            if (!isAllowedRustHelperNamespace(ns)) {
                self.addError(.invalid_ffi_type, attr.span, "@rust_attr only permits inert derive helpers (serde, component, bytemuck, reflect, bincode); layout-altering attributes like repr(...) are forbidden");
                continue;
            }
            try out.append(self.alloc, txt);
        }
    }
    return try out.toOwnedSlice(self.alloc);
}


pub fn parseRustRecordAttrs(
    self: *Analyzer,
    attrs: []const ast.Attribute,
    is_flat: bool,
) std.mem.Allocator.Error!ParsedRustRecordAttrs {
    var derives: std.ArrayList([]const u8) = .empty;
    var has_pod = false;
    for (attrs) |attr| {
        const aname = attr.name.slice(self.source);
        const is_derive = std.mem.eql(u8, aname, "derive");
        const is_rust_derive = std.mem.eql(u8, aname, "rust_derive");
        if (!is_derive and !is_rust_derive) continue;
        if (!is_flat) {
            self.addError(.invalid_ffi_type, attr.span, "@derive(rust, ...) requires @layout(flat) so Zig and Rust share identical #[repr(C)] layout");
            continue;
        }
        if (attr.payload != .args or attr.payload.args.len == 0) {
            self.addError(.invalid_ffi_type, attr.span, "@derive requires target language and trait paths, e.g. @derive(rust, \"serde::Serialize\")");
            continue;
        }
        var start_idx: usize = 0;
        if (is_derive) {
            const lang_expr = attr.payload.args[0];
            const lang = switch (lang_expr.*) {
                .ident => |sp| sp.slice(self.source),
                .string_lit => |sp| stripStringQuotes(sp.slice(self.source)),
                else => "",
            };
            if (!std.mem.eql(u8, lang, "rust")) {
                self.addError(.invalid_ffi_type, attr.span, "unsupported @derive target (use @derive(rust, ...))");
                continue;
            }
            start_idx = 1;
        }
        if (start_idx >= attr.payload.args.len) {
            self.addError(.invalid_ffi_type, attr.span, "@derive(rust, ...) requires at least one trait path");
            continue;
        }
        for (attr.payload.args[start_idx..]) |arg_expr| {
            const raw_trait = switch (arg_expr.*) {
                .string_lit => |sp| try self.unescapeRustAttrString(sp.slice(self.source)),
                .ident, .upper_ident => |sp| sp.slice(self.source),
                else => "",
            };
            const trait_path = std.mem.trim(u8, raw_trait, " \t\r\n");
            if (!isValidRustTraitPath(trait_path)) {
                self.addError(.invalid_ffi_type, arg_expr.getSpan(), "invalid Rust trait path in @derive(rust, ...)");
                continue;
            }
            const stripped = std.mem.trimStart(u8, trait_path, ":");
            if (std.mem.indexOf(u8, stripped, "::")) |col_idx| {
                const root_crate = stripped[0..col_idx];
                const is_std_root = std.mem.eql(u8, root_crate, "core") or
                    std.mem.eql(u8, root_crate, "std") or
                    std.mem.eql(u8, root_crate, "alloc");
                if (!is_std_root) {
                    if (self.declared_rust_crates) |declared| {
                        if (!self.isDeclaredRustTarget(root_crate, declared)) {
                            const msg = try std.fmt.allocPrint(
                                self.alloc,
                                "undeclared Rust crate '{s}' in @derive(rust, ...): add it to [rust-dependencies] via 'aethel add --rust {s}'",
                                .{ root_crate, root_crate },
                            );
                            self.addError(.invalid_ffi_type, arg_expr.getSpan(), msg);
                        }
                    }
                }
            }
            if (std.mem.eql(u8, trait_path, "Pod") or std.mem.endsWith(u8, trait_path, "::Pod")) {
                has_pod = true;
            }
            try derives.append(self.alloc, trait_path);
        }
    }
    const rust_attrs = try self.parseRustHelperAttrs(attrs, is_flat);
    return .{
        .derives = try derives.toOwnedSlice(self.alloc),
        .attrs = rust_attrs,
        .has_pod_derive = has_pod,
    };
}


pub fn isRustBridgeableRecord(rdef: *const RecordDef) bool {
    if (rdef.is_flat_c) return true;
    return !rdef.is_packed_attr and rdef.collection_layout == null and rdef.fields.len > 0 and
        (rdef.rust_derives.len > 0 or rdef.rust_attrs.len > 0);
}


pub fn isPodBitPatternSafeTy(self: *const Analyzer, ty: *const Ty, depth: u8) bool {
    if (depth > 8) return false;
    return switch (ty.*) {
        .f32, .f64, .err => true,
        .int => |it| it.bits == 8 or it.bits == 16 or it.bits == 32 or it.bits == 64 or it.bits == 128,
        .record => |ridx| blk: {
            const rdef = &self.record_defs.items[ridx];
            if (!isRustBridgeableRecord(rdef) or rdef.fields.len == 0) break :blk false;
            for (rdef.fields) |f| {
                if (!self.isPodBitPatternSafeTy(f.ty, depth + 1)) break :blk false;
            }
            break :blk true;
        },
        else => false,
    };
}


pub fn rustCrateNamesMatch(a: []const u8, b: []const u8) bool {
    if (a.len != b.len) return false;
    for (a, b) |ca, cb| {
        const na = if (ca == '-') @as(u8, '_') else ca;
        const nb = if (cb == '-') @as(u8, '_') else cb;
        if (na != nb) return false;
    }
    return true;
}


pub fn isDeclaredRustTarget(self: *const Analyzer, target: []const u8, declared: []const []const u8) bool {
    if (std.mem.eql(u8, target, "self") or std.mem.eql(u8, target, "bridge")) return true;
    if (self.project_pkg_name) |pn| {
        if (rustCrateNamesMatch(target, pn)) return true;
    }
    for (declared) |cr| {
        if (rustCrateNamesMatch(target, cr)) return true;
    }
    return false;
}


pub fn sanitizeRustExtSym(self: *Analyzer, target: []const u8, sym: []const u8) std.mem.Allocator.Error![]const u8 {
    var buf: std.ArrayList(u8) = .empty;
    try buf.appendSlice(self.alloc, "ext_");
    for (target) |c| {
        if ((c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or (c >= '0' and c <= '9') or c == '_') {
            try buf.append(self.alloc, c);
        } else {
            try buf.append(self.alloc, '_');
        }
    }
    try buf.appendSlice(self.alloc, "__");
    for (sym) |c| {
        if ((c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or (c >= '0' and c <= '9') or c == '_') {
            try buf.append(self.alloc, c);
        } else {
            try buf.append(self.alloc, '_');
        }
    }
    return try buf.toOwnedSlice(self.alloc);
}


pub fn isValidRustFFISliceElem(self: *Analyzer, span: ast.Span, elem: *const Ty) bool {
    return switch (elem.*) {
        .int => |it| it.bits == 8 or it.bits == 16 or it.bits == 32 or it.bits == 64,
        .f32, .f64 => true,
        .record => |ridx| blk: {
            const rdef = &self.record_defs.items[ridx];
            if (!isRustBridgeableRecord(rdef)) break :blk false;
            const ok = self.isFlatCABIScalarOrRecord(span, elem, 0);
            if (ok) rdef.participates_in_rust = true;
            break :blk ok;
        },
        else => false,
    };
}


pub fn validateRustFFICallbackParam(self: *Analyzer, span: ast.Span, ty: *const Ty) void {
    switch (ty.*) {
        .bool, .f32, .f64, .opaque_ty, .string, .err => {},
        .int => |it| {
            if (it.bits != 8 and it.bits != 16 and it.bits != 32 and it.bits != 64 and it.bits != 128) {
                self.addError(.invalid_ffi_type, span, "Rust FFI callback scalar integer must be ABI byte width (8, 16, 32, 64, or 128 bits)");
            }
        },
        .record => |ridx| {
            const rdef = &self.record_defs.items[ridx];
            if (!isRustBridgeableRecord(rdef)) {
                self.addError(.invalid_ffi_type, span, "Rust FFI callback record parameter requires @layout(flat) or liftable record");
                return;
            }
            rdef.participates_in_rust = true;
            _ = self.isFlatCABIScalarOrRecord(span, ty, 0);
        },
        .view => |v| {
            if (v.target.* == .record) {
                const rdef = &self.record_defs.items[v.target.record];
                if (!isRustBridgeableRecord(rdef)) {
                    self.addError(.invalid_ffi_type, span, "Rust FFI callback View parameter requires @layout(flat) or liftable record");
                    return;
                }
                rdef.participates_in_rust = true;
                _ = self.isFlatCABIScalarOrRecord(span, v.target, 0);
                return;
            }
            if (v.target.* == .slice) {
                if (!self.isValidRustFFISliceElem(span, v.target.slice.elem)) {
                    self.addError(.invalid_ffi_type, span, "Rust FFI callback slice view requires byte-aligned C-ABI scalar or @layout(flat) record element");
                }
                return;
            }
            self.addError(.invalid_ffi_type, span, "unsupported callback View parameter across Aethel -> Rust FFI (use View(FlatRecord, ...) or slice view)");
        },
        .slice => |sl| {
            if (!self.isValidRustFFISliceElem(span, sl.elem)) {
                self.addError(.invalid_ffi_type, span, "Rust FFI callback slice requires byte-aligned C-ABI scalar or @layout(flat) record element");
            }
        },
        else => {
            self.addError(.invalid_ffi_type, span, "unsupported callback parameter type across Aethel -> Rust FFI (use scalars, String, @opaque, @layout(flat) records, Views, or C-ABI slices)");
        },
    }
}


pub fn validateRustFFIType(self: *Analyzer, span: ast.Span, ty: *const Ty, is_return: bool) void {
    switch (ty.*) {
        .bool, .f32, .f64, .unit, .opaque_ty, .err => {},
        .string => {
            if (is_return) {
                self.addError(.invalid_ffi_type, span, "Rust FFI function cannot return borrowed String (&str) by value; pass an explicit buffer or callback");
            }
        },
        .fn_ty => |ft| {
            if (is_return) {
                self.addError(.invalid_ffi_type, span, "Rust FFI function cannot return a callback value");
                return;
            }
            if (ft.is_once) {
                self.addError(.invalid_ffi_type, span, "Aethel -> Rust FFI callback cannot be fn_once; foreign schedules require stateless reusable fn(...)");
                return;
            }
            for (ft.params) |p| {
                self.validateRustFFICallbackParam(span, p);
            }
            switch (ft.ret.*) {
                .unit, .bool, .f32, .f64, .opaque_ty, .err => {},
                .int => |it| {
                    if (it.bits != 8 and it.bits != 16 and it.bits != 32 and it.bits != 64 and it.bits != 128) {
                        self.addError(.invalid_ffi_type, span, "Rust FFI callback return scalar integer must be ABI byte width (8, 16, 32, 64, or 128 bits)");
                    }
                },
                .record => |ridx| {
                    const rdef = &self.record_defs.items[ridx];
                    if (!isRustBridgeableRecord(rdef)) {
                        self.addError(.invalid_ffi_type, span, "Rust FFI callback return record requires @layout(flat) or liftable record");
                    } else {
                        rdef.participates_in_rust = true;
                        _ = self.isFlatCABIScalarOrRecord(span, ft.ret, 0);
                    }
                },
                else => {
                    self.addError(.invalid_ffi_type, span, "unsupported callback return type across Aethel -> Rust FFI (use unit, scalar, @opaque, or @layout(flat) record)");
                },
            }
        },
        .slice => |sl| {
            if (!self.isValidRustFFISliceElem(span, sl.elem)) {
                self.addError(.invalid_ffi_type, span, "Rust FFI slice requires byte-aligned C-ABI scalar or @layout(flat) record element (sub-byte packed slices are forbidden)");
            }
        },
        .int => |it| {
            if (it.bits != 8 and it.bits != 16 and it.bits != 32 and it.bits != 64 and it.bits != 128) {
                self.addError(.invalid_ffi_type, span, "Rust FFI scalar integer must be ABI byte width (8, 16, 32, 64, or 128 bits)");
            }
        },
        .int_range => {
            self.addError(.invalid_ffi_type, span, "Rust FFI boundary requires explicit fixed-width scalar instead of symbolic Int range");
        },
        .record => |ridx| {
            const rdef = &self.record_defs.items[ridx];
            if (!isRustBridgeableRecord(rdef)) {
                self.addError(.invalid_ffi_type, span, "Rust FFI record parameter requires @layout(flat) or liftable record");
                return;
            }
            rdef.participates_in_rust = true;
            _ = self.isFlatCABIScalarOrRecord(span, ty, 0);
        },
        .collection => |c| {
            if (c.elem_record) |ridx| {
                const rdef = &self.record_defs.items[ridx];
                const has_phys_col = rdef.collection_layout != null and (rdef.collection_layout.? == .soa or rdef.collection_layout.? == .aosoa);
                if (!rdef.is_flat_c and !has_phys_col and !rdef.auto_layout_requested) {
                    self.addError(.invalid_ffi_type, span, "Rust FFI Collection requires @layout(flat), @layout(auto), @layout(soa), or @layout(aosoa(W)) element record");
                    return;
                }
                const was_flat = rdef.is_flat_c;
                const rec_ty = self.allocTy(.{ .record = ridx }) catch return;
                _ = self.isFlatCABIScalarOrRecord(span, rec_ty, 0);
                rdef.is_flat_c = was_flat;
            } else {
                self.validateRustFFIType(span, c.elem_ty, is_return);
            }
        },
        .path_borrow => |pb| {
            if (pb.base.* == .collection) {
                if (pb.base.collection.elem_record) |ridx| {
                    const rdef = &self.record_defs.items[ridx];
                    if (rdef.auto_layout_requested) rdef.has_rust_soa_query = true;
                    for (pb.paths) |fp| {
                        if (fp.len == 0) continue;
                        const fnm = fp[0].slice(self.source);
                        for (rdef.fields, 0..) |rf, fi| {
                            if (std.mem.eql(u8, rf.name, fnm) and fi < rdef.hot_fields.len) {
                                rdef.hot_fields[fi] = true;
                            }
                        }
                    }
                }
                self.validateRustFFIType(span, pb.base, is_return);
                return;
            }
            if (recordOfType(pb.base)) |ridx| {
                const rdef = &self.record_defs.items[ridx];
                if (!isRustBridgeableRecord(rdef)) {
                    self.addError(.invalid_ffi_type, span, "Rust FFI record borrow requires @layout(flat) or liftable record");
                    return;
                }
                rdef.participates_in_rust = true;
                _ = self.isFlatCABIScalarOrRecord(span, pb.base, 0);
                return;
            }
            self.addError(.invalid_ffi_type, span, "Rust FFI path borrow must target a flat Collection or @layout(flat) record");
        },
        .view => |v| {
            if (v.target.* == .opaque_ty) return;
            if (v.target.* == .slice or v.target.* == .collection or v.target.* == .record) {
                self.validateRustFFIType(span, v.target, is_return);
                return;
            }
            self.addError(.invalid_ffi_type, span, "Rust FFI view must wrap an opaque handle, C-ABI slice, flat record, or flat Collection");
        },
        else => {
            self.addError(.invalid_ffi_type, span, "unsupported composite type across Rust C-ABI FFI boundary; use scalars, flat structs, slices, collections, or opaque handles");
        },
    }
}


pub fn checkRustFFICallbackArgs(
    self: *Analyzer,
    param_types: []const *const Ty,
    piped_recv_expr: ?*const ast.Expr,
    args: []const ast.CallArg,
) std.mem.Allocator.Error!void {
    const recv_offset: usize = if (piped_recv_expr != null) 1 else 0;
    for (param_types, 0..) |pt, pidx| {
        if (pt.* != .fn_ty) continue;
        const actual: *const ast.Expr = if (piped_recv_expr != null and pidx == 0)
            piped_recv_expr.?
        else if (pidx >= recv_offset and (pidx - recv_offset) < args.len)
            args[pidx - recv_offset].value
        else
            continue;

        switch (actual.*) {
            .ident => |sp| {
                const name = sp.slice(self.source);
                if (self.lookupVar(name) != null) {
                    self.addError(.invalid_ffi_type, actual.getSpan(), "Aethel -> Rust FFI callback cannot capture local closures; pass a top-level fn or capture-free fn(...)");
                    continue;
                }
                if (self.resolved_idents.get(actual) == null and self.resolveCalleeFnIndex(actual, false) == null) {
                    self.addError(.invalid_ffi_type, actual.getSpan(), "Aethel -> Rust FFI callback must reference a top-level function or capture-free fn(...)");
                }
            },
            .field => {
                if (self.resolved_idents.get(actual) == null) {
                    self.addError(.invalid_ffi_type, actual.getSpan(), "Aethel -> Rust FFI callback must reference a top-level function or capture-free fn(...)");
                }
            },
            .lambda => |lam| {
                var raw_refs: std.ArrayList(FreeVarRef) = .empty;
                try self.collectFreeRefsBlock(&lam.body, &raw_refs);
                var has_capture = false;
                for (raw_refs.items) |r| {
                    var is_param = false;
                    for (lam.params) |lp| {
                        if (std.mem.eql(u8, lp.name.slice(self.source), r.name)) {
                            is_param = true;
                            break;
                        }
                    }
                    if (is_param) continue;
                    if (self.lookupVar(r.name) != null) {
                        has_capture = true;
                        break;
                    }
                }
                if (has_capture) {
                    self.addError(.invalid_ffi_type, actual.getSpan(), "Aethel -> Rust FFI callback cannot capture local variables; pass a top-level fn or capture-free fn(...)");
                }
            },
            else => {
                self.addError(.invalid_ffi_type, actual.getSpan(), "Aethel -> Rust FFI callback must be a top-level fn reference or capture-free fn(...) lambda");
            },
        }
    }
}


pub fn rustByteFieldArgument(
    self: *Analyzer,
    actual: *const ast.Expr,
    param: *const Ty,
    actual_ty: *const Ty,
) ?struct { root: []const u8, record: usize, field: usize, binding: *const Binding } {
    if (param.* != .slice or actual.* != .field or actual.field.target.* != .ident) return null;
    const byte = Ty{ .int = .{ .bits = 8, .signed = false } };
    if (!param.slice.elem.eql(byte) or !actual_ty.eql(byte)) return null;

    const root = actual.field.target.ident.slice(self.source);
    const binding = self.lookupVar(root) orelse return null;
    if (binding.ty.* != .record) return null;
    const record = binding.ty.record;
    const field = self.findRecordField(record, actual.field.name.slice(self.source)) orelse return null;
    return .{ .root = root, .record = record, .field = field, .binding = binding };
}

pub fn checkRustByteFieldArgument(
    self: *Analyzer,
    actual: *const ast.Expr,
    param: *const Ty,
    actual_ty: *const Ty,
) std.mem.Allocator.Error!bool {
    const loan = rustByteFieldArgument(self, actual, param, actual_ty) orelse return false;
    const span = actual.getSpan();
    if (param.slice.mutable) {
        if (!loan.binding.mutable) {
            self.addError(.mutability_error, span, "cannot lend a mutable byte slice from an immutable record");
        }
        if (self.record_defs.items[loan.record].invariants.items.len != 0) {
            self.addError(.invalid_ffi_type, span, "cannot lend a mutable byte slice from a record with invariants");
        }
    }

    self.record_defs.items[loan.record].address_taken_fields[loan.field] = true;
    if (param.slice.mutable) {
        self.checkAuthorizedPathAccess(loan.root, loan.field, true, true, span);
        try self.recordAccess(loan.root, loan.record, loan.field, true, span, null, null);
        self.invalidateRootFieldRanges(loan.root);
    }
    return true;
}

pub fn checkRustFFISliceAliasing(
    self: *Analyzer,
    span: ast.Span,
    param_types: []const *const Ty,
    piped_recv_expr: ?*const ast.Expr,
    args: []const ast.CallArg,
) std.mem.Allocator.Error!void {
    const SliceArg = struct {
        is_mut: bool,
        root: ?[]const u8,
        field_idx: ?usize,
        idx_key: ?AccessIndex,
    };
    const items_buf = try self.alloc.alloc(SliceArg, param_types.len);
    defer self.alloc.free(items_buf);
    var items_len: usize = 0;
    const recv_offset: usize = if (piped_recv_expr != null) 1 else 0;

    for (param_types, 0..) |pt, pidx| {
        const is_slice = pt.* == .slice or (pt.* == .view and pt.view.target.* == .slice);
        if (!is_slice) continue;
        const is_mut = switch (pt.*) {
            .slice => |s| s.mutable,
            .view => |v| v.mode == .exclusive and v.target.slice.mutable,
            else => false,
        };
        const actual: *const ast.Expr = if (piped_recv_expr != null and pidx == 0)
            piped_recv_expr.?
        else if (pidx >= recv_offset and (pidx - recv_offset) < args.len)
            args[pidx - recv_offset].value
        else
            continue;

        var resolved: ResolvedRoot = .{};
        var field_idx: ?usize = null;
        var idx_key: ?AccessIndex = null;

        if (actual.* == .index) {
            if (actual.index.target.* == .field) {
                const fld = actual.index.target.field;
                resolved = self.resolveAccessRoot(fld.target);
                if (resolved.root_name) |rn| {
                    if (self.lookupVar(rn)) |vb| {
                        if (recordOfType(vb.ty)) |ri| {
                            field_idx = self.findRecordField(ri, fld.name.slice(self.source));
                        }
                    }
                }
            } else {
                resolved = self.resolveAccessRoot(actual.index.target);
            }
            idx_key = resolved.view_index_key orelse self.extractAccessIndex(actual.index.idx);
        } else if (actual.* == .field) {
            resolved = self.resolveAccessRoot(actual.field.target);
            if (resolved.root_name) |rn| {
                if (self.lookupVar(rn)) |vb| {
                    if (recordOfType(vb.ty)) |ri| {
                        field_idx = self.findRecordField(ri, actual.field.name.slice(self.source));
                    }
                }
            }
            idx_key = resolved.view_index_key;
        } else {
            resolved = self.resolveAccessRoot(actual);
            idx_key = resolved.view_index_key;
        }

        items_buf[items_len] = .{
            .is_mut = is_mut,
            .root = resolved.root_name,
            .field_idx = field_idx,
            .idx_key = idx_key,
        };
        items_len += 1;
    }

    const slice_args = items_buf[0..items_len];
    var i: usize = 0;
    while (i < slice_args.len) : (i += 1) {
        var j: usize = i + 1;
        while (j < slice_args.len) : (j += 1) {
            const a = slice_args[i];
            const b = slice_args[j];
            if (!a.is_mut and !b.is_mut) continue;
            if (a.root == null or b.root == null) continue;
            if (!std.mem.eql(u8, a.root.?, b.root.?)) continue;
            if (a.field_idx != null and b.field_idx != null and a.field_idx.? != b.field_idx.?) {
                continue;
            }
            if (a.idx_key != null and b.idx_key != null and self.accessIndicesDisjoint(a.idx_key.?, b.idx_key.?, true)) {
                continue;
            }
            self.addError(.borrow_conflict, span, "Rust FFI call passes overlapping mutable slice aliases (violates Rust &mut aliasing rules)");
        }
    }
}


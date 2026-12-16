const std = @import("std");
const Io = std.Io;
const ast = @import("../frontend/ast.zig");
const int_range = @import("../sema/int_range.zig");
const sema = @import("../sema/sema.zig");
const types_mod = @import("types.zig");
const ffi_bridge_mod = @import("ffi_bridge.zig");
const collections_mod = @import("collections.zig");
const loops_mod = @import("loops.zig");
const expr_mod = @import("expr.zig");

pub const ScopeVar = struct {
    name: []const u8,
    zig_name: ?[]const u8 = null,
    ty: ?*const sema.Ty,
    is_mut: bool,
    is_owned_dyn: bool = false,
    has_moved_flag: bool = false,
};


pub const Emitter = struct {
    alloc: std.mem.Allocator,
    tree: *const ast.Ast,
    checked: *const sema.CheckedModule,
    w: *Io.Writer,
    label_counter: usize = 0,
    container_trace: bool = false,
    indent: usize = 0,
    current_fn_ret: ?*const sema.Ty = null,
    scope_vars: std.ArrayList(ScopeVar) = .empty,
    deref_idents: std.ArrayList([]const u8) = .empty,
    ctx_value_idents: std.ArrayList([]const u8) = .empty,


    pub const BackingKind = union(enum) {
        aos_slice,
        soa,
        aosoa: usize,
    };
    pub const PackedBoolLeaf = struct {
        root: []const u8,
        byte_idx: usize,
        bit_in_byte: u3,
        is_pos: bool,
    };
    pub const SwitchIntInterval = struct { lo: i128, hi: i128 };
    pub const ForkCapture = struct {
        name: []const u8,
        ty: *const sema.Ty,
        by_ptr: bool,
    };
    pub const SimdFieldEntry = struct {
        fidx: usize,
        name: []const u8,
        ty: *const sema.Ty,
        read: bool,
        written: bool,
    };
    pub const SimdLocalVar = struct {
        name: []const u8,
        ty: *const sema.Ty,
    };
    pub const CollectionPipeline = struct {
        base: *const ast.Expr,
        map_stages: []const *const ast.Expr,
        fold_arg: ?*const ast.Expr,
        fold_init: ?*const ast.Expr,
    };
    pub const SimdFoldSpec = struct {
        elem_param: []const u8,
        expr: *const ast.Expr,
        acc_ty: *const sema.Ty,
        fields: []SimdFieldEntry,
    };
    pub const RecordFieldUsage = struct {
        reads: []bool,
        writes: []bool,
        whole_escaped: bool = false,
    };

    pub fn pushScopeVars(self: *const Emitter) usize {
        return self.scope_vars.items.len;
    }

    pub fn popScopeVars(self: *Emitter, mark: usize) void {
        self.scope_vars.shrinkRetainingCapacity(mark);
    }

    pub fn bindScopeVar(self: *Emitter, name: []const u8, ty: ?*const sema.Ty, is_mut: bool) void {
        const zname: ?[]const u8 = if (self.lookupScopeVar(name) != null)
            std.fmt.allocPrint(self.alloc, "{s}__sh_{d}", .{ name, self.nextLabel() }) catch null
        else
            null;
        self.scope_vars.append(self.alloc, .{
            .name = name,
            .zig_name = zname,
            .ty = ty,
            .is_mut = is_mut,
            .is_owned_dyn = false,
            .has_moved_flag = false,
        }) catch {};
    }

    pub fn emitBoundIdent(self: *Emitter, name: []const u8) Io.Writer.Error!void {
        if (self.lookupScopeVar(name)) |sv| {
            if (sv.zig_name) |zn| {
                try self.emitIdent(zn);
                return;
            }
        }
        try self.emitIdent(name);
    }

    pub fn isOwnedDynamicTy(ty: ?*const sema.Ty) bool {
        const t = ty orelse return false;
        return switch (t.*) {
            .vec, .map, .set, .deque, .pool => true,
            else => false,
        };
    }

    pub fn lookupScopeVar(self: *const Emitter, name: []const u8) ?ScopeVar {
        var i = self.scope_vars.items.len;
        while (i > 0) {
            i -= 1;
            if (std.mem.eql(u8, self.scope_vars.items[i].name, name)) {
                return self.scope_vars.items[i];
            }
        }
        return null;
    }

    pub fn isDerefIdent(self: *const Emitter, name: []const u8) bool {
        for (self.deref_idents.items) |dn| {
            if (std.mem.eql(u8, dn, name)) return true;
        }
        return false;
    }

    pub fn isCtxValueIdent(self: *const Emitter, name: []const u8) bool {
        for (self.ctx_value_idents.items) |cn| {
            if (std.mem.eql(u8, cn, name)) return true;
        }
        return false;
    }

    pub fn nextLabel(self: *Emitter) usize {
        self.label_counter += 1;
        return self.label_counter;
    }

    pub fn writeIndent(self: *Emitter) Io.Writer.Error!void {
        var i: usize = 0;
        while (i < self.indent) : (i += 1) {
            try self.w.writeAll("    ");
        }
    }

    pub fn sourceOf(self: *const Emitter, span: ast.Span) []const u8 {
        return span.slice(self.tree.source);
    }

    fn emitKeyDictionaries(self: *Emitter) Io.Writer.Error!void {
        try self.w.writeAll("fn aethelKeyDictionary(comptime K: type) type {\n");
        var option: ?[]const u8 = null;
        var result: ?[]const u8 = null;
        for (self.checked.instances) |inst| {
            const trait = self.checked.traits[inst.trait_idx];
            if (!std.mem.eql(u8, trait.name, "mod__std_cmp__Hash") or !inst.is_default or
                inst.target_tys.len != 1) continue;
            if (std.mem.eql(u8, inst.name, "mod__std_cmp__hash_option")) option = inst.name;
            if (std.mem.eql(u8, inst.name, "mod__std_cmp__hash_result")) result = inst.name;
            if (inst.type_params.len != 0 or inst.hkt_params.len != 0 or inst.constraints.len != 0) continue;

            try self.w.writeAll("    if (K == ");
            try self.emitTy(inst.target_tys[0]);
            try self.w.print(") return __Inst_{s};\n", .{inst.name});
        }
        if (option) |name| {
            try self.w.writeAll(
                \\    if (@typeInfo(K) == .optional) {
                \\        const T = @typeInfo(K).optional.child;
                \\        const Payload = aethelKeyDictionary(T);
                \\        if (Payload != aethelStructuralKeyDictionary(T))
                \\
            );
            try self.w.print("            return __Inst_{s}(T, Payload);\n    }}\n", .{name});
        }
        if (result) |name| {
            try self.w.writeAll(
                \\    if (@typeInfo(K) == .@"union" and @hasDecl(K, "aethel_result_payloads")) {
                \\        const T, const E = K.aethel_result_payloads;
                \\        const Ok = aethelKeyDictionary(T);
                \\        const Err = aethelKeyDictionary(E);
                \\        if (Ok != aethelStructuralKeyDictionary(T) and Err != aethelStructuralKeyDictionary(E))
                \\
            );
            try self.w.print("            return __Inst_{s}(T, E, Ok, Err);\n    }}\n", .{name});
        }
        try self.w.writeAll(
            \\    return aethelStructuralKeyDictionary(K);
            \\}
            \\fn aethelStructuralKeyDictionary(comptime K: type) type {
            \\    return struct {
            \\        fn hash(key: K) u64 { return aethelHashVal(key); }
            \\        fn eq(left: K, right: K) bool { return aethelEqlVal(left, right); }
            \\    };
            \\}
            \\
        );
    }

    fn emitContainerTraceSupport(self: *Emitter) Io.Writer.Error!void {
        try self.w.writeAll(
            \\fn aethelTraceContainer(table: anytype, observation: ?u8) void {
            \\    const Slot = struct { ctrl: u8, key: ?u8 = null, value: ?u8 = null };
            \\    const slots = aethel_gpa.alloc(Slot, table.cap) catch @panic("trace allocation failed");
            \\    defer aethel_gpa.free(slots);
            \\    for (slots, 0..) |*slot, i| {
            \\        const ctrl = table.ctrl.?[i];
            \\        slot.* = .{ .ctrl = ctrl };
            \\        if ((ctrl & 0x80) != 0) {
            \\            slot.key = table.keys.?[i];
            \\            slot.value = if (@hasField(@TypeOf(table), "vals")) table.vals.?[i] else 0;
            \\        }
            \\    }
            \\    var buf: [4096]u8 = undefined;
            \\    var out: std.Io.File.Writer = .init(.stdout(), aethel_io, &buf);
            \\    const w = &out.interface;
            \\    std.json.Stringify.value(.{
            \\        .observation = observation,
            \\        .snapshot = .{ .live = table.len, .used = table.used, .slots = slots },
            \\    }, .{}, w) catch @panic("trace serialization failed");
            \\    w.writeByte(10) catch @panic("trace write failed");
            \\    w.flush() catch @panic("trace flush failed");
            \\}
            \\
        );
    }

    pub fn emitModule(self: *Emitter) Io.Writer.Error!void {
        try self.emitPreamble();
        try self.emitKeyDictionaries();
        if (self.container_trace) try self.emitContainerTraceSupport();

        // Top-level imports are module compile-time comments in single-file lowering.
        for (self.tree.module.decls) |decl| {
            switch (decl.kind) {
                .import_decl => |imp| {
                    try self.w.writeAll("// import ");
                    for (imp.path, 0..) |seg, i| {
                        if (i > 0) try self.w.writeByte('/');
                        try self.w.writeAll(self.sourceOf(seg));
                    }
                    try self.w.writeByte('\n');
                },
                .namespace_decl => |ns| {
                    try self.w.writeAll("// namespace ");
                    for (ns.path, 0..) |seg, i| {
                        if (i > 0) try self.w.writeByte('.');
                        try self.w.writeAll(self.sourceOf(seg));
                    }
                    try self.w.writeByte('\n');
                },
                .use_law_decl => |ul| {
                    try self.w.writeAll("// use law ");
                    for (ul.path, 0..) |seg, i| {
                        if (i > 0) try self.w.writeByte('.');
                        try self.w.writeAll(self.sourceOf(seg));
                    }
                    try self.w.writeByte('\n');
                },
                else => {},
            }
        }

        // 1. Type declarations (records, ADTs, aliases, opaques)
        for (self.tree.module.decls) |decl| {
            if (decl.kind == .type_decl) {
                try self.emitTypeDecl(&decl);
                try self.w.writeByte('\n');
            }
        }

        // 2. Constants
        for (self.tree.module.decls) |decl| {
            if (decl.kind == .const_decl) {
                try self.emitConstDecl(&decl);
            }
        }

        // 3. Extern C-ABI & @external(rust) declarations (Rust staticlib bridge)
        for (self.tree.module.decls) |decl| {
            switch (decl.kind) {
                .extern_decl => try self.emitExternDecl(&decl),
                .fn_decl => |fd| if (!fd.has_body) {
                    try self.emitExternalFnProto(&decl);
                },
                else => {},
            }
        }

        // 4. Trait instances (compile-time zero-overhead witness structs/functors)
        for (self.checked.instances) |*inst| {
            try self.emitInstanceDecl(inst);
            try self.w.writeByte('\n');
        }

        // 5. Functions & erased Constitutional Laws
        for (self.tree.module.decls) |decl| {
            switch (decl.kind) {
                .fn_decl => |fd| {
                    if (fd.has_body) {
                        try self.emitFnDecl(&decl);
                        try self.w.writeByte('\n');
                    }
                },
                .law_decl => |ld| {
                    const lname = self.sourceOf(ld.name);
                    var verdict_str: []const u8 = "checked";
                    for (self.checked.laws) |cl| {
                        if (std.mem.eql(u8, cl.name, lname)) {
                            verdict_str = @tagName(cl.verdict);
                            break;
                        }
                    }
                    try self.w.print("// law {s}: erased ({s})\n", .{ lname, verdict_str });
                },
                .trait_decl => |tr| {
                    try self.w.print("// trait {s}: erased (laws checked per instance)\n", .{self.sourceOf(tr.name)});
                },
                else => {},
            }
        }
    }

    pub fn emitPreamble(self: *Emitter) Io.Writer.Error!void {
        try self.w.writeAll(
            \\// Generated by Aethel compiler (Zig built-in compiler backend — no LLVM)
            \\const std = @import("std");
            \\const AethelPool = @import("aethel_pool");
            \\
            \\var aethel_io: std.Io = undefined;
            \\var aethel_raw_arena: std.mem.Allocator = std.heap.smp_allocator;
            \\var aethel_arena_lock: std.atomic.Value(bool) = .init(false);
            \\var aethel_print_lock: std.atomic.Value(bool) = .init(false);
            \\var aethel_gpa: std.mem.Allocator = std.heap.smp_allocator;
            \\var aethel_str_buf: ?[*]u8 = null;
            \\var aethel_str_len: usize = 0;
            \\var aethel_str_cap: usize = 0;
            \\
            \\fn aethelLockAcquire(lock: *std.atomic.Value(bool)) void {
            \\    while (lock.cmpxchgWeak(false, true, .acquire, .monotonic) != null) {
            \\        std.atomic.spinLoopHint();
            \\    }
            \\}
            \\
            \\fn aethelLockRelease(lock: *std.atomic.Value(bool)) void {
            \\    lock.store(false, .release);
            \\}
            \\
            \\fn aethelSyncAlloc(_: *anyopaque, len: usize, alignment: std.mem.Alignment, ret_addr: usize) ?[*]u8 {
            \\    aethelLockAcquire(&aethel_arena_lock);
            \\    defer aethelLockRelease(&aethel_arena_lock);
            \\    return aethel_raw_arena.vtable.alloc(aethel_raw_arena.ptr, len, alignment, ret_addr);
            \\}
            \\
            \\fn aethelSyncResize(_: *anyopaque, memory: []u8, alignment: std.mem.Alignment, new_len: usize, ret_addr: usize) bool {
            \\    aethelLockAcquire(&aethel_arena_lock);
            \\    defer aethelLockRelease(&aethel_arena_lock);
            \\    return aethel_raw_arena.vtable.resize(aethel_raw_arena.ptr, memory, alignment, new_len, ret_addr);
            \\}
            \\
            \\fn aethelSyncRemap(_: *anyopaque, memory: []u8, alignment: std.mem.Alignment, new_len: usize, ret_addr: usize) ?[*]u8 {
            \\    aethelLockAcquire(&aethel_arena_lock);
            \\    defer aethelLockRelease(&aethel_arena_lock);
            \\    return aethel_raw_arena.vtable.remap(aethel_raw_arena.ptr, memory, alignment, new_len, ret_addr);
            \\}
            \\
            \\fn aethelSyncFree(_: *anyopaque, memory: []u8, alignment: std.mem.Alignment, ret_addr: usize) void {
            \\    aethelLockAcquire(&aethel_arena_lock);
            \\    defer aethelLockRelease(&aethel_arena_lock);
            \\    aethel_raw_arena.vtable.free(aethel_raw_arena.ptr, memory, alignment, ret_addr);
            \\}
            \\
            \\const aethel_alloc: std.mem.Allocator = .{
            \\    .ptr = undefined,
            \\    .vtable = &.{
            \\        .alloc = aethelSyncAlloc,
            \\        .resize = aethelSyncResize,
            \\        .remap = aethelSyncRemap,
            \\        .free = aethelSyncFree,
            \\    },
            \\};
            \\
            \\fn aethelPrint(args: anytype, newline: bool, to_stderr: bool) void {
            \\    aethelLockAcquire(&aethel_print_lock);
            \\    defer aethelLockRelease(&aethel_print_lock);
            \\    var buf: [4096]u8 = undefined;
            \\    const file: std.Io.File = if (to_stderr) .stderr() else .stdout();
            \\    var fw: std.Io.File.Writer = .init(file, aethel_io, &buf);
            \\    const w = &fw.interface;
            \\    inline for (args) |arg| {
            \\        aethelWriteVal(w, arg);
            \\    }
            \\    if (newline) {
            \\        w.writeByte('\n') catch {};
            \\    }
            \\    w.flush() catch {};
            \\}
            \\
            \\fn aethelWriteVal(w: *std.Io.Writer, val: anytype) void {
            \\    const T = @TypeOf(val);
            \\    if (T == []const u8 or T == []u8) {
            \\        w.writeAll(val) catch {};
            \\        return;
            \\    }
            \\    switch (@typeInfo(T)) {
            \\        .pointer => |ptr| {
            \\            if (ptr.size == .one) {
            \\                switch (@typeInfo(ptr.child)) {
            \\                    .array => |arr| if (arr.child == u8) {
            \\                        w.writeAll(val) catch {};
            \\                        return;
            \\                    },
            \\                    else => {},
            \\                }
            \\            }
            \\            w.print("{any}", .{val}) catch {};
            \\        },
            \\        .int => |info| {
            \\            if (info.bits <= 128) {
            \\                const Wide = if (info.signedness == .signed) i128 else u128;
            \\                w.print("{d}", .{@as(Wide, val)}) catch {};
            \\            } else {
            \\                w.print("{d}", .{val}) catch {};
            \\            }
            \\        },
            \\        .comptime_int, .float, .comptime_float => w.print("{d}", .{val}) catch {},
            \\        .bool => w.writeAll(if (val) "true" else "false") catch {},
            \\        .@"enum" => w.writeAll(@tagName(val)) catch {},
            \\        else => w.print("{any}", .{val}) catch {},
            \\    }
            \\}
            \\
            \\fn aethelConcat(a: []const u8, b: []const u8) []const u8 {
            \\    if (a.len == 0) return b;
            \\    if (b.len == 0) return a;
            \\    aethelLockAcquire(&aethel_arena_lock);
            \\    defer aethelLockRelease(&aethel_arena_lock);
            \\    if (aethel_str_buf) |buf| {
            \\        const base = @intFromPtr(buf);
            \\        const ap = @intFromPtr(a.ptr);
            \\        if (ap >= base and ap + a.len == base + aethel_str_len and aethel_str_len + b.len <= aethel_str_cap) {
            \\            @memcpy(buf[aethel_str_len .. aethel_str_len + b.len], b);
            \\            const off = ap - base;
            \\            aethel_str_len += b.len;
            \\            return buf[off .. off + a.len + b.len];
            \\        }
            \\    }
            \\    const need = a.len + b.len;
            \\    const new_cap: usize = @max(@as(usize, 4096), need * 2);
            \\    const chunk = aethel_raw_arena.alloc(u8, new_cap) catch @panic("aethel: out of memory");
            \\    @memcpy(chunk[0..a.len], a);
            \\    @memcpy(chunk[a.len..need], b);
            \\    aethel_str_buf = chunk.ptr;
            \\    aethel_str_len = need;
            \\    aethel_str_cap = new_cap;
            \\    return chunk[0..need];
            \\}
            \\
            \\fn aethelStrRepeat(s: []const u8, count: u64) []const u8 {
            \\    if (s.len == 0 or count == 0) return "";
            \\    if (count == 1) return s;
            \\    const c: usize = @intCast(count);
            \\    const total = s.len * c;
            \\    const out = aethel_alloc.alloc(u8, total) catch @panic("aethel: out of memory");
            \\    @memcpy(out[0..s.len], s);
            \\    var filled: usize = s.len;
            \\    while (filled < total) {
            \\        const step = @min(filled, total - filled);
            \\        @memcpy(out[filled .. filled + step], out[0..step]);
            \\        filled += step;
            \\    }
            \\    return out;
            \\}
            \\
            \\fn aethelClamp(comptime T: type, val: i128, comptime lo: i128, comptime hi: i128) T {
            \\    const clamped = @min(@max(val, lo), hi);
            \\    return @intCast(clamped);
            \\}
            \\
            \\fn AethelResult(comptime T: type, comptime E: type) type {
            \\    return union(enum) { Ok: T, Err: E, pub const aethel_result_payloads = .{ T, E }; };
            \\}
            \\
            \\fn AethelClosure(comptime FnPtr: type) type {
            \\    const fn_info = @typeInfo(@typeInfo(FnPtr).pointer.child).@"fn";
            \\    const Ret = fn_info.return_type.?;
            \\    const is_void_arg = (FnPtr == *const fn (void) Ret);
            \\    const is_empty = is_void_arg or (FnPtr == *const fn () Ret);
            \\    const Args = if (is_empty) void else std.meta.ArgsTuple(@typeInfo(FnPtr).pointer.child);
            \\    return struct {
            \\        ctx: [128]u8 align(16) = std.mem.zeroes([128]u8),
            \\        large_ctx: ?*const anyopaque = null,
            \\        call_ptr: *const fn (*const anyopaque, Args) Ret,
            \\
            \\        pub fn from(value: anytype) @This() {
            \\            const val = if (@typeInfo(@TypeOf(value)) == .@"fn") &value else value;
            \\            const V = @TypeOf(val);
            \\            if (@typeInfo(V) == .@"struct" and @hasDecl(V, "invoke")) return val;
            \\            var out: @This() = .{ .call_ptr = undefined };
            \\            const size = @sizeOf(V);
            \\            if (size > out.ctx.len or @alignOf(V) > @alignOf(@This())) {
            \\                const stored = aethel_raw_arena.create(V) catch @panic("could not allocate closure context");
            \\                stored.* = val;
            \\                out.large_ctx = stored;
            \\            } else if (size != 0) {
            \\                @memcpy(out.ctx[0..size], std.mem.asBytes(&val));
            \\            }
            \\            if (@typeInfo(V) == .@"struct" and @hasDecl(V, "call")) {
            \\                out.call_ptr = &(struct {
            \\                    fn thunk(raw: *const anyopaque, args: Args) Ret {
            \\                        const ptr: *const V = @ptrCast(@alignCast(raw));
            \\                        if (is_empty and @typeInfo(@TypeOf(V.call)).@"fn".param_types.len == 2) return ptr.call({});
            \\                        if (is_empty) return ptr.call();
            \\                        return @call(.auto, V.call, .{ptr.*} ++ args);
            \\                    }
            \\                }).thunk;
            \\            } else {
            \\                out.call_ptr = &(struct {
            \\                    fn thunk(raw: *const anyopaque, args: Args) Ret {
            \\                        const fptr: *const V = @ptrCast(@alignCast(raw));
            \\                        if (is_empty and @typeInfo(@typeInfo(V).pointer.child).@"fn".param_types.len == 1) return fptr.*({});
            \\                        if (is_empty) return fptr.*();
            \\                        return @call(.auto, fptr.*, args);
            \\                    }
            \\                }).thunk;
            \\            }
            \\            return out;
            \\        }
            \\
            \\        pub fn invoke(self: @This(), args: anytype) Ret {
            \\            const raw: *const anyopaque = self.large_ctx orelse @ptrCast(&self.ctx);
            \\            if (is_empty) return self.call_ptr(raw, {});
            \\            return self.call_ptr(raw, args);
            \\        }
            \\    };
            \\}
            \\
            \\fn AethelCallRet(comptime F: type) type {
            \\    const info = @typeInfo(F);
            \\    if (info == .@"struct" and @hasDecl(F, "invoke")) {
            \\        return @typeInfo(@TypeOf(F.invoke)).@"fn".return_type.?;
            \\    } else if (info == .@"struct" and @hasDecl(F, "call")) {
            \\        return @typeInfo(@TypeOf(F.call)).@"fn".return_type.?;
            \\    } else if (info == .pointer) {
            \\        const cinfo = @typeInfo(info.pointer.child);
            \\        if (cinfo == .@"fn") return cinfo.@"fn".return_type.?;
            \\    } else if (info == .@"fn") {
            \\        return info.@"fn".return_type.?;
            \\    }
            \\    return void;
            \\}
            \\
            \\fn aethelCall(f: anytype, args: anytype) AethelCallRet(@TypeOf(f)) {
            \\    const F = @TypeOf(f);
            \\    if (@typeInfo(F) == .@"struct" and @hasDecl(F, "invoke")) {
            \\        return f.invoke(args);
            \\    } else if (@typeInfo(F) == .@"struct" and @hasDecl(F, "call")) {
            \\        return @call(.auto, F.call, .{f} ++ args);
            \\    } else {
            \\        return @call(.auto, f, args);
            \\    }
            \\}
            \\
            \\fn aethelHashVal(val: anytype) u64 {
            \\    const T = @TypeOf(val);
            \\    if (T == []const u8 or T == []u8) {
            \\        return std.hash.Wyhash.hash(0, val);
            \\    }
            \\    switch (@typeInfo(T)) {
            \\        .int => |info| {
            \\            if (info.bits <= 64) {
            \\                const uval: u64 = if (info.signedness == .signed) @bitCast(@as(i64, @intCast(val))) else @intCast(val);
            \\                return std.hash.Wyhash.hash(0, std.mem.asBytes(&uval));
            \\            }
            \\            return std.hash.Wyhash.hash(0, std.mem.asBytes(&val));
            \\        },
            \\        .bool => return if (val) 0x9e3779b97f4a7c15 else 0x517cc1b727220a95,
            \\        .@"enum" => {
            \\            const tag: usize = @intFromEnum(val);
            \\            return std.hash.Wyhash.hash(0, std.mem.asBytes(&tag));
            \\        },
            \\        .optional => {
            \\            if (val) |inner| return aethelHashVal(inner) ^ 0x5555555555555555;
            \\            return 0xaaaaaaaaaaaaaaaa;
            \\        },
            \\        .@"struct" => {
            \\            var h: u64 = 0x243f6a8885a308d3;
            \\            inline for (comptime std.meta.fieldNames(T)) |name| {
            \\                h = h *% 0x9e3779b185ebca87 +% aethelHashVal(@field(val, name));
            \\            }
            \\            return h;
            \\        },
            \\        .pointer => |ptr| {
            \\            if (ptr.size == .one and @typeInfo(ptr.child) == .array and @typeInfo(ptr.child).array.child == u8) {
            \\                return std.hash.Wyhash.hash(0, val);
            \\            }
            \\            return std.hash.Wyhash.hash(0, std.mem.asBytes(&val));
            \\        },
            \\        else => return std.hash.Wyhash.hash(0, std.mem.asBytes(&val)),
            \\    }
            \\}
            \\
            \\fn aethelEqlVal(a: anytype, b: @TypeOf(a)) bool {
            \\    const T = @TypeOf(a);
            \\    if (T == []const u8 or T == []u8) {
            \\        return std.mem.eql(u8, a, b);
            \\    }
            \\    switch (@typeInfo(T)) {
            \\        .optional => {
            \\            if (a) |va| {
            \\                if (b) |vb| return aethelEqlVal(va, vb);
            \\                return false;
            \\            }
            \\            return b == null;
            \\        },
            \\        .@"struct" => {
            \\            inline for (comptime std.meta.fieldNames(T)) |name| {
            \\                if (!aethelEqlVal(@field(a, name), @field(b, name))) return false;
            \\            }
            \\            return true;
            \\        },
            \\        else => return std.meta.eql(a, b),
            \\    }
            \\}
            \\
            \\fn aethelStrStartsWith(s: []const u8, pre: []const u8) bool {
            \\    return std.mem.startsWith(u8, s, pre);
            \\}
            \\
            \\fn aethelStrEndsWith(s: []const u8, suf: []const u8) bool {
            \\    return std.mem.endsWith(u8, s, suf);
            \\}
            \\
            \\fn aethelStrContains(s: []const u8, sub: []const u8) bool {
            \\    return std.mem.indexOf(u8, s, sub) != null;
            \\}
            \\
            \\fn aethelStrByteAt(s: []const u8, idx: u64) ?u8 {
            \\    const i: usize = @intCast(idx);
            \\    if (i >= s.len) return null;
            \\    return s[i];
            \\}
            \\
            \\fn aethelStrSlice(s: []const u8, lo: u64, hi: u64) []const u8 {
            \\    const a: usize = @min(@as(usize, @intCast(lo)), s.len);
            \\    const b: usize = @max(a, @min(@as(usize, @intCast(hi)), s.len));
            \\    return s[a..b];
            \\}
            \\
            \\fn aethelReadBits(comptime T: type, bytes: []const u8, comptime bit_off: usize) T {
            \\    const bits: usize = if (T == bool) 1 else @typeInfo(T).int.bits;
            \\    const UInt = @Int(.unsigned, bits);
            \\    const byte_start = bit_off / 8;
            \\    const shift = bit_off % 8;
            \\    const span = (shift + bits + 7) / 8;
            \\    var extracted: UInt = 0;
            \\    if (comptime (span <= 8)) {
            \\        const Window = @Int(.unsigned, span * 8);
            \\        var raw: Window = 0;
            \\        inline for (0..span) |i| {
            \\            raw |= @as(Window, bytes[byte_start + i]) << @intCast(i * 8);
            \\        }
            \\        extracted = @truncate(raw >> @intCast(shift));
            \\    } else {
            \\        for (0..span) |i| {
            \\            const b: u8 = bytes[byte_start + i];
            \\            if (i == 0) {
            \\                extracted |= @as(UInt, b >> @intCast(shift));
            \\            } else {
            \\                const dst_shift = i * 8 - shift;
            \\                if (dst_shift < bits) {
            \\                    extracted |= @as(UInt, b) << @intCast(dst_shift);
            \\                }
            \\            }
            \\        }
            \\    }
            \\    return if (T == bool) (extracted != 0) else @bitCast(extracted);
            \\}
            \\
            \\fn aethelWriteBits(comptime T: type, bytes: []u8, comptime bit_off: usize, val: T) void {
            \\    const bits: usize = if (T == bool) 1 else @typeInfo(T).int.bits;
            \\    const UInt = @Int(.unsigned, bits);
            \\    const uval: UInt = if (T == bool) @intFromBool(val) else @bitCast(val);
            \\    const byte_start = bit_off / 8;
            \\    const shift = bit_off % 8;
            \\    const span = (shift + bits + 7) / 8;
            \\    if (comptime (span <= 8)) {
            \\        const Window = @Int(.unsigned, span * 8);
            \\        var raw: Window = 0;
            \\        if (shift != 0 or (span == 1 and bits < 8)) {
            \\            raw |= @as(Window, bytes[byte_start]);
            \\        }
            \\        if (span > 1 and ((shift + bits) % 8) != 0) {
            \\            raw |= @as(Window, bytes[byte_start + span - 1]) << @intCast((span - 1) * 8);
            \\        }
            \\        const mask: Window = (@as(Window, std.math.maxInt(UInt))) << @intCast(shift);
            \\        raw = (raw & ~mask) | (@as(Window, uval) << @intCast(shift));
            \\        inline for (0..span) |i| {
            \\            bytes[byte_start + i] = @truncate(raw >> @intCast(i * 8));
            \\        }
            \\    } else {
            \\        for (0..span) |i| {
            \\            const b_start: usize = i * 8;
            \\            const b_end: usize = b_start + 8;
            \\            const lo: usize = @max(b_start, shift);
            \\            const hi: usize = @min(b_end, shift + bits);
            \\            if (lo >= hi) continue;
            \\            const mask_lo: u8 = @as(u8, 0xff) << @intCast(lo - b_start);
            \\            const mask_hi: u8 = @as(u8, 0xff) >> @intCast(b_end - hi);
            \\            const byte_mask: u8 = mask_lo & mask_hi;
            \\            const payload_byte: u8 = if (i == 0)
            \\                @as(u8, @truncate(uval)) << @intCast(shift)
            \\            else
            \\                @truncate(uval >> @intCast(b_start - shift));
            \\            if (byte_mask == 0xff) {
            \\                bytes[byte_start + i] = payload_byte;
            \\            } else {
            \\                bytes[byte_start + i] = (bytes[byte_start + i] & ~byte_mask) | (payload_byte & byte_mask);
            \\            }
            \\        }
            \\    }
            \\}
            \\
            \\fn AethelVec(comptime T: type) type {
            \\    return struct {
            \\        items_ptr: ?[*]align(64) T = null,
            \\        len: usize = 0,
            \\        cap: usize = 0,
            \\
            \\        pub fn new() @This() {
            \\            return .{};
            \\        }
            \\
            \\        pub fn withCapacity(req_cap: u64) @This() {
            \\            var self = @This(){};
            \\            if (req_cap > 0) self.ensureExactCap(@intCast(req_cap));
            \\            return self;
            \\        }
            \\
            \\        pub fn fromSlice(src: []const T) @This() {
            \\            var self = @This(){};
            \\            if (src.len > 0) {
            \\                self.ensureExactCap(src.len);
            \\                if (self.items_ptr) |p| {
            \\                    @memcpy(p[0..src.len], src);
            \\                }
            \\                self.len = src.len;
            \\            }
            \\            return self;
            \\        }
            \\
            \\        fn allocExactCap(self: *@This(), new_cap: usize) void {
            \\            if (@sizeOf(T) == 0) {
            \\                self.cap = new_cap;
            \\                return;
            \\            }
            \\            const new_mem = aethel_gpa.alignedAlloc(T, .@"64", new_cap) catch @panic("aethel: out of memory");
            \\            if (self.items_ptr) |old_p| {
            \\                if (self.len > 0) @memcpy(new_mem[0..self.len], old_p[0..self.len]);
            \\                if (self.cap > 0) aethel_gpa.free(old_p[0..self.cap]);
            \\            }
            \\            self.items_ptr = new_mem.ptr;
            \\            self.cap = new_cap;
            \\        }
            \\
            \\        fn ensureExactCap(self: *@This(), exact_cap: usize) void {
            \\            if (exact_cap <= self.cap) return;
            \\            self.allocExactCap(exact_cap);
            \\        }
            \\
            \\        fn ensureCap(self: *@This(), min_cap: usize) void {
            \\            if (min_cap <= self.cap) return;
            \\            var new_cap: usize = if (self.cap == 0) 8 else self.cap * 2;
            \\            while (new_cap < min_cap) new_cap *= 2;
            \\            self.allocExactCap(new_cap);
            \\        }
            \\
            \\        pub fn reserve(self: *@This(), additional: u64) void {
            \\            self.ensureCap(self.len + @as(usize, @intCast(additional)));
            \\        }
            \\
            \\        pub fn push(self: *@This(), val: T) void {
            \\            if (self.len == self.cap) self.ensureCap(self.len + 1);
            \\            if (self.items_ptr) |p| p[self.len] = val;
            \\            self.len += 1;
            \\        }
            \\
            \\        pub fn pop(self: *@This()) ?T {
            \\            if (self.len == 0) return null;
            \\            self.len -= 1;
            \\            return if (self.items_ptr) |p| p[self.len] else null;
            \\        }
            \\
            \\        pub fn get(self: @This(), idx: u64) ?T {
            \\            const i: usize = @intCast(idx);
            \\            if (i >= self.len) return null;
            \\            return if (self.items_ptr) |p| p[i] else null;
            \\        }
            \\
            \\        pub fn set(self: *@This(), idx: u64, val: T) bool {
            \\            const i: usize = @intCast(idx);
            \\            if (i >= self.len) return false;
            \\            if (self.items_ptr) |p| p[i] = val;
            \\            return true;
            \\        }
            \\
            \\        pub fn swapRemove(self: *@This(), idx: u64) ?T {
            \\            const i: usize = @intCast(idx);
            \\            if (i >= self.len) return null;
            \\            const p = self.items_ptr orelse return null;
            \\            const removed = p[i];
            \\            self.len -= 1;
            \\            if (i != self.len) p[i] = p[self.len];
            \\            return removed;
            \\        }
            \\
            \\        pub fn clear(self: *@This()) void {
            \\            self.len = 0;
            \\        }
            \\
            \\        pub fn asSlice(self: @This()) []const T {
            \\            if (self.len == 0) return &[_]T{};
            \\            return if (self.items_ptr) |p| p[0..self.len] else &[_]T{};
            \\        }
            \\
            \\        pub fn mutSlice(self: *@This()) []T {
            \\            const empty = @as([*]T, @ptrFromInt(@alignOf(T)))[0..0];
            \\            if (self.len == 0) return empty;
            \\            return if (self.items_ptr) |p| p[0..self.len] else empty;
            \\        }
            \\
            \\        pub fn slice(self: @This(), lo: usize, hi: usize) []T {
            \\            const empty = @as([*]T, @ptrFromInt(@alignOf(T)))[0..0];
            \\            const p = self.items_ptr orelse return empty;
            \\            return p[lo..hi];
            \\        }
            \\
            \\        pub fn deinit(self: @This()) void {
            \\            if (@sizeOf(T) > 0 and self.cap > 0) {
            \\                if (self.items_ptr) |p| aethel_gpa.free(p[0..self.cap]);
            \\            }
            \\        }
            \\    };
            \\}
            \\
            \\fn AethelMap(comptime K: type, comptime V: type) type {
            \\    return AethelMapWith(K, V, aethelKeyDictionary(K));
            \\}
            \\fn AethelMapWith(comptime K: type, comptime V: type, comptime KeyDictionary: type) type {
            \\    return struct {
            \\        ctrl: ?[*]align(64) u8 = null,
            \\        keys: ?[*]K = null,
            \\        vals: ?[*]V = null,
            \\        len: usize = 0,
            \\        used: usize = 0,
            \\        cap: usize = 0,
            \\
            \\        pub fn new() @This() {
            \\            return .{};
            \\        }
            \\
            \\        pub fn withCapacity(req_cap: u64) @This() {
            \\            var self = @This(){};
            \\            if (req_cap > 0) {
            \\                var c: usize = 8;
            \\                while (c * 7 < @as(usize, @intCast(req_cap)) * 8) c *= 2;
            \\                self.rehash(c);
            \\            }
            \\            return self;
            \\        }
            \\
            \\        fn rehash(self: *@This(), new_cap: usize) void {
            \\            const new_ctrl = aethel_gpa.alignedAlloc(u8, .@"64", new_cap) catch @panic("aethel: out of memory");
            \\            @memset(new_ctrl, 0);
            \\            const new_keys = aethel_gpa.alloc(K, new_cap) catch @panic("aethel: out of memory");
            \\            const new_vals = aethel_gpa.alloc(V, new_cap) catch @panic("aethel: out of memory");
            \\            const mask = new_cap - 1;
            \\            var new_len: usize = 0;
            \\            if (self.cap > 0 and self.ctrl != null and self.keys != null and self.vals != null) {
            \\                const oc = self.ctrl.?;
            \\                const ok = self.keys.?;
            \\                const ov = self.vals.?;
            \\                for (0..self.cap) |i| {
            \\                    if ((oc[i] & 0x80) != 0) {
            \\                        const k = ok[i];
            \\                        const h = KeyDictionary.hash(k);
            \\                        const h2: u8 = @as(u8, @truncate((h >> 57) & 0x7F)) | 0x80;
            \\                        var idx: usize = @intCast(h & mask);
            \\                        while (new_ctrl[idx] != 0) idx = (idx + 1) & mask;
            \\                        new_ctrl[idx] = h2;
            \\                        new_keys[idx] = k;
            \\                        new_vals[idx] = ov[i];
            \\                        new_len += 1;
            \\                    }
            \\                }
            \\                aethel_gpa.free(oc[0..self.cap]);
            \\                aethel_gpa.free(ok[0..self.cap]);
            \\                aethel_gpa.free(ov[0..self.cap]);
            \\            }
            \\            self.ctrl = new_ctrl.ptr;
            \\            self.keys = new_keys.ptr;
            \\            self.vals = new_vals.ptr;
            \\            self.cap = new_cap;
            \\            self.len = new_len;
            \\            self.used = new_len;
            \\        }
            \\
            \\        pub fn insert(self: *@This(), k: K, v: V) ?V {
            \\            if (self.cap == 0) {
            \\                self.rehash(8);
            \\            } else if ((self.used + 1) * 8 > self.cap * 7) {
            \\                const next_cap = if (self.len * 2 <= self.cap) self.cap else self.cap * 2;
            \\                self.rehash(next_cap);
            \\            }
            \\            const c = self.ctrl.?;
            \\            const ks = self.keys.?;
            \\            const vs = self.vals.?;
            \\            const mask = self.cap - 1;
            \\            const h = KeyDictionary.hash(k);
            \\            const h2: u8 = @as(u8, @truncate((h >> 57) & 0x7F)) | 0x80;
            \\            var idx: usize = @intCast(h & mask);
            \\            var first_tomb: ?usize = null;
            \\            while (true) {
            \\                const slot = c[idx];
            \\                if (slot == 0) {
            \\                    const dst = first_tomb orelse idx;
            \\                    if (first_tomb == null) self.used += 1;
            \\                    c[dst] = h2;
            \\                    ks[dst] = k;
            \\                    vs[dst] = v;
            \\                    self.len += 1;
            \\                    return null;
            \\                }
            \\                if (slot == 1) {
            \\                    if (first_tomb == null) first_tomb = idx;
            \\                } else if (slot == h2 and KeyDictionary.eq(ks[idx], k)) {
            \\                    const prev = vs[idx];
            \\                    vs[idx] = v;
            \\                    return prev;
            \\                }
            \\                idx = (idx + 1) & mask;
            \\            }
            \\        }
            \\
            \\        pub fn put(self: *@This(), k: K, v: V) void {
            \\            _ = self.insert(k, v);
            \\        }
            \\
            \\        pub fn get(self: @This(), k: K) ?V {
            \\            if (self.cap == 0 or self.len == 0) return null;
            \\            const c = self.ctrl orelse return null;
            \\            const ks = self.keys orelse return null;
            \\            const vs = self.vals orelse return null;
            \\            const mask = self.cap - 1;
            \\            const h = KeyDictionary.hash(k);
            \\            const h2: u8 = @as(u8, @truncate((h >> 57) & 0x7F)) | 0x80;
            \\            var idx: usize = @intCast(h & mask);
            \\            while (true) {
            \\                const slot = c[idx];
            \\                if (slot == 0) return null;
            \\                if (slot == h2 and KeyDictionary.eq(ks[idx], k)) return vs[idx];
            \\                idx = (idx + 1) & mask;
            \\            }
            \\        }
            \\
            \\        pub fn contains(self: @This(), k: K) bool {
            \\            return self.get(k) != null;
            \\        }
            \\
            \\        pub fn remove(self: *@This(), k: K) ?V {
            \\            if (self.cap == 0 or self.len == 0) return null;
            \\            const c = self.ctrl orelse return null;
            \\            const ks = self.keys orelse return null;
            \\            const vs = self.vals orelse return null;
            \\            const mask = self.cap - 1;
            \\            const h = KeyDictionary.hash(k);
            \\            const h2: u8 = @as(u8, @truncate((h >> 57) & 0x7F)) | 0x80;
            \\            var idx: usize = @intCast(h & mask);
            \\            while (true) {
            \\                const slot = c[idx];
            \\                if (slot == 0) return null;
            \\                if (slot == h2 and KeyDictionary.eq(ks[idx], k)) {
            \\                    c[idx] = 1;
            \\                    self.len -= 1;
            \\                    return vs[idx];
            \\                }
            \\                idx = (idx + 1) & mask;
            \\            }
            \\        }
            \\
            \\        pub fn clear(self: *@This()) void {
            \\            if (self.cap > 0) {
            \\                if (self.ctrl) |c| @memset(c[0..self.cap], 0);
            \\            }
            \\            self.len = 0;
            \\            self.used = 0;
            \\        }
            \\
            \\        pub fn deinit(self: @This()) void {
            \\            if (self.cap > 0) {
            \\                if (self.ctrl) |c| aethel_gpa.free(c[0..self.cap]);
            \\                if (self.keys) |ks| aethel_gpa.free(ks[0..self.cap]);
            \\                if (self.vals) |vs| aethel_gpa.free(vs[0..self.cap]);
            \\            }
            \\        }
            \\    };
            \\}
            \\
            \\fn AethelSet(comptime K: type) type {
            \\    return AethelSetWith(K, aethelKeyDictionary(K));
            \\}
            \\fn AethelSetWith(comptime K: type, comptime KeyDictionary: type) type {
            \\    return struct {
            \\        ctrl: ?[*]align(64) u8 = null,
            \\        keys: ?[*]K = null,
            \\        len: usize = 0,
            \\        used: usize = 0,
            \\        cap: usize = 0,
            \\
            \\        pub fn new() @This() {
            \\            return .{};
            \\        }
            \\
            \\        pub fn withCapacity(req_cap: u64) @This() {
            \\            var self = @This(){};
            \\            if (req_cap > 0) {
            \\                var c: usize = 8;
            \\                while (c * 7 < @as(usize, @intCast(req_cap)) * 8) c *= 2;
            \\                self.rehash(c);
            \\            }
            \\            return self;
            \\        }
            \\
            \\        fn rehash(self: *@This(), new_cap: usize) void {
            \\            const new_ctrl = aethel_gpa.alignedAlloc(u8, .@"64", new_cap) catch @panic("aethel: out of memory");
            \\            @memset(new_ctrl, 0);
            \\            const new_keys = aethel_gpa.alloc(K, new_cap) catch @panic("aethel: out of memory");
            \\            const mask = new_cap - 1;
            \\            var new_len: usize = 0;
            \\            if (self.cap > 0 and self.ctrl != null and self.keys != null) {
            \\                const oc = self.ctrl.?;
            \\                const ok = self.keys.?;
            \\                for (0..self.cap) |i| {
            \\                    if ((oc[i] & 0x80) != 0) {
            \\                        const k = ok[i];
            \\                        const h = KeyDictionary.hash(k);
            \\                        const h2: u8 = @as(u8, @truncate((h >> 57) & 0x7F)) | 0x80;
            \\                        var idx: usize = @intCast(h & mask);
            \\                        while (new_ctrl[idx] != 0) idx = (idx + 1) & mask;
            \\                        new_ctrl[idx] = h2;
            \\                        new_keys[idx] = k;
            \\                        new_len += 1;
            \\                    }
            \\                }
            \\                aethel_gpa.free(oc[0..self.cap]);
            \\                aethel_gpa.free(ok[0..self.cap]);
            \\            }
            \\            self.ctrl = new_ctrl.ptr;
            \\            self.keys = new_keys.ptr;
            \\            self.cap = new_cap;
            \\            self.len = new_len;
            \\            self.used = new_len;
            \\        }
            \\
            \\        pub fn insert(self: *@This(), k: K) bool {
            \\            if (self.cap == 0) {
            \\                self.rehash(8);
            \\            } else if ((self.used + 1) * 8 > self.cap * 7) {
            \\                const next_cap = if (self.len * 2 <= self.cap) self.cap else self.cap * 2;
            \\                self.rehash(next_cap);
            \\            }
            \\            const c = self.ctrl.?;
            \\            const ks = self.keys.?;
            \\            const mask = self.cap - 1;
            \\            const h = KeyDictionary.hash(k);
            \\            const h2: u8 = @as(u8, @truncate((h >> 57) & 0x7F)) | 0x80;
            \\            var idx: usize = @intCast(h & mask);
            \\            var first_tomb: ?usize = null;
            \\            while (true) {
            \\                const slot = c[idx];
            \\                if (slot == 0) {
            \\                    const dst = first_tomb orelse idx;
            \\                    if (first_tomb == null) self.used += 1;
            \\                    c[dst] = h2;
            \\                    ks[dst] = k;
            \\                    self.len += 1;
            \\                    return true;
            \\                }
            \\                if (slot == 1) {
            \\                    if (first_tomb == null) first_tomb = idx;
            \\                } else if (slot == h2 and KeyDictionary.eq(ks[idx], k)) {
            \\                    return false;
            \\                }
            \\                idx = (idx + 1) & mask;
            \\            }
            \\        }
            \\
            \\        pub fn contains(self: @This(), k: K) bool {
            \\            if (self.cap == 0 or self.len == 0) return false;
            \\            const c = self.ctrl orelse return false;
            \\            const ks = self.keys orelse return false;
            \\            const mask = self.cap - 1;
            \\            const h = KeyDictionary.hash(k);
            \\            const h2: u8 = @as(u8, @truncate((h >> 57) & 0x7F)) | 0x80;
            \\            var idx: usize = @intCast(h & mask);
            \\            while (true) {
            \\                const slot = c[idx];
            \\                if (slot == 0) return false;
            \\                if (slot == h2 and KeyDictionary.eq(ks[idx], k)) return true;
            \\                idx = (idx + 1) & mask;
            \\            }
            \\        }
            \\
            \\        pub fn remove(self: *@This(), k: K) bool {
            \\            if (self.cap == 0 or self.len == 0) return false;
            \\            const c = self.ctrl orelse return false;
            \\            const ks = self.keys orelse return false;
            \\            const mask = self.cap - 1;
            \\            const h = KeyDictionary.hash(k);
            \\            const h2: u8 = @as(u8, @truncate((h >> 57) & 0x7F)) | 0x80;
            \\            var idx: usize = @intCast(h & mask);
            \\            while (true) {
            \\                const slot = c[idx];
            \\                if (slot == 0) return false;
            \\                if (slot == h2 and KeyDictionary.eq(ks[idx], k)) {
            \\                    c[idx] = 1;
            \\                    self.len -= 1;
            \\                    return true;
            \\                }
            \\                idx = (idx + 1) & mask;
            \\            }
            \\        }
            \\
            \\        pub fn clear(self: *@This()) void {
            \\            if (self.cap > 0) {
            \\                if (self.ctrl) |c| @memset(c[0..self.cap], 0);
            \\            }
            \\            self.len = 0;
            \\            self.used = 0;
            \\        }
            \\
            \\        pub fn deinit(self: @This()) void {
            \\            if (self.cap > 0) {
            \\                if (self.ctrl) |c| aethel_gpa.free(c[0..self.cap]);
            \\                if (self.keys) |ks| aethel_gpa.free(ks[0..self.cap]);
            \\            }
            \\        }
            \\    };
            \\}
            \\
            \\fn AethelDeque(comptime T: type) type {
            \\    return struct {
            \\        buf: ?[*]T = null,
            \\        head: usize = 0,
            \\        len: usize = 0,
            \\        cap: usize = 0,
            \\
            \\        pub fn new() @This() {
            \\            return .{};
            \\        }
            \\
            \\        pub fn withCapacity(req_cap: u64) @This() {
            \\            var self = @This(){};
            \\            if (req_cap > 0) self.ensureCap(@intCast(req_cap));
            \\            return self;
            \\        }
            \\
            \\        fn ensureCap(self: *@This(), min_cap: usize) void {
            \\            if (min_cap <= self.cap) return;
            \\            var new_cap: usize = if (self.cap == 0) 8 else self.cap * 2;
            \\            while (new_cap < min_cap) new_cap *= 2;
            \\            const new_buf = aethel_gpa.alloc(T, new_cap) catch @panic("aethel: out of memory");
            \\            if (self.buf) |old_p| {
            \\                const mask = self.cap - 1;
            \\                for (0..self.len) |i| {
            \\                    new_buf[i] = old_p[(self.head + i) & mask];
            \\                }
            \\                if (self.cap > 0) aethel_gpa.free(old_p[0..self.cap]);
            \\            }
            \\            self.buf = new_buf.ptr;
            \\            self.head = 0;
            \\            self.cap = new_cap;
            \\        }
            \\
            \\        pub fn pushBack(self: *@This(), val: T) void {
            \\            if (self.len == self.cap) self.ensureCap(self.len + 1);
            \\            const p = self.buf.?;
            \\            const idx = (self.head + self.len) & (self.cap - 1);
            \\            p[idx] = val;
            \\            self.len += 1;
            \\        }
            \\
            \\        pub fn pushFront(self: *@This(), val: T) void {
            \\            if (self.len == self.cap) self.ensureCap(self.len + 1);
            \\            const p = self.buf.?;
            \\            self.head = (self.head + self.cap - 1) & (self.cap - 1);
            \\            p[self.head] = val;
            \\            self.len += 1;
            \\        }
            \\
            \\        pub fn popFront(self: *@This()) ?T {
            \\            if (self.len == 0) return null;
            \\            const p = self.buf orelse return null;
            \\            const v = p[self.head];
            \\            self.head = (self.head + 1) & (self.cap - 1);
            \\            self.len -= 1;
            \\            return v;
            \\        }
            \\
            \\        pub fn popBack(self: *@This()) ?T {
            \\            if (self.len == 0) return null;
            \\            const p = self.buf orelse return null;
            \\            self.len -= 1;
            \\            const idx = (self.head + self.len) & (self.cap - 1);
            \\            return p[idx];
            \\        }
            \\
            \\        pub fn get(self: @This(), idx: u64) ?T {
            \\            const i: usize = @intCast(idx);
            \\            if (i >= self.len) return null;
            \\            const p = self.buf orelse return null;
            \\            return p[(self.head + i) & (self.cap - 1)];
            \\        }
            \\
            \\        pub fn clear(self: *@This()) void {
            \\            self.head = 0;
            \\            self.len = 0;
            \\        }
            \\
            \\        pub fn deinit(self: @This()) void {
            \\            if (self.cap > 0) {
            \\                if (self.buf) |p| aethel_gpa.free(p[0..self.cap]);
            \\            }
            \\        }
            \\    };
            \\}
            \\
            \\
        );
    }

    pub fn emitSliceIndexExpr(self: *Emitter, expr: *const ast.Expr) Io.Writer.Error!void {
        if (self.isUnsizedIntLit(expr)) |lit| {
            if (!lit.negative) {
                try self.w.print("{d}", .{lit.mag});
                return;
            }
        }
        try self.w.writeAll("@as(usize, @intCast(");
        try self.emitExpr(expr);
        try self.w.writeAll("))");
    }

    pub fn emitIdent(self: *Emitter, name: []const u8) Io.Writer.Error!void {
        if (isZigKeyword(name)) {
            try self.w.print("@\"{s}\"", .{name});
        } else {
            try self.w.writeAll(name);
        }
    }

    pub fn recordRecordIdxOfTy(ty: *const sema.Ty) ?usize {
        return switch (ty.*) {
            .record => |ri| ri,
            .applied => |ap| if (ap.kind == .record) ap.decl_idx else null,
            .view => |v| recordRecordIdxOfTy(v.target),
            .path_borrow => |pb| recordRecordIdxOfTy(pb.base),
            else => null,
        };
    }

    pub fn findRecordFieldIdx(rec: *const sema.CheckedRecord, fname: []const u8) ?usize {
        for (rec.fields, 0..) |cf, fi| {
            if (std.mem.eql(u8, cf.name, fname)) return fi;
        }
        return null;
    }

    pub fn findCheckedRecordIndex(self: *const Emitter, name: []const u8) ?usize {
        for (self.checked.records, 0..) |r, idx| {
            if (std.mem.eql(u8, r.name, name)) return idx;
        }
        return null;
    }

    pub fn findCheckedADTIndex(self: *const Emitter, name: []const u8) ?usize {
        for (self.checked.adts, 0..) |a, idx| {
            if (std.mem.eql(u8, a.name, name)) return idx;
        }
        return null;
    }

    pub fn findCheckedFn(self: *const Emitter, name: []const u8) ?*const sema.CheckedFunction {
        for (self.checked.functions) |*f| {
            if (std.mem.eql(u8, f.name, name)) return f;
        }
        return null;
    }

    pub fn findCheckedVariant(
        self: *const Emitter,
        adt_name_opt: ?[]const u8,
        var_name: []const u8,
    ) ?struct { aidx: usize, vidx: usize } {
        if (adt_name_opt) |an| {
            if (self.findCheckedADTIndex(an)) |aidx| {
                for (self.checked.adts[aidx].variants, 0..) |v, vidx| {
                    if (std.mem.eql(u8, v.name, var_name)) return .{ .aidx = aidx, .vidx = vidx };
                }
            }
        }
        for (self.checked.adts, 0..) |adt_def, aidx| {
            for (adt_def.variants, 0..) |v, vidx| {
                if (std.mem.eql(u8, v.name, var_name)) return .{ .aidx = aidx, .vidx = vidx };
            }
        }
        return null;
    }

    pub fn emitConstDecl(self: *Emitter, decl: *const ast.Decl) Io.Writer.Error!void {
        const cd = decl.kind.const_decl;
        const cname = self.checked.declCanonicalName(decl.span.start) orelse self.sourceOf(cd.name);
        const cty = self.checked.constType(cname);
        try self.w.writeAll("const ");
        try self.emitIdent(cname);
        if (cty) |ty| {
            if (ty.* != .err) {
                try self.w.writeAll(": ");
                try self.emitTy(ty);
            }
        }
        try self.w.writeAll(" = ");
        if (cty) |ty| {
            try self.emitCoercedExpr(cd.value, ty);
        } else {
            try self.emitExpr(cd.value);
        }
        try self.w.writeAll(";\n");
    }

    pub fn emitInstanceDecl(self: *Emitter, inst: *const sema.CheckedInstance) Io.Writer.Error!void {
        if (inst.is_external_rust) {
            for (inst.methods) |cm| {
                const esym = cm.ext_sym orelse continue;
                try self.w.writeAll("extern \"c\" fn ");
                try self.emitIdent(esym);
                try self.w.writeByte('(');
                var first = true;
                for (cm.params, 0..) |pt, pi| {
                    const pname = if (cm.ast_method != null and pi < cm.ast_method.?.params.len)
                        self.sourceOf(cm.ast_method.?.params[pi].name)
                    else
                        "arg";
                    try self.emitCAbiParamSignature(pname, pt, &first);
                }
                try self.w.writeAll(") ");
                try self.emitTy(cm.ret);
                try self.w.writeAll(";\n");
            }
        }

        const is_generic = inst.type_params.len > 0 or inst.hkt_params.len > 0 or inst.constraints.len > 0;
        var struct_buf: Io.Writer.Allocating = .init(self.alloc);
        const outer_w = self.w;
        if (is_generic) {
            try outer_w.print("fn __Inst_{s}(", .{inst.name});
            var comma = false;
            for (inst.type_params) |tp| {
                if (comma) try outer_w.writeAll(", ");
                comma = true;
                try outer_w.print("comptime __T_{s}: type", .{tp});
            }
            for (inst.hkt_params) |hp| {
                if (comma) try outer_w.writeAll(", ");
                comma = true;
                try outer_w.print("comptime __F_{s}: fn (comptime type) type", .{hp});
            }
            for (0..inst.constraints.len) |ci| {
                if (comma) try outer_w.writeAll(", ");
                comma = true;
                try outer_w.print("comptime __W_{d}: type", .{ci});
            }
            try outer_w.writeAll(") type {\n");
            self.w = &struct_buf.writer;
            try self.w.writeAll("    return struct {\n        const __InstSelf = @This();\n");
            self.indent += 2;
        } else {
            try self.w.print("const __Inst_{s} = struct {{\n    const __InstSelf = @This();\n", .{inst.name});
            self.indent += 1;
        }

        for (inst.methods) |cm| {
            try self.writeIndent();
            try self.w.writeAll("pub fn ");
            try self.emitIdent(cm.local_name);
            try self.w.writeByte('(');
            var comma = false;
            for (cm.type_params) |tp| {
                if (comma) try self.w.writeAll(", ");
                comma = true;
                try self.w.print("comptime __T_{s}: type", .{tp});
            }
            const method_saved_w = self.w;
            var msig_buf: Io.Writer.Allocating = .init(self.alloc);
            self.w = &msig_buf.writer;
            if (cm.synth == .monad_map or cm.synth == .monad_ap) {
                for (cm.params, 0..) |pt, pi| {
                    if (comma) try self.w.writeAll(", ");
                    comma = true;
                    try self.w.print("arg{d}: ", .{pi});
                    if (pt.* == .fn_ty) try self.w.writeAll("anytype") else try self.emitTy(pt);
                }
                try self.w.writeAll(") ");
                try self.emitTy(cm.ret);
                try self.w.writeAll(" {\n");
                self.indent += 1;
                try self.writeIndent();
                if (cm.synth == .monad_map) {
                    try self.w.print("return __InstSelf.bind(", .{});
                    if (cm.type_params.len >= 2) {
                        try self.w.print("__T_{s}, __T_{s}, ", .{ cm.type_params[0], cm.type_params[1] });
                    }
                    try self.w.writeAll("arg0, struct { f_cb: @TypeOf(arg1), pub fn call(s: @This(), x: ");
                    if (cm.type_params.len >= 1) try self.w.print("__T_{s}", .{cm.type_params[0]}) else try self.w.writeAll("anytype");
                    try self.w.writeAll(") ");
                    try self.emitTy(cm.ret);
                    try self.w.writeAll(" { return __InstSelf.pure(");
                    if (cm.type_params.len >= 2) try self.w.print("__T_{s}, ", .{cm.type_params[1]}) else if (cm.type_params.len >= 1) try self.w.print("__T_{s}, ", .{cm.type_params[0]});
                    try self.w.writeAll("aethelCall(s.f_cb, .{ x })); } }{ .f_cb = arg1 });\n");
                } else {
                    try self.w.writeAll("return __InstSelf.bind(");
                    if (cm.type_params.len >= 2) {
                        try self.w.print("__T_{s}, __T_{s}, ", .{ cm.type_params[0], cm.type_params[1] });
                    }
                    try self.w.writeAll("arg0, struct { mx_val: @TypeOf(arg1), pub fn call(s: @This(), f_fn: anytype) ");
                    try self.emitTy(cm.ret);
                    try self.w.writeAll(" { return __InstSelf.fmap(");
                    if (cm.type_params.len >= 2) try self.w.print("__T_{s}, __T_{s}, ", .{ cm.type_params[0], cm.type_params[1] });
                    try self.w.writeAll("s.mx_val, f_fn); } }{ .mx_val = arg1 });\n");
                }
                self.indent -= 1;
                try self.writeIndent();
                try self.w.writeAll("}\n");
                self.w = method_saved_w;
                try self.w.writeAll(msig_buf.written());
                continue;
            }
            for (cm.params, 0..) |pt, pi| {
                if (comma) try self.w.writeAll(", ");
                comma = true;
                const pname = if (cm.ast_method != null and pi < cm.ast_method.?.params.len)
                    self.sourceOf(cm.ast_method.?.params[pi].name)
                else
                    std.fmt.allocPrint(self.alloc, "arg{d}", .{pi}) catch "arg";
                try self.emitIdent(pname);
                try self.w.writeAll(": ");
                if (pt.* == .fn_ty) try self.w.writeAll("anytype") else try self.emitTy(pt);
            }
            try self.w.writeAll(") ");
            try self.emitTy(cm.ret);
            try self.w.writeAll(" {\n");
            self.indent += 1;

            var mbody_buf: Io.Writer.Allocating = .init(self.alloc);
            self.w = &mbody_buf.writer;
            if (cm.ext_sym) |esym| {
                try self.writeIndent();
                if (!isVoidTy(cm.ret)) try self.w.writeAll("return ");
                try self.emitIdent(esym);
                try self.w.writeByte('(');
                for (cm.params, 0..) |_, pi| {
                    if (pi > 0) try self.w.writeAll(", ");
                    const pname = if (cm.ast_method != null and pi < cm.ast_method.?.params.len)
                        self.sourceOf(cm.ast_method.?.params[pi].name)
                    else
                        std.fmt.allocPrint(self.alloc, "arg{d}", .{pi}) catch "arg";
                    try self.emitIdent(pname);
                }
                try self.w.writeAll(");\n");
            } else if (cm.ast_method) |im| {
                const prev_ret = self.current_fn_ret;
                self.current_fn_ret = cm.ret;
                defer self.current_fn_ret = prev_ret;
                const sv_mark = self.pushScopeVars();
                defer self.popScopeVars(sv_mark);
                for (im.params, 0..) |p, pi| {
                    const pn = self.sourceOf(p.name);
                    const pty: ?*const sema.Ty = if (pi < cm.params.len) cm.params[pi] else null;
                    self.bindScopeVar(pn, pty, false);
                    if (!self.blockMentionsIdent(&im.body, pn)) {
                        try self.writeIndent();
                        try self.w.writeAll("_ = ");
                        try self.emitIdent(pn);
                        try self.w.writeAll(";\n");
                    }
                }
                const im_use = try self.emitStmtsWithRest(im.body.stmts, im.body.tail);
                if (im_use) |us| {
                    if (!self.useResultIsVoid(us)) {
                        try self.writeIndent();
                        try self.w.writeAll("return ");
                        try self.emitUseValueExpr(us);
                        try self.w.writeAll(";\n");
                    }
                } else if (im.body.tail) |tail| {
                    if (isVoidTy(cm.ret)) {
                        try self.emitTailStmt(tail);
                    } else {
                        try self.writeIndent();
                        try self.w.writeAll("return ");
                        try self.emitCoercedExpr(tail, cm.ret);
                        try self.w.writeAll(";\n");
                    }
                }
            }
            self.indent -= 1;
            try self.writeIndent();
            try self.w.writeAll("}\n");

            self.w = method_saved_w;
            try self.w.writeAll(msig_buf.written());
            for (cm.type_params) |tp| {
                const tsym = std.fmt.allocPrint(self.alloc, "__T_{s}", .{tp}) catch continue;
                if (std.mem.indexOf(u8, msig_buf.written(), tsym) == null and
                    std.mem.indexOf(u8, mbody_buf.written(), tsym) == null)
                {
                    try self.writeIndent();
                    try self.w.print("    _ = {s};\n", .{tsym});
                }
            }
            try self.w.writeAll(mbody_buf.written());
        }

        if (is_generic) {
            self.indent -= 2;
            self.w = outer_w;
            const sbody = struct_buf.written();
            for (inst.type_params) |tp| {
                const tsym = std.fmt.allocPrint(self.alloc, "__T_{s}", .{tp}) catch continue;
                if (std.mem.indexOf(u8, sbody, tsym) == null) {
                    try outer_w.print("    _ = {s};\n", .{tsym});
                }
            }
            for (inst.hkt_params) |hp| {
                const hsym = std.fmt.allocPrint(self.alloc, "__F_{s}", .{hp}) catch continue;
                if (std.mem.indexOf(u8, sbody, hsym) == null) {
                    try outer_w.print("    _ = {s};\n", .{hsym});
                }
            }
            for (0..inst.constraints.len) |ci| {
                const wsym = std.fmt.allocPrint(self.alloc, "__W_{d}", .{ci}) catch continue;
                if (std.mem.indexOf(u8, sbody, wsym) == null) {
                    try outer_w.print("    _ = {s};\n", .{wsym});
                }
            }
            try outer_w.writeAll(sbody);
            try outer_w.writeAll("    };\n}\n");
        } else {
            self.indent -= 1;
            try self.w.writeAll("};\n");
        }
    }

    pub fn emitFnDecl(self: *Emitter, decl: *const ast.Decl) Io.Writer.Error!void {
        const fd = decl.kind.fn_decl;
        const fname = self.checked.declCanonicalName(decl.span.start) orelse self.sourceOf(fd.name);
        const cf = self.findCheckedFn(fname);
        const is_main = std.mem.eql(u8, fname, "main");
        const ret_ty: ?*const sema.Ty = if (cf) |f| f.ret_type else null;

        try self.w.writeAll("fn ");
        if (is_main) {
            try self.w.writeAll("aethel_main");
        } else {
            try self.emitIdent(fname);
        }
        try self.w.writeByte('(');
        var need_comma = false;
        if (cf) |f| {
            for (f.type_params) |tp| {
                if (need_comma) try self.w.writeAll(", ");
                need_comma = true;
                try self.w.print("comptime __T_{s}: type", .{tp});
            }
            for (f.hkt_params) |hp| {
                if (need_comma) try self.w.writeAll(", ");
                need_comma = true;
                try self.w.print("comptime __F_{s}: fn (comptime type) type", .{hp});
            }
            for (0..f.constraint_count) |wi| {
                if (need_comma) try self.w.writeAll(", ");
                need_comma = true;
                try self.w.print("comptime __W_{d}: type", .{wi});
            }
        }
        var mut_slice_count: usize = 0;
        var has_fn_param = false;
        var has_owned_param = false;
        for (fd.params, 0..) |_, pi| {
            const pty: ?*const sema.Ty = if (cf != null and pi < cf.?.param_types.len) cf.?.param_types[pi] else null;
            if (pty) |t| {
                if (t.* == .fn_ty) has_fn_param = true;
                if (isOwnedDynamicTy(t)) has_owned_param = true;
                if (t.* == .slice and t.slice.mutable) {
                    mut_slice_count += 1;
                } else if (t.* == .view and t.view.target.* == .slice and t.view.mode == .exclusive and t.view.target.slice.mutable) {
                    mut_slice_count += 1;
                }
            }
        }
        const wrap_noalias = !is_main and mut_slice_count >= 1 and !has_fn_param and !has_owned_param and
            (cf == null or (cf.?.type_params.len == 0 and cf.?.hkt_params.len == 0 and cf.?.constraint_count == 0));

        const param_names = self.alloc.alloc([]const u8, fd.params.len) catch return error.WriteFailed;
        for (fd.params, param_names) |param, *name| {
            const source_name = self.sourceOf(param.name);
            name.* = if (self.findCheckedFn(source_name) != null)
                std.fmt.allocPrint(self.alloc, "{s}__sh_{d}", .{ source_name, self.nextLabel() }) catch return error.WriteFailed
            else
                source_name;
        }

        var fn_sig_rest: Io.Writer.Allocating = .init(self.alloc);
        const fn_outer_w = self.w;
        self.w = &fn_sig_rest.writer;
        for (fd.params, 0..) |p, pi| {
            if (need_comma) try self.w.writeAll(", ");
            need_comma = true;
            const pty: ?*const sema.Ty = if (cf != null and pi < cf.?.param_types.len) cf.?.param_types[pi] else null;
            const pname = self.sourceOf(p.name);
            const is_owned = isOwnedDynamicTy(pty);
            const has_mv = is_owned and self.stmtsMayMoveIdent(fd.body.stmts, fd.body.tail, pname);
            const is_mut_by_val = (p.mutable or has_mv) and !(pty != null and isPointerType(pty.?));
            if (wrap_noalias) {
                try self.w.print("__na_in_{d}", .{pi});
            } else if (is_mut_by_val) {
                try self.w.print("__param_{s}", .{pname});
            } else {
                try self.emitIdent(param_names[pi]);
            }
            try self.w.writeAll(": ");
            if (pty != null and pty.?.* == .fn_ty) {
                try self.w.writeAll("anytype");
            } else if (pty) |t| {
                try self.emitTy(t);
            } else if (p.ty) |pt| {
                try self.emitAstType(pt);
            } else {
                try self.w.writeAll("usize");
            }
        }
        try self.w.writeAll(") ");
        if (ret_ty) |rt| {
            if (rt.* == .fn_ty) {
                try self.w.writeAll("AethelClosure(");
                try self.emitTy(rt);
                try self.w.writeByte(')');
            } else {
                try self.emitTy(rt);
            }
        } else if (fd.ret) |rt| {
            try self.emitAstType(rt);
        } else {
            try self.w.writeAll("void");
        }
        try self.w.writeAll(" {\n");

        self.indent += 1;
        const prev_ret = self.current_fn_ret;
        self.current_fn_ret = ret_ty;
        defer self.current_fn_ret = prev_ret;
        const sv_mark = self.pushScopeVars();
        defer self.popScopeVars(sv_mark);

        var fn_body_buf: Io.Writer.Allocating = .init(self.alloc);
        self.w = &fn_body_buf.writer;
        // Bind mutable by-value params to local `var` and silence genuinely unused parameter warnings.
        for (fd.params, 0..) |p, pi| {
            const pty: ?*const sema.Ty = if (cf != null and pi < cf.?.param_types.len) cf.?.param_types[pi] else null;
            const pname = self.sourceOf(p.name);
            const is_owned = isOwnedDynamicTy(pty);
            const has_mv = is_owned and self.stmtsMayMoveIdent(fd.body.stmts, fd.body.tail, pname);
            const is_mut_by_val = (p.mutable or has_mv) and !(pty != null and isPointerType(pty.?));
            const is_var_or_ptr = is_mut_by_val or (pty != null and isPointerType(pty.?));
            self.scope_vars.append(self.alloc, .{
                .name = pname,
                .zig_name = param_names[pi],
                .ty = pty,
                .is_mut = is_var_or_ptr,
                .is_owned_dyn = is_owned,
                .has_moved_flag = has_mv,
            }) catch return error.WriteFailed;
            if (is_mut_by_val) {
                try self.writeIndent();
                try self.w.writeAll("var ");
                try self.emitIdent(param_names[pi]);
                if (pty != null and pty.?.* != .fn_ty) {
                    try self.w.writeAll(": ");
                    try self.emitTy(pty.?);
                } else if (pty == null) {
                    try self.w.writeAll(": usize");
                }
                try self.w.print(" = __param_{s};\n", .{pname});
                if (!has_mv and !self.blockMutatesOrBorrowsIdent(&fd.body, pname)) {
                    try self.writeIndent();
                    try self.w.writeAll("_ = &");
                    try self.emitIdent(param_names[pi]);
                    try self.w.writeAll(";\n");
                }
            } else if (!is_owned and !self.blockMentionsIdent(&fd.body, pname)) {
                try self.writeIndent();
                try self.w.writeAll("_ = ");
                try self.emitIdent(param_names[pi]);
                try self.w.writeAll(";\n");
            }
            if (is_owned) {
                try self.writeIndent();
                try self.w.writeAll("defer ");
                try self.emitIdent(param_names[pi]);
                try self.w.writeAll(".deinit();\n");
            }
        }

        const fd_use = try self.emitStmtsWithRest(fd.body.stmts, fd.body.tail);
        if (fd_use) |us| {
            const ret_is_void = if (ret_ty) |rt| isVoidTy(rt) else (fd.ret == null);
            if (!ret_is_void and !self.useResultIsVoid(us)) {
                try self.writeIndent();
                try self.w.writeAll("return ");
                try self.emitUseValueExpr(us);
                try self.w.writeAll(";\n");
            }
        } else if (fd.body.tail) |tail| {
            const ret_is_void = if (ret_ty) |rt| isVoidTy(rt) else (fd.ret == null);
            if (ret_is_void) {
                try self.emitTailStmt(tail);
            } else {
                try self.writeIndent();
                try self.w.writeAll("return ");
                if (ret_ty) |rt| {
                    try self.emitCoercedExpr(tail, rt);
                } else {
                    try self.emitExpr(tail);
                }
                try self.w.writeAll(";\n");
            }
        }
        self.indent -= 1;
        try self.w.writeAll("}\n");

        self.w = fn_outer_w;
        try fn_outer_w.writeAll(fn_sig_rest.written());

        if (wrap_noalias) {
            const ret_is_void = if (ret_ty) |rt| isVoidTy(rt) else (fd.ret == null);
            try fn_outer_w.writeAll(if (ret_is_void) "    @call(.always_inline, (struct {\n        fn __noalias_body(" else "    return @call(.always_inline, (struct {\n        fn __noalias_body(");
            for (fd.params, 0..) |p, pi| {
                if (pi > 0) try fn_outer_w.writeAll(", ");
                const pty: ?*const sema.Ty = if (cf != null and pi < cf.?.param_types.len) cf.?.param_types[pi] else null;
                const pname = self.sourceOf(p.name);
                if (pty != null and (pty.?.* == .slice or (pty.?.* == .view and pty.?.view.target.* == .slice))) {
                    const mutable = if (pty.?.* == .slice) pty.?.slice.mutable else (pty.?.view.mode == .exclusive and pty.?.view.target.slice.mutable);
                    const elem = if (pty.?.* == .slice) pty.?.slice.elem else pty.?.view.target.slice.elem;
                    try fn_outer_w.print("noalias __na_{d}_ptr: [*]", .{pi});
                    if (!mutable) try fn_outer_w.writeAll("const ");
                    var el_buf: Io.Writer.Allocating = .init(self.alloc);
                    const saved_w = self.w;
                    self.w = &el_buf.writer;
                    try self.emitTy(elem);
                    self.w = saved_w;
                    try fn_outer_w.writeAll(el_buf.written());
                    try fn_outer_w.print(", __na_{d}_len: usize", .{pi});
                } else {
                    const prev_w = self.w;
                    var na_pbuf: Io.Writer.Allocating = .init(self.alloc);
                    self.w = &na_pbuf.writer;
                    try self.emitIdent(param_names[pi]);
                    self.w = prev_w;
                    const p_id = na_pbuf.written();
                    const is_owned = isOwnedDynamicTy(pty);
                    const has_mv = is_owned and self.stmtsMayMoveIdent(fd.body.stmts, fd.body.tail, pname);
                    const is_mut_by_val = (p.mutable or has_mv) and !(pty != null and isPointerType(pty.?));
                    if (is_mut_by_val) {
                        try fn_outer_w.print("__param_{s}: ", .{pname});
                    } else {
                        try fn_outer_w.print("{s}: ", .{p_id});
                    }
                    var ty_buf: Io.Writer.Allocating = .init(self.alloc);
                    self.w = &ty_buf.writer;
                    if (pty) |t| {
                        try self.emitTy(t);
                    } else if (p.ty) |pt| {
                        try self.emitAstType(pt);
                    } else {
                        try self.w.writeAll("usize");
                    }
                    self.w = prev_w;
                    try fn_outer_w.writeAll(ty_buf.written());
                }
            }
            try fn_outer_w.writeAll(") ");
            {
                const prev_w = self.w;
                var rt_buf: Io.Writer.Allocating = .init(self.alloc);
                self.w = &rt_buf.writer;
                if (ret_ty) |rt| {
                    try self.emitTy(rt);
                } else if (fd.ret) |rt| {
                    try self.emitAstType(rt);
                } else {
                    try self.w.writeAll("void");
                }
                self.w = prev_w;
                try fn_outer_w.writeAll(rt_buf.written());
            }
            try fn_outer_w.writeAll(" {\n");
            for (fd.params, 0..) |p, pi| {
                const pty: ?*const sema.Ty = if (cf != null and pi < cf.?.param_types.len) cf.?.param_types[pi] else null;
                if (pty != null and (pty.?.* == .slice or (pty.?.* == .view and pty.?.view.target.* == .slice))) {
                    const pname = self.sourceOf(p.name);
                    const prev_w = self.w;
                    var sl_id_buf: Io.Writer.Allocating = .init(self.alloc);
                    self.w = &sl_id_buf.writer;
                    try self.emitIdent(param_names[pi]);
                    try self.w.writeAll(": ");
                    try self.emitTy(pty.?);
                    self.w = prev_w;
                    if (p.mutable) {
                        try fn_outer_w.print("            const __param_{s} = __na_{d}_ptr[0..__na_{d}_len];\n", .{ pname, pi, pi });
                    } else {
                        try fn_outer_w.print("            const {s} = __na_{d}_ptr[0..__na_{d}_len];\n", .{ sl_id_buf.written(), pi, pi });
                    }
                }
            }
            try fn_outer_w.writeAll(fn_body_buf.written());
            try fn_outer_w.writeAll("    }).__noalias_body, .{ ");
            var need_ca = false;
            for (fd.params, 0..) |_, pi| {
                const pty: ?*const sema.Ty = if (cf != null and pi < cf.?.param_types.len) cf.?.param_types[pi] else null;
                if (need_ca) try fn_outer_w.writeAll(", ");
                need_ca = true;
                if (pty != null and (pty.?.* == .slice or (pty.?.* == .view and pty.?.view.target.* == .slice))) {
                    try fn_outer_w.print("__na_in_{d}.ptr, __na_in_{d}.len", .{ pi, pi });
                } else {
                    try fn_outer_w.print("__na_in_{d}", .{pi});
                }
            }
            try fn_outer_w.writeAll(" });\n}\n");
        } else {
            if (cf) |f| {
                for (f.type_params) |tp| {
                    const tsym = std.fmt.allocPrint(self.alloc, "__T_{s}", .{tp}) catch continue;
                    if (std.mem.indexOf(u8, fn_sig_rest.written(), tsym) == null and
                        std.mem.indexOf(u8, fn_body_buf.written(), tsym) == null)
                    {
                        try fn_outer_w.print("    _ = {s};\n", .{tsym});
                    }
                }
                for (f.hkt_params) |hp| {
                    const hsym = std.fmt.allocPrint(self.alloc, "__F_{s}", .{hp}) catch continue;
                    if (std.mem.indexOf(u8, fn_sig_rest.written(), hsym) == null and
                        std.mem.indexOf(u8, fn_body_buf.written(), hsym) == null)
                    {
                        try fn_outer_w.print("    _ = {s};\n", .{hsym});
                    }
                }
                for (0..f.constraint_count) |wi| {
                    const wsym = std.fmt.allocPrint(self.alloc, "__W_{d}", .{wi}) catch continue;
                    if (std.mem.indexOf(u8, fn_sig_rest.written(), wsym) == null and
                        std.mem.indexOf(u8, fn_body_buf.written(), wsym) == null)
                    {
                        try fn_outer_w.print("    _ = {s};\n", .{wsym});
                    }
                }
            }
            try fn_outer_w.writeAll(fn_body_buf.written());
        }

        if (is_main) {
            try self.w.writeByte('\n');
            try self.w.writeAll("pub fn main(init: std.process.Init) void {\n");
            try self.w.writeAll("    aethel_io = init.io;\n");
            try self.w.writeAll("    aethel_raw_arena = init.arena.allocator();\n");
            try self.w.writeAll("    if (@import(\"builtin\").mode == .debug) { aethel_gpa = init.gpa; }\n");
            if (ret_ty != null and ret_ty.?.isInteger() != null) {
                try self.w.writeAll("    const status = aethel_main();\n");
                try self.w.writeAll("    if (status != 0) std.process.exit(@intCast(status));\n");
            } else if (ret_ty != null and !isVoidTy(ret_ty.?)) {
                try self.w.writeAll("    _ = aethel_main();\n");
            } else {
                try self.w.writeAll("    aethel_main();\n");
            }
            try self.w.writeAll("}\n");
        }
    }


    pub const emitTy = types_mod.emitTy;
    pub const emitAstType = types_mod.emitAstType;
    pub const isPureEnumADT = types_mod.isPureEnumADT;
    pub const isCompactPackedADT = types_mod.isCompactPackedADT;
    pub const isFieldPacked = types_mod.isFieldPacked;
    pub const recordHasPackedFields = types_mod.recordHasPackedFields;
    pub const recordPackRegion = types_mod.recordPackRegion;
    pub const recordBackingKind = types_mod.recordBackingKind;
    pub const tyBackingKind = types_mod.tyBackingKind;
    pub const emitBackingHelpers = types_mod.emitBackingHelpers;
    pub const emitTypeDecl = types_mod.emitTypeDecl;
    pub const emitPackCompactPayload = types_mod.emitPackCompactPayload;
    pub const emitUnpackCompactPayload = types_mod.emitUnpackCompactPayload;
    pub const emitADTZeroArgVariant = types_mod.emitADTZeroArgVariant;
    pub const emitADTConstruct = types_mod.emitADTConstruct;
    pub const emitExternDecl = ffi_bridge_mod.emitExternDecl;
    pub const isPointerType = ffi_bridge_mod.isPointerType;
    pub const findPathBorrowFieldIndices = ffi_bridge_mod.findPathBorrowFieldIndices;
    pub const emitCallbackCAbiFnPtrTy = ffi_bridge_mod.emitCallbackCAbiFnPtrTy;
    pub const emitCAbiParamSignature = ffi_bridge_mod.emitCAbiParamSignature;
    pub const emitExternalFnProto = ffi_bridge_mod.emitExternalFnProto;
    pub const hasExternMarshaledArg = ffi_bridge_mod.hasExternMarshaledArg;
    pub const emitExternCallbackTrampoline = ffi_bridge_mod.emitExternCallbackTrampoline;
    pub const isVecTyOrViewToVec = collections_mod.isVecTyOrViewToVec;
    pub const emitVecListLiteral = collections_mod.emitVecListLiteral;
    pub const emitStdIntrinsicRecv = collections_mod.emitStdIntrinsicRecv;
    pub const emitStdIntrinsicCall = collections_mod.emitStdIntrinsicCall;
    pub const emitPoolIntrinsicCall = collections_mod.emitPoolIntrinsicCall;
    pub const emitForStmt = loops_mod.emitForStmt;
    pub const matchPackedBoolLeaf = loops_mod.matchPackedBoolLeaf;
    pub const flattenAndLeaves = loops_mod.flattenAndLeaves;
    pub const tryEmitFusedPackedBoolConj = loops_mod.tryEmitFusedPackedBoolConj;
    pub const isSimdPrimitiveTy = loops_mod.isSimdPrimitiveTy;
    pub const eqSimdScalarTy = loops_mod.eqSimdScalarTy;
    pub const findOrAddSimdField = loops_mod.findOrAddSimdField;
    pub const inferSimdExprScalarTy = loops_mod.inferSimdExprScalarTy;
    pub const isSimdCmpOp = loops_mod.isSimdCmpOp;
    pub const isValidSimdExprForTy = loops_mod.isValidSimdExprForTy;
    pub const collectSimdLambda = loops_mod.collectSimdLambda;
    pub const emitSimdExpr = loops_mod.emitSimdExpr;
    pub const isDerefIdent_slice = loops_mod.isDerefIdent_slice;
    pub const flattenCollectionPipeline = loops_mod.flattenCollectionPipeline;
    pub const isIdentNamed = loops_mod.isIdentNamed;
    pub const detectSimdWrapAddFold = loops_mod.detectSimdWrapAddFold;
    pub const mergeSimdFieldEntries = loops_mod.mergeSimdFieldEntries;
    pub const isValidSimdAssignStmt = loops_mod.isValidSimdAssignStmt;
    pub const isValidSimdIfExpr = loops_mod.isValidSimdIfExpr;
    pub const emitSimdSelectAssign = loops_mod.emitSimdSelectAssign;
    pub const emitSimdIfPredication = loops_mod.emitSimdIfPredication;
    pub const collectSimdMultiLambda = loops_mod.collectSimdMultiLambda;
    pub const collectBlockFieldUsage = loops_mod.collectBlockFieldUsage;
    pub const collectStmtFieldUsage = loops_mod.collectStmtFieldUsage;
    pub const collectExprFieldUsage = loops_mod.collectExprFieldUsage;
    pub const emitSelectiveCollectionStage = loops_mod.emitSelectiveCollectionStage;
    pub const emitCollectionFoldStep = loops_mod.emitCollectionFoldStep;
    pub const emitCollectionPipeline = loops_mod.emitCollectionPipeline;
    pub const emitSimdStageExpr = loops_mod.emitSimdStageExpr;
    pub const emitOptionResultCombinator = loops_mod.emitOptionResultCombinator;
    pub const emitFusedMapUnwrapOr = loops_mod.emitFusedMapUnwrapOr;
    pub const isVoidTy = expr_mod.isVoidTy;
    pub const isVoidExpr = expr_mod.isVoidExpr;
    pub const emitStmtsWithRest = expr_mod.emitStmtsWithRest;
    pub const useResultIsVoid = expr_mod.useResultIsVoid;
    pub const emitUseValueExpr = expr_mod.emitUseValueExpr;
    pub const emitStmt = expr_mod.emitStmt;
    pub const isCollectionMapInPlaceExpr = expr_mod.isCollectionMapInPlaceExpr;
    pub const isBlockLikeVoidExpr = expr_mod.isBlockLikeVoidExpr;
    pub const emitTailStmt = expr_mod.emitTailStmt;
    pub const isUnsizedIntLit = expr_mod.isUnsizedIntLit;
    pub const tryEmitMoveOwnedExpr = expr_mod.tryEmitMoveOwnedExpr;
    pub const emitCoercedExpr = expr_mod.emitCoercedExpr;
    pub const emitFloatLitWithTarget = expr_mod.emitFloatLitWithTarget;
    pub const emitStringLit = expr_mod.emitStringLit;
    pub const commonIntType = expr_mod.commonIntType;
    pub const emitExpr = expr_mod.emitExpr;
    pub const operandInteger = expr_mod.operandInteger;
    pub const emitAssignmentOperand = expr_mod.emitAssignmentOperand;
    pub const emitIntegerOperand = expr_mod.emitIntegerOperand;
    pub const emitBinary = expr_mod.emitBinary;
    pub const intTypeCovers = expr_mod.intTypeCovers;
    pub const emitTypedBinOp = expr_mod.emitTypedBinOp;
    pub const builtinPrintMode = expr_mod.builtinPrintMode;
    pub const emitCall = expr_mod.emitCall;
    pub const emitHKTTypeArg = expr_mod.emitHKTTypeArg;
    pub const emitWitnessExpr = expr_mod.emitWitnessExpr;
    pub const substCallParamTy = expr_mod.substCallParamTy;
    pub const emitCallArg = expr_mod.emitCallArg;
    pub const emitBlockExpr = expr_mod.emitBlockExpr;
    pub const emitIfExpr = expr_mod.emitIfExpr;
    pub const isSimpleSwitchPat = expr_mod.isSimpleSwitchPat;
    pub const canUseZigSwitch = expr_mod.canUseZigSwitch;
    pub const canUseOptionIf = expr_mod.canUseOptionIf;
    pub const evalSwitchInt = expr_mod.evalSwitchInt;
    pub const collectSwitchIntervals = expr_mod.collectSwitchIntervals;
    pub const zigIntSwitchComplete = expr_mod.zigIntSwitchComplete;
    pub const emitOptionCaseExpr = expr_mod.emitOptionCaseExpr;
    pub const caseSubjectType = expr_mod.caseSubjectType;
    pub const emitCaseSubject = expr_mod.emitCaseSubject;
    pub const emitCaseExpr = expr_mod.emitCaseExpr;
    pub const emitFallbackPatCond = expr_mod.emitFallbackPatCond;
    pub const emitSwitchPattern = expr_mod.emitSwitchPattern;
    pub const rootIdentOf = expr_mod.rootIdentOf;
    pub const blockMentionsIdent = expr_mod.blockMentionsIdent;
    pub const stmtsMentionIdent = expr_mod.stmtsMentionIdent;
    pub const stmtMentionsIdent = expr_mod.stmtMentionsIdent;
    pub const exprMentionsIdent = expr_mod.exprMentionsIdent;
    pub const blockMutatesOrBorrowsIdent = expr_mod.blockMutatesOrBorrowsIdent;
    pub const stmtsMutateOrBorrowIdent = expr_mod.stmtsMutateOrBorrowIdent;
    pub const stmtMutatesOrBorrowsIdent = expr_mod.stmtMutatesOrBorrowsIdent;
    pub const isMutatingStdIntrinsic = expr_mod.isMutatingStdIntrinsic;
    pub const stmtsMayMoveIdent = expr_mod.stmtsMayMoveIdent;
    pub const blockMayMoveIdent = expr_mod.blockMayMoveIdent;
    pub const exprIsDirectMoveOf = expr_mod.exprIsDirectMoveOf;
    pub const exprIsDirectMoveAnyOwned = expr_mod.exprIsDirectMoveAnyOwned;
    pub const stmtMayMoveIdent = expr_mod.stmtMayMoveIdent;
    pub const callArgConsumesByValue = expr_mod.callArgConsumesByValue;
    pub const exprMayMoveIdent = expr_mod.exprMayMoveIdent;
    pub const exprMutatesOrBorrowsIdent = expr_mod.exprMutatesOrBorrowsIdent;
    pub const isValidSimdCmpExpr = expr_mod.isValidSimdCmpExpr;
    pub const containsName = expr_mod.containsName;
    pub const collectPatternBinders = expr_mod.collectPatternBinders;
    pub const collectCapturesBlock = expr_mod.collectCapturesBlock;
    pub const collectCapturesStmt = expr_mod.collectCapturesStmt;
    pub const collectCapturesExpr = expr_mod.collectCapturesExpr;
    pub const collectFreeCaptures = expr_mod.collectFreeCaptures;
    pub const collectFreeLambdaCaptures = expr_mod.collectFreeLambdaCaptures;
    pub const emitLambdaExpr = expr_mod.emitLambdaExpr;
};

pub fn isZigKeyword(name: []const u8) bool {
    const kws = std.StaticStringMap(void).initComptime(.{
        .{ "addrspace", {} },  .{ "align", {} },       .{ "allowzero", {} },
        .{ "and", {} },        .{ "anyframe", {} },    .{ "anytype", {} },
        .{ "asm", {} },        .{ "async", {} },       .{ "await", {} },
        .{ "break", {} },      .{ "callconv", {} },    .{ "catch", {} },
        .{ "comptime", {} },   .{ "const", {} },       .{ "continue", {} },
        .{ "defer", {} },      .{ "else", {} },        .{ "enum", {} },
        .{ "errdefer", {} },   .{ "error", {} },       .{ "export", {} },
        .{ "extern", {} },     .{ "fn", {} },          .{ "for", {} },
        .{ "if", {} },         .{ "inline", {} },      .{ "linksection", {} },
        .{ "noalias", {} },    .{ "nosuspend", {} },   .{ "null", {} },
        .{ "opaque", {} },     .{ "or", {} },          .{ "orelse", {} },
        .{ "packed", {} },     .{ "pub", {} },         .{ "resume", {} },
        .{ "return", {} },     .{ "struct", {} },      .{ "suspend", {} },
        .{ "switch", {} },     .{ "test", {} },        .{ "threadlocal", {} },
        .{ "try", {} },        .{ "type", {} },        .{ "undefined", {} },
        .{ "union", {} },      .{ "unreachable", {} }, .{ "var", {} },
        .{ "volatile", {} },   .{ "while", {} },
    });
    return kws.has(name);
}

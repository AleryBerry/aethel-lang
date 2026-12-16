//! Fixed-capacity generational entity pool.
//!
//! The payload is a hand-rolled fixed-capacity SoA, so each top-level record field is stored
//! in a dense column. Sparse slots map stable identities to dense rows. All
//! slot, row-map, and payload storage is reserved by `init`; spawn/despawn do
//! not allocate.

const std = @import("std");

pub const max_slots: usize = 1 << 24;
pub const max_generation: u20 = (1 << 20) - 1;
pub const max_brand: u20 = (1 << 20) - 1;

var next_brand = std.atomic.Value(u32).init(1);

pub const InitError = error{ OutOfMemory, CapacityTooLarge, BrandExhausted };
pub const SpawnError = error{ StoreFull };

/// A zero-copy view of a nested record field. `stride` is the enclosing
/// record's byte size, so `position.x` remains a strided view of x scalars.
pub fn StridedView(comptime Field: type) type {
    return struct {
        ptr: ?[*]Field,
        len: usize,
        stride: usize,

        pub fn get(self: @This(), index: usize) ?*Field {
            if (index >= self.len) return null;
            const start: [*]u8 = @ptrCast(self.ptr orelse return null);
            return @ptrCast(@alignCast(start + index * self.stride));
        }

        pub fn read(self: @This(), index: usize) ?Field {
            return if (self.get(index)) |ptr| ptr.* else null;
        }

        pub fn write(self: @This(), index: usize, value: Field) bool {
            const ptr = self.get(index) orelse return false;
            ptr.* = value;
            return true;
        }
    };
}

pub fn projectField(comptime Parent: type, comptime field: std.meta.FieldEnum(Parent), parents: []Parent) StridedView(std.meta.fieldInfo(Parent, field).type) {
    if (parents.len == 0) return .{ .ptr = null, .len = 0, .stride = @sizeOf(Parent) };
    if (@sizeOf(Parent) > std.math.maxInt(usize) / parents.len) @panic("StridedView byte extent overflow");
    const bytes = std.mem.sliceAsBytes(parents);
    const field_ptr: [*]u8 = @ptrCast(bytes.ptr + @offsetOf(Parent, @tagName(field)));
    return .{
        .ptr = @ptrCast(@alignCast(field_ptr)),
        .len = parents.len,
        .stride = @sizeOf(Parent),
    };
}

pub fn projectNestedField(comptime Parent: type, comptime field: std.meta.FieldEnum(Parent), parents: StridedView(Parent)) StridedView(std.meta.fieldInfo(Parent, field).type) {
    const first = parents.ptr orelse return .{ .ptr = null, .len = 0, .stride = parents.stride };
    if (parents.len > 0 and parents.stride > std.math.maxInt(usize) / parents.len) @panic("StridedView byte extent overflow");
    const base: [*]u8 = @ptrCast(first);
    return .{
        .ptr = @ptrCast(@alignCast(base + @offsetOf(Parent, @tagName(field)))),
        .len = parents.len,
        .stride = parents.stride,
    };
}

/// A typed 64-bit identity: brand occupies the high 20 bits, generation the
/// middle 20 bits, and sparse slot the low 24 bits.
pub fn Identity(comptime T: type) type {
    return packed struct(u64) {
        pub const Target = T;

        slot: u24,
        generation: u20,
        brand: u20,

        pub fn fromRaw(bits: u64) @This() {
            return @bitCast(bits);
        }

        pub fn raw(self: @This()) u64 {
            return @bitCast(self);
        }
    };
}

/// The Aethel `Option(@T)` representation. Zero means None and Some stores
/// exactly the same 64-bit typed identity without a separate tag word.
pub fn OptionalIdentity(comptime T: type) type {
    return packed struct(u64) {
        raw: u64,

        pub fn none() @This() {
            return .{ .raw = 0 };
        }

        pub fn some(id: Identity(T)) @This() {
            return .{ .raw = id.raw() };
        }

        pub fn get(self: @This()) ?Identity(T) {
            if (self.raw == 0) return null;
            const id = Identity(T).fromRaw(self.raw);
            if (id.brand == 0) return null;
            return id;
        }

        pub fn isSome(self: @This()) bool {
            return self.raw != 0;
        }
    };
}

pub fn Pool(comptime T: type) type {
    if (@typeInfo(T) != .@"struct") @compileError("Pool(T) requires a record type");

    return struct {
        const Self = @This();
        pub const Id = Identity(T);
        pub const MaybeId = OptionalIdentity(T);
        const struct_info = @typeInfo(T).@"struct";
        pub const field_count = struct_info.field_types.len;
        pub const column_order: []const usize = blk: {
            var indices: [field_count]usize = undefined;
            var aligns: [field_count]usize = undefined;
            var count: usize = 0;
            for (struct_info.field_types, 0..) |FT, fi| {
                const sz = @sizeOf(FT);
                if (sz > 0) {
                    const al = @alignOf(FT);
                    if (al > 64) @compileError("Pool(T) field alignment exceeds 64 bytes");
                    if (sz > std.math.maxInt(usize) / max_slots) @compileError("Pool(T) column size overflows usize");
                    indices[count] = fi;
                    aligns[fi] = al;
                    count += 1;
                }
            }
            const aligns_const = aligns;
            const S = struct {
                aligns_val: [field_count]usize,
                pub fn lessThan(ctx: @This(), a: usize, b: usize) bool {
                    return ctx.aligns_val[a] > ctx.aligns_val[b];
                }
            };
            std.mem.sort(usize, indices[0..count], S{ .aligns_val = aligns_const }, S.lessThan);
            const result = indices[0..count].*;
            break :blk &result;
        };
        pub const Collection = struct {
            ptrs: [field_count][*]align(64) u8,
            len: usize,

            pub fn items(self: @This(), comptime field: std.meta.FieldEnum(T)) []align(64) std.meta.fieldInfo(T, field).type {
                const Field = std.meta.fieldInfo(T, field).type;
                if (@sizeOf(Field) == 0 or self.len == 0) return &[_]Field{};
                const ptr: [*]align(64) Field = @ptrCast(self.ptrs[@intFromEnum(field)]);
                return ptr[0..self.len];
            }
        };

        pub const Slot = packed struct(u64) {
            dense_or_next: u24 = 0,
            generation: u20 = 0,
            live: bool = false,
            retired: bool = false,
            has_next_free: bool = false,
            _pad: u17 = 0,
        };
        comptime {
            std.debug.assert(@sizeOf(Slot) == 8);
        }

        allocator: std.mem.Allocator,
        brand: u20,
        len: usize = 0,
        slots: []align(64) Slot,
        dense_to_slot: []align(64) u32,
        payload_bytes: []align(64) u8,
        column_ptrs: [field_count][*]align(64) u8,
        free_head: ?u24,

        pub fn init(allocator: std.mem.Allocator, requested_capacity: usize) InitError!Self {
            if (requested_capacity > max_slots) return error.CapacityTooLarge;

            const brand_int = claimBrand() orelse return error.BrandExhausted;

            const slots = allocator.alignedAlloc(Slot, .@"64", requested_capacity) catch return error.OutOfMemory;
            errdefer allocator.free(slots);
            @memset(slots, .{});

            const dense_to_slot = allocator.alignedAlloc(u32, .@"64", requested_capacity) catch return error.OutOfMemory;
            errdefer allocator.free(dense_to_slot);

            var total_bytes: usize = 0;
            if (requested_capacity > 0) {
                inline for (column_order) |fi| {
                    const FT = struct_info.field_types[fi];
                    total_bytes += std.mem.alignForward(usize, requested_capacity * @sizeOf(FT), 64);
                }
            }
            const payload_bytes = allocator.alignedAlloc(u8, .@"64", total_bytes) catch return error.OutOfMemory;
            errdefer allocator.free(payload_bytes);

            var column_ptrs: [field_count][*]align(64) u8 = @splat(@alignCast(payload_bytes.ptr));
            if (requested_capacity > 0) {
                var offset: usize = 0;
                inline for (column_order) |fi| {
                    const FT = struct_info.field_types[fi];
                    column_ptrs[fi] = @alignCast(payload_bytes.ptr + offset);
                    offset += std.mem.alignForward(usize, requested_capacity * @sizeOf(FT), 64);
                }
            }

            for (slots, 0..) |*slot, i| {
                if (i + 1 < requested_capacity) {
                    slot.dense_or_next = @intCast(i + 1);
                    slot.has_next_free = true;
                } else {
                    slot.has_next_free = false;
                }
            }

            return .{
                .allocator = allocator,
                .brand = @intCast(brand_int),
                .slots = slots,
                .dense_to_slot = dense_to_slot,
                .payload_bytes = payload_bytes,
                .column_ptrs = column_ptrs,
                .free_head = if (requested_capacity == 0) null else 0,
            };
        }

        pub fn deinit(self: *Self) void {
            self.allocator.free(self.payload_bytes);
            self.allocator.free(self.dense_to_slot);
            self.allocator.free(self.slots);
            self.* = undefined;
        }

        pub fn capacity(self: *const Self) usize {
            return self.slots.len;
        }

        inline fn writeRow(self: *Self, row: usize, value: T) void {
            inline for (struct_info.field_names, struct_info.field_types, 0..) |fname, FT, fi| {
                if (@sizeOf(FT) > 0) {
                    const ptr: [*]align(64) FT = @ptrCast(self.column_ptrs[fi]);
                    ptr[row] = @field(value, fname);
                }
            }
        }

        inline fn readRow(self: *const Self, row: usize) T {
            var out: T = undefined;
            inline for (struct_info.field_names, struct_info.field_types, 0..) |fname, FT, fi| {
                if (@sizeOf(FT) > 0) {
                    const ptr: [*]align(64) const FT = @ptrCast(self.column_ptrs[fi]);
                    @field(out, fname) = ptr[row];
                } else {
                    @field(out, fname) = undefined;
                }
            }
            return out;
        }

        pub fn spawn(self: *Self, value: T) SpawnError!Id {
            const slot_index = self.free_head orelse return error.StoreFull;
            const slot = &self.slots[slot_index];
            self.free_head = if (slot.has_next_free) slot.dense_or_next else null;

            const row = self.len;
            self.writeRow(row, value);
            self.len += 1;
            self.dense_to_slot[row] = slot_index;
            slot.dense_or_next = @intCast(row);
            slot.has_next_free = false;
            slot.live = true;
            return .{ .slot = slot_index, .generation = slot.generation, .brand = self.brand };
        }

        inline fn resolve(self: *const Self, id: Id) ?usize {
            if (id.brand != self.brand or id.slot >= self.slots.len) return null;
            const slot = &self.slots[id.slot];
            if (!slot.live or slot.generation != id.generation) return null;
            return slot.dense_or_next;
        }

        /// Return the current dense row for a live identity. This is a
        /// checked projection primitive for callers that need only selected
        /// payload columns; stale and foreign identities return `null`.
        pub inline fn rowOf(self: *const Self, id: Id) ?usize {
            return self.resolve(id);
        }

        pub fn contains(self: *const Self, id: Id) bool {
            return self.resolve(id) != null;
        }

        /// Checked lookup returning the current logical row value.
        pub fn get(self: *const Self, id: Id) ?T {
            const row = self.resolve(id) orelse return null;
            return self.readRow(row);
        }

        pub fn despawn(self: *Self, id: Id) ?T {
            const row = self.resolve(id) orelse return null;
            const slot_index = id.slot;
            const removed = self.readRow(row);
            const last_row = self.len - 1;
            if (row != last_row) {
                const moved_slot: u24 = @intCast(self.dense_to_slot[last_row]);
                self.dense_to_slot[row] = moved_slot;
                self.slots[moved_slot].dense_or_next = @intCast(row);
                self.writeRow(row, self.readRow(last_row));
            }
            self.len -= 1;

            const slot = &self.slots[slot_index];
            slot.live = false;
            if (slot.generation == max_generation) {
                slot.retired = true;
            } else {
                slot.generation += 1;
                if (self.free_head) |fh| {
                    slot.dense_or_next = fh;
                    slot.has_next_free = true;
                } else {
                    slot.has_next_free = false;
                }
                self.free_head = slot_index;
            }
            return removed;
        }

        /// Allocation-free view over the live dense rows. Top-level record
        /// fields are separate columns and can be projected with `column`.
        pub fn asCollection(self: *Self) Collection {
            return .{ .ptrs = self.column_ptrs, .len = self.len };
        }

        fn column(self: *Self, comptime field: std.meta.FieldEnum(T)) []align(64) std.meta.fieldInfo(T, field).type {
            const Field = std.meta.fieldInfo(T, field).type;
            if (self.slots.len == 0 or @sizeOf(Field) == 0) return &[_]Field{};
            const ptr: [*]align(64) Field = @ptrCast(self.column_ptrs[@intFromEnum(field)]);
            return ptr[0..self.len];
        }

        /// Read-only projected column access. The pool reserves all rows at
        /// initialization and never grows its payload allocation, so these
        /// cached field pointers remain valid as rows are appended/removed.
        pub inline fn columnView(self: *const Self, comptime field: std.meta.FieldEnum(T)) []align(64) const std.meta.fieldInfo(T, field).type {
            const Field = std.meta.fieldInfo(T, field).type;
            if (self.slots.len == 0 or @sizeOf(Field) == 0) return &[_]Field{};
            const ptr: [*]align(64) const Field = @ptrCast(self.column_ptrs[@intFromEnum(field)]);
            return ptr[0..self.len];
        }

        pub fn ids(self: *const Self) IdIterator {
            return .{ .pool = self };
        }

        pub const IdIterator = struct {
            pool: *const Self,
            cursor: usize = 0,

            pub fn next(iter: *IdIterator) ?Id {
                while (iter.cursor < iter.pool.slots.len) : (iter.cursor += 1) {
                    const i = iter.cursor;
                    const slot = &iter.pool.slots[i];
                    if (slot.live) {
                        iter.cursor += 1;
                        return .{ .slot = @intCast(i), .generation = slot.generation, .brand = iter.pool.brand };
                    }
                }
                return null;
            }
        };
    };
}

fn claimBrand() ?u32 {
    var candidate = next_brand.load(.monotonic);
    while (candidate <= max_brand) {
        if (next_brand.cmpxchgWeak(candidate, candidate + 1, .monotonic, .monotonic)) |observed| {
            candidate = observed;
        } else {
            return candidate;
        }
    }
    return null;
}

test "pool identities survive swap removal and reject stale/foreign handles" {
    const V = struct { x: i32, y: i32 };
    var a = try Pool(V).init(std.testing.allocator, 2);
    defer a.deinit();
    var b = try Pool(V).init(std.testing.allocator, 2);
    defer b.deinit();

    const one = try a.spawn(.{ .x = 10, .y = 11 });
    const two = try a.spawn(.{ .x = 20, .y = 21 });
    try std.testing.expectError(error.StoreFull, a.spawn(.{ .x = 30, .y = 31 }));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(Pool(V).MaybeId));
    try std.testing.expect(a.contains(one));
    try std.testing.expectEqual(@as(i32, 20), a.column(.x)[1]);
        try std.testing.expectEqual(@as(i32, 20), a.columnView(.x)[1]);

    const removed = a.despawn(one).?;
    try std.testing.expectEqual(@as(i32, 10), removed.x);
    try std.testing.expect(!a.contains(one));
    try std.testing.expect(a.contains(two));
        try std.testing.expectEqual(@as(i32, 20), a.columnView(.x)[0]);
    const replacement = try a.spawn(.{ .x = 30, .y = 31 });
    try std.testing.expectEqual(one.slot, replacement.slot);
    try std.testing.expect(one.generation != replacement.generation);
    try std.testing.expect(!b.contains(replacement));
        try std.testing.expectEqual(@as(i32, 30), a.columnView(.x)[1]);

    const maybe = Pool(V).MaybeId.some(two);
    try std.testing.expectEqual(two.raw(), maybe.get().?.raw());
    try std.testing.expect(!Pool(V).MaybeId.none().isSome());

        var empty = try Pool(V).init(std.testing.allocator, 0);
        defer empty.deinit();
        try std.testing.expectEqual(@as(usize, 0), empty.columnView(.x).len);
}

test "nested field projection is a zero-copy strided view" {
    const Point = struct { x: f32, y: f32 };
    const Row = struct { position: Point, health: u32 };
    var rows = [_]Row{
        .{ .position = .{ .x = 1, .y = 2 }, .health = 3 },
        .{ .position = .{ .x = 4, .y = 5 }, .health = 6 },
    };
    const view = projectField(Row, .position, &rows);
    const x = projectNestedField(Point, .x, view);
    try std.testing.expectEqual(@as(f32, 1), x.read(0).?);
    try std.testing.expectEqual(@sizeOf(Row), x.stride);
    try std.testing.expect(x.write(1, 40));
    try std.testing.expectEqual(@as(f32, 40), rows[1].position.x);
}

test "optional identity columns preserve type, null niche and outer lookup state" {
    const Agent = struct { follows: OptionalIdentity(@This()) };
    const Other = struct { x: u32 };
    try std.testing.expect(Identity(Agent) != Identity(Other));
    try std.testing.expect(OptionalIdentity(Agent) != OptionalIdentity(Other));
    try std.testing.expectEqual(8, @sizeOf(@FieldType(Agent, "follows")));
    var agents = try Pool(Agent).init(std.testing.allocator, 2);
    defer agents.deinit();
    const first = try agents.spawn(.{ .follows = .none() });
    const second = try agents.spawn(.{ .follows = .some(first) });
    const links = agents.columnView(.follows);
    try std.testing.expectEqual(0, links[0].raw);
    try std.testing.expectEqual(first.raw(), links[1].raw);
    const present: ?OptionalIdentity(Agent) = links[agents.rowOf(first).?];
    try std.testing.expect(present != null and present.?.get() == null);
    _ = agents.despawn(first);
    try std.testing.expect(agents.rowOf(agents.get(second).?.follows.get().?) == null);
}

test "fuzz random spawn despawn lookup with stale and foreign handles" {
    const Item = struct { val: u64, tag: u8 };
    var p = try Pool(Item).init(std.testing.allocator, 16);
    defer p.deinit();
    var foreign = try Pool(Item).init(std.testing.allocator, 4);
    defer foreign.deinit();
    const foreign_id = try foreign.spawn(.{ .val = 999, .tag = 9 });

    var prng = std.Random.DefaultPrng.init(0xAE74E1_5EED);
    const rand = prng.random();

    var live_ids: [16]?Pool(Item).Id = @splat(null);
    var stale_ids: [32]?Pool(Item).Id = @splat(null);
    var stale_cursor: usize = 0;

    for (0..500) |step| {
        const op = rand.uintLessThan(u8, 3);
        if (op == 0) {
            const slot_idx = rand.uintLessThan(usize, 16);
            if (live_ids[slot_idx] == null) {
                if (p.spawn(.{ .val = step, .tag = @truncate(step) })) |id| {
                    live_ids[slot_idx] = id;
                    try std.testing.expectEqual(@as(u64, step), p.get(id).?.val);
                } else |err| {
                    try std.testing.expectEqual(error.StoreFull, err);
                }
            }
        } else if (op == 1) {
            const slot_idx = rand.uintLessThan(usize, 16);
            if (live_ids[slot_idx]) |id| {
                try std.testing.expect(p.despawn(id) != null);
                try std.testing.expect(p.despawn(id) == null);
                try std.testing.expect(p.get(id) == null);
                stale_ids[stale_cursor % stale_ids.len] = id;
                stale_cursor += 1;
                live_ids[slot_idx] = null;
            }
        } else {
            const slot_idx = rand.uintLessThan(usize, 16);
            if (live_ids[slot_idx]) |id| {
                try std.testing.expect(p.get(id) != null);
                try std.testing.expect(p.rowOf(id) != null);
            }
            if (stale_ids[rand.uintLessThan(usize, stale_ids.len)]) |sid| {
                try std.testing.expect(p.get(sid) == null);
                try std.testing.expect(p.rowOf(sid) == null);
            }
            try std.testing.expect(p.get(foreign_id) == null);
            try std.testing.expect(p.despawn(foreign_id) == null);
        }
    }
}

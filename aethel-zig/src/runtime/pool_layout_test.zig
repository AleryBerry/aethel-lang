const std = @import("std");
const pool = @import("pool.zig");
const expect = std.testing.expectEqual;

test "reserved SoA offsets, nested stride and cache after swap removal" {
    const Point = struct { x: u32, y: u32 };
    const Pose = struct { flag: u32, point: Point };
    const Row = struct { tag: u8, id: u64, pose: Pose };
    var p = try pool.Pool(Row).init(std.testing.allocator, 3);
    defer p.deinit();
    const Slot = @TypeOf(p.slots[0]);
    try expect(8, @sizeOf(Slot));
    try expect(8, @alignOf(Slot));
    try expect(4, @sizeOf(@TypeOf(p.dense_to_slot[0])));
    try expect(0, @intFromPtr(p.slots.ptr) % 64);
    try expect(0, @intFromPtr(p.dense_to_slot.ptr) % 64);
    var empty_poses = [_]Pose{};
    const empty = pool.projectField(Pose, .point, &empty_poses);
    try std.testing.expect(empty.ptr == null and empty.get(0) == null);
    var first: @TypeOf(p).Id = undefined;
    for (0..3) |i| {
        const id = try p.spawn(.{ .tag = 1, .id = i, .pose = .{ .flag = 7, .point = .{ .x = 0, .y = @intCast(i) } } });
        if (i == 0) first = id;
        try expect(0, @intFromPtr(p.columnView(.tag).ptr) % 64);
        try expect(0, @intFromPtr(p.columnView(.id).ptr) % 64);
        try expect(0, @intFromPtr(p.columnView(.pose).ptr) % 64);
    }
    _ = p.despawn(first);
    const poses = try std.testing.allocator.dupe(Pose, p.columnView(.pose));
    defer std.testing.allocator.free(poses);
    const ys = pool.projectNestedField(Point, .y, pool.projectField(Pose, .point, poses));
    try expect(12, ys.stride);
    try expect(2, ys.read(0).?);
    try expect(@intFromPtr(&poses[1].point.y), @intFromPtr(ys.get(1).?));
    try std.testing.expect(ys.get(2) == null);
}

test "exact column_order offsets match Lean PoolLayout.zigOrder" {
    const Point = struct { x: u32, y: u32 };
    const Pose = struct { flag: u32, point: Point };
    const Row1 = struct { tag: u8, id: u64, pose: Pose };
    var p1 = try pool.Pool(Row1).init(std.testing.allocator, 3);
    defer p1.deinit();
    const base1 = @intFromPtr(p1.payload_bytes.ptr);
    try expect(@as(usize, 0), @intFromPtr(p1.column_ptrs[@intFromEnum(std.meta.FieldEnum(Row1).id)]) - base1);
    try expect(@as(usize, 64), @intFromPtr(p1.column_ptrs[@intFromEnum(std.meta.FieldEnum(Row1).pose)]) - base1);
    try expect(@as(usize, 128), @intFromPtr(p1.column_ptrs[@intFromEnum(std.meta.FieldEnum(Row1).tag)]) - base1);
    try expect(@as(usize, 192), p1.payload_bytes.len);

    const Row2 = struct { a: u32, b: f32, c: u64 };
    var p2 = try pool.Pool(Row2).init(std.testing.allocator, 20);
    defer p2.deinit();
    const base2 = @intFromPtr(p2.payload_bytes.ptr);
    try expect(@as(usize, 0), @intFromPtr(p2.column_ptrs[@intFromEnum(std.meta.FieldEnum(Row2).c)]) - base2);
    try expect(@as(usize, 192), @intFromPtr(p2.column_ptrs[@intFromEnum(std.meta.FieldEnum(Row2).a)]) - base2);
    try expect(@as(usize, 320), @intFromPtr(p2.column_ptrs[@intFromEnum(std.meta.FieldEnum(Row2).b)]) - base2);

    const Row3 = struct { z: void, w: u16 };
    var p3 = try pool.Pool(Row3).init(std.testing.allocator, 5);
    defer p3.deinit();
    const base3 = @intFromPtr(p3.payload_bytes.ptr);
    try expect(@as(usize, 0), @intFromPtr(p3.column_ptrs[@intFromEnum(std.meta.FieldEnum(Row3).w)]) - base3);

    const zero_brand = pool.OptionalIdentity(Row1){ .raw = 1 };
    try std.testing.expect(zero_brand.get() == null);
}

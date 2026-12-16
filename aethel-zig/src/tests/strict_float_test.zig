const std = @import("std");

fn strictF32Mul(x: u32, y: u32) u32 {
    @setFloatMode(.strict);
    const a: f32 = @bitCast(x);
    const b: f32 = @bitCast(y);
    const r = a * b;
    return if (std.math.isNan(r)) 0x7fc00000 else @bitCast(r);
}

fn strictF32Add(x: u32, y: u32) u32 {
    @setFloatMode(.strict);
    const a: f32 = @bitCast(x);
    const b: f32 = @bitCast(y);
    const r = a + b;
    return if (std.math.isNan(r)) 0x7fc00000 else @bitCast(r);
}

fn strictF32Sub(x: u32, y: u32) u32 {
    @setFloatMode(.strict);
    const a: f32 = @bitCast(x);
    const b: f32 = @bitCast(y);
    const r = a - b;
    return if (std.math.isNan(r)) 0x7fc00000 else @bitCast(r);
}

fn strictF32Div(x: u32, y: u32) u32 {
    @setFloatMode(.strict);
    const a: f32 = @bitCast(x);
    const b: f32 = @bitCast(y);
    const r = a / b;
    return if (std.math.isNan(r)) 0x7fc00000 else @bitCast(r);
}

fn strictF64Div(x: u64, y: u64) u64 {
    @setFloatMode(.strict);
    const a: f64 = @bitCast(x);
    const b: f64 = @bitCast(y);
    const r = a / b;
    return if (std.math.isNan(r)) 0x7ff8000000000000 else @bitCast(r);
}

fn strictF64Add(x: u64, y: u64) u64 {
    @setFloatMode(.strict);
    const a: f64 = @bitCast(x);
    const b: f64 = @bitCast(y);
    const r = a + b;
    return if (std.math.isNan(r)) 0x7ff8000000000000 else @bitCast(r);
}

fn strictF64Sub(x: u64, y: u64) u64 {
    @setFloatMode(.strict);
    const a: f64 = @bitCast(x);
    const b: f64 = @bitCast(y);
    const r = a - b;
    return if (std.math.isNan(r)) 0x7ff8000000000000 else @bitCast(r);
}

fn strictF64Mul(x: u64, y: u64) u64 {
    @setFloatMode(.strict);
    const a: f64 = @bitCast(x);
    const b: f64 = @bitCast(y);
    const r = a * b;
    return if (std.math.isNan(r)) 0x7ff8000000000000 else @bitCast(r);
}

test "strict Zig f32/f64 arithmetic matches raw IEEE reference vectors" {
    // These are independently evaluated in Aethel.StrictFloat's integer model.
    try std.testing.expectEqual(@as(u32, 0x40000000), strictF32Add(0x3f800000, 0x3f800000));
    try std.testing.expectEqual(@as(u32, 0x00400000), strictF32Div(0x00800000, 0x40000000));
    try std.testing.expectEqual(@as(u32, 0x80000000), strictF32Div(0x80000001, 0x40000000));
    try std.testing.expectEqual(@as(u64, 0x4000000000000000), strictF64Add(0x3ff0000000000000, 0x3ff0000000000000));
    try std.testing.expectEqual(@as(u64, 0x3fd5555555555555), strictF64Div(0x3ff0000000000000, 0x4008000000000000));
}

test "strict Zig operations canonicalize NaNs and do not contract multiply-subtract" {
    try std.testing.expectEqual(@as(u32, 0x7fc00000), strictF32Sub(0x7f800000, 0x7f800000));
    try std.testing.expectEqual(@as(u64, 0x7ff8000000000000), strictF64Sub(0x7ff0000000000000, 0x7ff0000000000000));
    try std.testing.expectEqual(@as(u64, 0x7ff8000000000000), strictF64Mul(0, 0x7ff0000000000000));
    const product = strictF32Mul(0x3f800001, 0x3f7ffffe);
    try std.testing.expectEqual(@as(u32, 0x3f800000), product);
    try std.testing.expectEqual(@as(u32, 0), strictF32Sub(product, 0x3f800000));
}

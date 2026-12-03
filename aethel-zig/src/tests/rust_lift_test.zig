const std = @import("std");
const parser = @import("../frontend/parser.zig");
const sema = @import("../sema/sema.zig");
const layout = @import("../sema/layout.zig");
const mir = @import("../verify/mir.zig");
const codegen_zig = @import("../codegen/codegen_zig.zig");
const rust_ffi = @import("../interop/rust_ffi.zig");
const rust_lift = @import("../interop/rust_lift.zig");
const module_loader = @import("../frontend/module_loader.zig");

test "1. rust_lift: translateRustModuleToAethel parses and typechecks without @layout(flat) or @rust_lift" {
    const alloc = std.testing.allocator;
    const rs_src =
        \\#[derive(Serialize, Deserialize, PartialEq, Eq, Hash, Debug)]
        \\pub struct FeatureFlags {
        \\    pub hdr: bool,
        \\    pub vsync: bool,
        \\    pub raytracing: bool,
        \\    pub dlss: bool,
        \\    #[serde(rename = "preset_id")]
        \\    pub preset: u32,
        \\    pub shadow_cascade: bool,
        \\}
        \\
        \\pub fn check_batch(batch: &[FeatureFlags]) -> bool {
        \\    batch.len() > 0
        \\}
        \\
        \\pub fn toggle_hdr(flags: &mut FeatureFlags) -> u32 {
        \\    flags.hdr = !flags.hdr;
        \\    flags.preset + 1
        \\}
    ;

    const aethel_src = try rust_lift.translateRustModuleToAethel(alloc, rs_src, "models");
    defer alloc.free(aethel_src);

    try std.testing.expect(std.mem.indexOf(u8, aethel_src, "@rust_lift") == null);
    try std.testing.expect(std.mem.indexOf(u8, aethel_src, "@layout(flat)") == null);
    try std.testing.expect(std.mem.indexOf(u8, aethel_src, "pub type FeatureFlags {") != null);
    try std.testing.expect(std.mem.indexOf(u8, aethel_src, "@external(rust, \"self\", \"check_batch\")") != null);

    var tree = try parser.parse(alloc, aethel_src);
    defer tree.deinit();
    try std.testing.expect(!tree.hasErrors());

    var checked = try sema.analyzeWithModulesManifestAndRust(alloc, &tree, &.{}, 0, null, null, rs_src);
    defer checked.deinit();
    try std.testing.expect(!checked.hasErrors());
    try std.testing.expectEqual(@as(usize, 1), checked.records.len);
    try std.testing.expectEqual(rust_lift.RustLiftStrategy.bit_packed_iso, checked.records[0].rust_lift_strategy.?);
    try std.testing.expect(checked.records[0].record_layout.size < checked.records[0].flat_c_size);
}

test "2. rust_lift: permuted_zero_pad rescues padded 32B struct to 16B bytemuck::Pod and emits MIR" {
    const alloc = std.testing.allocator;
    const declared = [_][]const u8{"bytemuck"};
    const source: [:0]const u8 =
        \\@derive(rust, "bytemuck::Pod", "bytemuck::Zeroable", "PartialEq")
        \\pub type PaddedSensor {
        \\  pub tag: u8,
        \\  pub timestamp: u64,
        \\  pub channel: u8,
        \\  pub reading: u32,
        \\  pub flags: u16,
        \\}
        \\
        \\@external(rust, "self", "sum_sensors")
        \\pub fn sum_sensors(xs: [PaddedSensor]) -> u64
        \\
        \\pub fn main() -> i32 { 0 }
    ;

    var tree = try parser.parse(alloc, source);
    defer tree.deinit();
    try std.testing.expect(!tree.hasErrors());

    var checked = try sema.analyzeWithModulesAndManifest(alloc, &tree, &.{}, 0, "app", &declared);
    defer checked.deinit();
    try std.testing.expect(!checked.hasErrors());

    const rec = checked.records[0];
    try std.testing.expectEqual(rust_lift.RustLiftStrategy.permuted_zero_pad, rec.rust_lift_strategy.?);
    try std.testing.expectEqual(@as(usize, 32), rec.flat_c_size);
    try std.testing.expectEqual(@as(usize, 16), rec.record_layout.size);

    var mir_buf: std.Io.Writer.Allocating = .init(alloc);
    defer mir_buf.deinit();
    try mir.emitMir(&checked, &mir_buf.writer);
    const mir_txt = mir_buf.written();
    try std.testing.expect(std.mem.indexOf(u8, mir_txt, "lifted_rust PaddedSensor permuted_flat field_projected 32 16\n") != null);

    var zig_buf: std.Io.Writer.Allocating = .init(alloc);
    defer zig_buf.deinit();
    try codegen_zig.emitZig(&tree, &checked, &zig_buf.writer);
    try std.testing.expect(std.mem.indexOf(u8, zig_buf.written(), "PaddedSensor = extern struct") != null);
}

test "3. rust_lift: bit_packed_iso emits Unpacked + __aethel_pack + Lens shims and transparent .rs import works" {
    const alloc = std.testing.allocator;
    const rs_src: [:0]const u8 =
        \\#[derive(PartialEq, Debug)]
        \\pub struct Flags {
        \\    pub a: bool,
        \\    pub b: bool,
        \\    pub c: bool,
        \\    pub d: bool,
        \\    pub e: bool,
        \\    pub count: u32,
        \\}
        \\
        \\pub fn count_true(xs: &[Flags]) -> u32 {
        \\    xs.len() as u32
        \\}
        \\
        \\pub fn flip_b(f: &mut Flags) -> u32 {
        \\    f.b = !f.b;
        \\    f.count += 1;
        \\    f.count
        \\}
    ;
    const main_src: [:0]const u8 =
        \\import models.{Flags, count_true, flip_b}
        \\
        \\pub fn main() -> i32 {
        \\  let mut f = Flags { a: true, b: false, c: true, d: false, e: true, count: 10 }
        \\  let _ = flip_b(f)
        \\  if f.b && f.a && f.c && !f.d && f.e && f.count == 11 { 0 } else { 1 }
        \\}
    ;

    const files = [_]module_loader.MemoryFile{
        .{ .path = "main.aethel", .module_key = "main", .source = main_src },
        .{ .path = "models.rs", .module_key = "models.rs", .source = rs_src },
    };
    var loaded = try module_loader.loadFromMemory(alloc, "main.aethel", &files);
    defer loaded.deinit();
    try std.testing.expect(!loaded.hasErrors());
    try std.testing.expectEqual(@as(usize, 1), loaded.imported_rust_sources.len);

    var tree = try parser.parse(alloc, loaded.combined_source);
    defer tree.deinit();
    try std.testing.expect(!tree.hasErrors());

    var mod_infos = try alloc.alloc(sema.ModuleSliceInfo, loaded.slices.len);
    defer alloc.free(mod_infos);
    for (loaded.slices, 0..) |sl, i| {
        mod_infos[i] = .{
            .module_id = sl.module_id,
            .module_key = sl.module_key,
            .start = sl.start,
            .end = sl.end,
        };
    }

    var checked = try sema.analyzeWithModulesManifestAndRust(alloc, &tree, mod_infos, loaded.entry_module_id, null, null, rs_src);
    defer checked.deinit();
    try std.testing.expect(!checked.hasErrors());

    var rust_buf: std.Io.Writer.Allocating = .init(alloc);
    defer rust_buf.deinit();
    try rust_ffi.emitRustAdapter(&tree, &checked, rs_src, &rust_buf.writer);
    const rust_txt = rust_buf.written();

    try std.testing.expect(std.mem.indexOf(u8, rust_txt, "Unpacked") != null);
    try std.testing.expect(std.mem.indexOf(u8, rust_txt, "__aethel_pack: [u8; 1]") != null);
    try std.testing.expect(std.mem.indexOf(u8, rust_txt, "let mut __lens_f = (*f).to_unpacked();") != null);
    try std.testing.expect(std.mem.indexOf(u8, rust_txt, "::from_unpacked(__lens_f);") != null);
}

test "4. rust_lift: callback specialization, bitmask fusion, @layout(auto) SoA + Send + Sync, and sequential for-loop binders" {
    const alloc = std.testing.allocator;
    const source: [:0]const u8 =
        \\import std/vec
        \\
        \\@layout(auto)
        \\pub type AutoParticle {
        \\  pub px: f32,
        \\  pub score: u32,
        \\  pub cold_id: u64,
        \\  pub cold_tag: u64,
        \\}
        \\
        \\@derive(rust, "PartialEq")
        \\pub type PackedEvent {
        \\  pub a: bool,
        \\  pub b: bool,
        \\  pub c: bool,
        \\  pub d: bool,
        \\  pub e: bool,
        \\  pub val: u32,
        \\}
        \\
        \\@external(rust, "self", "step_particles")
        \\pub fn step_particles(
        \\  q: Collection(AutoParticle) ~> mut .{ px, score },
        \\  cb_slice: fn([mut f32]) -> (),
        \\  cb_scalar: fn(u32) -> u64,
        \\) -> u64
        \\
        \\@external(rust, "self", "check_event")
        \\pub fn check_event(ev: PackedEvent) -> bool
        \\
        \\pub fn fma_slice(xs: [mut f32]) {
        \\  for i in 0..xs.len {
        \\    xs[i] = xs[i] * 2.0 + 1.0
        \\  }
        \\}
        \\
        \\pub fn map_score(x: u32) -> u64 {
        \\  let w = x as u64
        \\  w *| 3 +| 1
        \\}
        \\
        \\pub fn filter_ev(ev: PackedEvent) -> bool {
        \\  ev.a && !ev.b && ev.c && ev.val == 7
        \\}
        \\
        \\pub fn main() -> i32 {
        \\  let mut sum: u64 = 0
        \\  for i in 0..10 { sum = sum +% (i as u64) }
        \\  for i in 0..10 { sum = sum +% (i as u64) }
        \\  let mut ps: Vec(AutoParticle) = vec.with_capacity(2)
        \\  let _ = step_particles(vec.as_collection(ps), fma_slice, map_score)
        \\  let ev = PackedEvent { a: true, b: false, c: true, d: false, e: true, val: 7 }
        \\  if filter_ev(ev) && check_event(ev) && sum == 90 { 0 } else { 1 }
        \\}
    ;

    var tree = try parser.parse(alloc, source);
    defer tree.deinit();
    try std.testing.expect(!tree.hasErrors());

    var checked = try sema.analyzeWithModulesAndManifest(alloc, &tree, &.{}, 0, null, null);
    defer checked.deinit();
    try std.testing.expect(!checked.hasErrors());
    try std.testing.expectEqual(layout.CollectionLayout.soa, checked.records[0].collection_layout.?);

    var mir_buf: std.Io.Writer.Allocating = .init(alloc);
    defer mir_buf.deinit();
    try mir.emitMir(&checked, &mir_buf.writer);
    const mir_txt = mir_buf.written();
    try std.testing.expect(std.mem.indexOf(u8, mir_txt, "inlined_rust_cb fma_slice slice_map\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, mir_txt, "inlined_rust_cb map_score scalar\n") != null);

    var zig_buf: std.Io.Writer.Allocating = .init(alloc);
    defer zig_buf.deinit();
    try codegen_zig.emitZig(&tree, &checked, &zig_buf.writer);
    const zig_txt = zig_buf.written();
    try std.testing.expect(std.mem.indexOf(u8, zig_txt, ".__aethel_pack[0] & 0x") != null);
    try std.testing.expect(std.mem.indexOf(u8, zig_txt, "i__sh_") == null);

    var rust_buf: std.Io.Writer.Allocating = .init(alloc);
    defer rust_buf.deinit();
    try rust_ffi.emitRustAdapter(&tree, &checked, null, &rust_buf.writer);
    const rust_txt = rust_buf.written();
    try std.testing.expect(std.mem.indexOf(u8, rust_txt, "fn __aethel_inline_cb_1(") != null);
    try std.testing.expect(std.mem.indexOf(u8, rust_txt, "fn __aethel_inline_cb_2(") != null);
    try std.testing.expect(std.mem.indexOf(u8, rust_txt, "+ Send + Sync") != null);
    try std.testing.expect(std.mem.indexOf(u8, rust_txt, "pub fn matches_mask(") != null);
}

test "6. rust_lift: UTF-8 provenance gates from_utf8_unchecked and slice_fold specializes bit_packed_iso callbacks" {
    const alloc = std.testing.allocator;
    const source: [:0]const u8 =
        \\import std/str
        \\
        \\@derive(rust, "PartialEq", "Debug")
        \\pub type Packet {
        \\  pub urgent: bool,
        \\  pub encrypted: bool,
        \\  pub compressed: bool,
        \\  pub ack_req: bool,
        \\  pub traced: bool,
        \\  pub payload: u32,
        \\}
        \\
        \\@external(rust, "self", "scan_verified")
        \\pub fn scan_verified(text: String) -> u64
        \\
        \\@external(rust, "self", "scan_sliced")
        \\pub fn scan_sliced(text: String) -> u64
        \\
        \\@external(rust, "self", "stream_packets")
        \\pub fn stream_packets(batch_cb: fn([Packet]) -> u64) -> u64
        \\
        \\pub fn fold_packets(batch: [Packet]) -> u64 {
        \\  let mut acc: u64 = 0
        \\  for i in 0..batch.len {
        \\    let p = batch[i]
        \\    if p.urgent && p.encrypted && !p.compressed && p.ack_req && p.traced {
        \\      acc = acc +% (p.payload as u64)
        \\    } else {
        \\      acc = acc +% 1
        \\    }
        \\  }
        \\  acc
        \\}
        \\
        \\pub fn main() -> i32 {
        \\  let verified = str.repeat("INFO:ok=200\n", 4)
        \\  let sliced = str.slice_bytes(verified, 0, 4)
        \\  let a = scan_verified(verified)
        \\  let b = scan_sliced(sliced)
        \\  let c = stream_packets(fold_packets)
        \\  if (a +% b +% c) >= 0 { 0 } else { 1 }
        \\}
    ;

    var tree = try parser.parse(alloc, source);
    defer tree.deinit();
    try std.testing.expect(!tree.hasErrors());

    var checked = try sema.analyzeWithModulesAndManifest(alloc, &tree, &.{}, 0, null, null);
    defer checked.deinit();
    try std.testing.expect(!checked.hasErrors());

    var mir_buf: std.Io.Writer.Allocating = .init(alloc);
    defer mir_buf.deinit();
    try mir.emitMir(&checked, &mir_buf.writer);
    const mir_txt = mir_buf.written();
    try std.testing.expect(std.mem.indexOf(u8, mir_txt, "utf8_str scan_verified 0\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, mir_txt, "utf8_str scan_sliced 0\n") == null);
    try std.testing.expect(std.mem.indexOf(u8, mir_txt, "inlined_rust_cb fold_packets slice_fold\n") != null);

    var rust_buf: std.Io.Writer.Allocating = .init(alloc);
    defer rust_buf.deinit();
    try rust_ffi.emitRustAdapter(&tree, &checked, null, &rust_buf.writer);
    const rust_txt = rust_buf.written();

    const verified_pos = std.mem.indexOf(u8, rust_txt, "ext_self__scan_verified(").?;
    const sliced_pos = std.mem.indexOf(u8, rust_txt, "ext_self__scan_sliced(").?;
    const verified_fn = rust_txt[verified_pos..sliced_pos];
    const sliced_fn = rust_txt[sliced_pos..];
    try std.testing.expect(std.mem.indexOf(u8, verified_fn, "core::str::from_utf8_unchecked(") != null);
    try std.testing.expect(std.mem.indexOf(u8, verified_fn, "core::str::from_utf8(") == null);
    try std.testing.expect(std.mem.indexOf(u8, sliced_fn, "core::str::from_utf8(") != null);
    try std.testing.expect(std.mem.indexOf(u8, sliced_fn, "core::str::from_utf8_unchecked(") == null);
    try std.testing.expect(std.mem.indexOf(u8, rust_txt, "fn __aethel_inline_cb_0(") != null);
    try std.testing.expect(std.mem.indexOf(u8, rust_txt, "p.matches_mask(0x") != null);
}

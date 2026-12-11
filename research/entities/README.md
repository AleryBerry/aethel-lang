# Entity storage architecture

This note records a proposed cache- and memory-conscious entity architecture
for Aethel. It describes design choices, not measured performance guarantees.
Storage and query lowerings remain subject to independent semantic
specifications and proofs.

## Tables, tiles, and layout

Each entity type owns one table in its world. Fields are stored in columns by
default, and the layout planner groups columns into tiles according to
whole-program co-access information. The default array-of-structures-of-arrays
(AoSoA) tile width is the SIMD lane count: eight lanes for 32-bit floats on
AVX2. The width is configurable. Tiles are 64-byte aligned. Fields marked
`@cold` go in a separate table so they do not burden hot-field scans.

An explicit `@layout` override remains available. When it is present, the
compiler follows it and explains the resulting layout choice; otherwise, it
explains the choice made by the planner. A function's field access declaration,
such as `~> mut .{position, velocity}`, contributes to whole-program analysis:
the planner uses declared co-access to decide which fields share a tile and
which are hot or cold. The same access information can later inform which
systems may run in parallel, subject to the language's independence and
mutation rules.

Growth is segmented. A tile directory may grow or move, but existing tiles
remain in their allocations, so growth does not relocate tile payloads. The
[segmented AoSoA experiment](../segmented-aosoa/README.md) records a comparison
with geometric growth of a contiguous tiled buffer. At 131,075 rows and
64-lane tiles, segmented growth eliminated 1,048,320 bytes of payload copying
and reduced peak requested memory from 1,572,864 to 573,440 bytes. It also
made many more allocation requests, and scan timings varied by workload; these
are observations from that microbenchmark, not a general speed claim.

## Identity and structural changes

The model has three distinct levels:

1. `Entity(T)` is a storable, typed handle.
2. A sparse slot table maps a handle's slot to its current dense row, if live.
3. A dense row identifies the entity's position in a type's table.

`Row(T)` is only a temporary capability for accessing a dense row; it cannot be
stored. This is enforced by Aethel's no-escaping-views rule. Code that needs to
retain identity across operations stores an `Entity(T)`, not a row or view.

Structural changes are deferred. `spawn` and `despawn` append commands to a
command buffer, which is applied at the `step(state, event)` boundary. The live
set is frozen during a step, so iteration and system scheduling do not observe
entities appearing or disappearing halfway through that step.

Pack a handle as `{index: u24, generation: u32, tag: u8}`. The tag carries the
world brand. Reusing a slot changes its generation; once that generation
saturates, retire the slot rather than allowing an old handle to become valid
again. A store at capacity reports `Result(Entity(T), StoreFull)` instead of
silently overflowing. Fixed-capacity stores can use this behavior to allow
zero allocations.

## Relations, cache validity, and ordering

Relations are dense tables. A relation row may cache its target's resolved
dense row alongside its handle and the world's epoch:

```text
(handle, cached_row, cached_epoch)
```

The validity law is `cached_epoch == world.epoch → resolve(handle) ==
Some(cached_row)`. A cache is trusted only at the matching epoch; otherwise,
the handle must be resolved again. The default stale-target policy is `drop`:
dead links are removed during the normal relation pass. Relation processing
may opt into sort-by-target order or parent-before-child order where the
operation requires it.

Fields marked `@buffered` have separate previous and current columns. Systems
read `prev.field` and write `field`; the columns swap at the step boundary.
Because they are distinct columns, this design needs no aliasing proof between
the previous-value read and current-value write. It also makes cyclic follows
deterministic: every follow reads the same prior-step snapshot rather than
observing an update order within the current step.

## Query lowering and floating-point behavior

Queries lower to tile loops and use per-tile occupancy masks to exclude
unoccupied lanes. The intended correctness statement for a lowering is a
proved equivalence between gather/compute/scatter and the logical iteration:

```text
scatter . compute . gather == naive loop
```

Prefetching is semantics-free: it may affect performance but cannot affect
program results. Vectorized floating-point operations retain strict
floating-point behavior by default. Fusion that changes rounding is permitted
only when explicitly allowed.

## Benchmark plan

Compare candidate layouts and growth strategies using medians, a pinned CPU,
and checksums checked against the logical model. Record workload shape,
capacity, tile width, compiler/toolchain, and allocation measurements alongside
timings. Do not make a speed claim without measurements, and report trade-offs
such as allocation count, payload copying, memory use, and scan time rather
than treating one benchmark result as universal.

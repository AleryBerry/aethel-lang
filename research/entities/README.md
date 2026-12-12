# Entity storage architecture

This note separates the current Lean entity-store model from proposed
implementation design. `aethel-lean/Aethel/Entities/StoreSpec.lean` is the
model of record for the store contract; this architecture note does not extend
that model or claim a result that it has not established.

## Status

`StoreSpec.lean` and `EntityTests.lean` are verified by the explicit command
`cd aethel-lean && lake build Aethel.Entities.StoreSpec Aethel.Tests.EntityTests`;
this is not part of the default project verification audit, since these entity
modules are not imported by `Audit.lean` or `scripts/verify.sh`. `StoreSpec.lean`
proves that the reference implementation satisfies the four store laws, and
`EntityTests.lean` builds the eight named counterexample tests. The four
`RefStore` law theorems have `#print axioms` `[propext, Quot.sound]`; the eight
counterexample theorems have `[propext]`. This is kernel-checked evidence for
the reference model only, not proof of the architecture.
[`docs/VERIFICATION_STATUS.md`](../../docs/VERIFICATION_STATUS.md) now records
these entity build and axiom results while distinguishing them from the
project-wide `Audit.lean`/`scripts/verify.sh` gate. The layout, buffering, and
runtime ideas below remain design intent unless explicitly listed as part of
the Lean model.

## Store model and laws

The Lean model uses a handle
`Handle = { index : Nat, generation : Nat }`. An `Entity(T)` is the result
handed out by `spawn`, containing both the handle and its payload:
`{ handle : Handle, value : T }`. It is not, in this model, a typed handle with
no payload.

The abstract store is a pair:

```text
Store(T) = (live : Handle → Option(T), issued : List(Handle))
```

`get(s, h)` is the interface lookup; for the abstract `Store`, it returns
`live(h)`: `some(v)` when `h` currently addresses value `v`, and `none`
otherwise. `issued(s)` is the list of every handle the store has returned.
The operation interface is:

```text
spawn   : S(T) → T → Result(Entity(T) × S(T), Full)
despawn : S(T) → Handle → Option(T) × S(T)
get     : S(T) → Handle → Option(T)
issued  : S(T) → List(Handle)
```

Store evolution consists of immediate `spawn` transitions that return `.ok`
and `despawn` transitions, including those that return `none`.
`Reachable(s, s')` means zero or more such transitions from `s` to `s'`. The
interface laws stated in `StoreSpec.lean` are:

1. **`spawn_get`**

   ```text
   ∀ v s e s', spawn(s, v) = ok(e, s') → get(s', e.handle) = some(v)
   ```

   Spawning `v` and receiving entity `e` makes `get` at its handle return
   `some(v)` in the resulting store.

2. **`despawn_kills`**

   ```text
   ∀ s h v s', despawn(s, h) = (some(v), s') →
     get(s', h) = none ∧
     ∀ s'', Reachable(s', s'') → get(s'', h) = none
   ```

   Despawning a live handle makes it `none` immediately and in every
   reachable successor store.

3. **`frame`**

   ```text
   ∀ s h1 h2, h1 ≠ h2 →
     (∀ v e s', spawn(s, v) = ok(e, s') → e.handle = h1 →
       get(s', h2) = get(s, h2)) ∧
     (∀ v s', despawn(s, h1) = (v, s') →
       get(s', h2) = get(s, h2))
   ```

   An operation on `h1` leaves `get(h2)` unchanged when the handles differ.

4. **`fresh`**

   ```text
   ∀ v s e s', spawn(s, v) = ok(e, s') →
     e.handle ∉ issued(s)
   ```

   `spawn` never returns a handle already present in the store's `issued` list.

The reference implementation `RefStore` contains `live`, `issued`, and a
monotone `next : Nat`. Each spawn emits `{ index := next, generation := 0 }`,
increments `next`, prepends that handle to `issued`, and updates `live`.
Despawning clears `live` for the handle while leaving `next` and `issued`
unchanged. Thus the reference implementation is append-only: it does not reuse
slots or retire them. Its `Full` error type is present in the interface, but
this unbounded reference `spawn` does not return an error.

### Modelled versus design intent

| Claim | Status | Boundary |
|---|---|---|
| Abstract `live` lookup, `issued` history, operation interface, and four laws | Modelled and proved | `StoreSpec.lean` builds cleanly and proves the reference implementation satisfies the four laws. |
| `RefStore` monotone allocation, generation `0`, and clearing on despawn | Modelled | Concrete reference behavior in `StoreSpec.lean`; append-only allocation only. |
| Packed handle widths, tag, and world brand | Design intent only | Lean has `Nat` index and generation only; no tag, widths, world brand, or world-disjointness law. |
| Slot reuse, generation bump, saturation retirement | Design intent only; later work | Not implemented by `RefStore`; it does not discharge `stale_handle_reuse_aba` or `generation_saturation` for a reusing store. |
| Sparse-slot → dense-row → per-type table representation | Design intent only | A future representation strategy for `live` and `issued`; it must implement abstract `get`. |
| Capacity failure and zero-allocation fixed-capacity store | Design intent only | The reference uses unbounded `Nat` allocation and a `List` cons; its `spawn` never returns `Full`. |
| Deferred command buffer and live-set freeze | Design intent only | The Lean `Step` models immediate operations, not a buffer, batch ordering, or frozen step. |
| Epoch-based relation-cache validity | Design intent only | No `resolve`, epoch advance, or invalidation semantics are modelled. |
| AoSoA columns/tiles, `@cold`, `@buffered`, query lowering, and prefetching | Design intent only | Performance and execution mechanisms are not part of `StoreSpec.lean`. |

These categories describe the current model boundary. `StoreSpec.lean` and
`EntityTests.lean` both build cleanly; the project-wide verification status
remains the authority for recorded entity-store results.

## Tables, tiles, and layout

As an implementation strategy, each entity type may own one table in its
world. Fields may be stored in columns, with a layout planner grouping columns
into tiles based on whole-program co-access information. The default AoSoA
(array-of-structures-of-arrays) tile width is **proposed**, not decided:
candidate choices include SIMD-lane width (eight 32-bit float lanes on AVX2)
and other widths such as the 64-lane tiles in the segmented-growth
microbenchmark. The width would remain configurable. The proposal also uses
64-byte-aligned tiles; this is not part of the Lean model.

`@layout(auto)` and explicit layout widths are present in existing code; they
do not establish a default tile width. `@cold` segmentation is also proposed,
not settled: cold fields would live separately so they do not burden hot-field
scans. An explicit `@layout` override could direct the compiler, with an
explanation of the selected layout. A function's field access declaration,
such as `~> mut .{position, velocity}`, could contribute to whole-program
analysis of co-access and hot/cold placement. The same access information may
inform which systems can run in parallel, subject to independently established
independence and mutation rules.

Segmented growth is a candidate efficiency strategy. A tile directory may
grow or move while existing tiles stay in their allocations, avoiding
relocation of tile payloads. The
[segmented AoSoA experiment](../segmented-aosoa/README.md) compares it with
geometric growth of a contiguous tiled buffer. At 131,075 rows and 64-lane
tiles, segmented growth eliminated 1,048,320 bytes of payload copying and
reduced peak requested memory from 1,572,864 to 573,440 bytes. It also made
many more allocation requests, and scan timings varied by workload. These
are microbenchmark observations, not a general speed claim or proof of the
layout strategy.

## Identity, rows, and structural changes

The sparse-slot → dense-row → per-type table design is a concrete future
representation for the abstract `live` mapping: a handle's index selects a
sparse slot, the slot records whether the generation matches and which dense
row is live, and that row selects the type-table value returned by `get`.
Neither these levels nor this mapping are currently in `StoreSpec.lean`.

The design-intent packed handle is
`{ index: u24, generation: u32, tag: u8 }`. The widths and tag are
implementation choices, not model requirements. The Lean handle uses
`{ index: Nat, generation: Nat }`; it carries no world-brand field and states
no world-disjointness law.

Slot reuse is also design intent, scoped to later work. A reusing implementation
would need a generation change so an old handle cannot become valid again and
would need to retire a slot rather than wrap a saturated generation. The
current append-only reference does not exercise reuse and cannot discharge the
`stale_handle_reuse_aba` or `generation_saturation` counterexamples for a
reusing design.

`Entity(T)` has the normative Lean meaning given above: the value-plus-handle
spawn result. A separate proposed source-level `Entity(T)` as a storable
typed handle therefore needs a distinct name or a clearly specified mapping
before source-level entity work. This is an open naming question: the corpus
already has user record types named `Entity` in
`examples/bevy_ecs_rust.aethel` and
`examples/std_dynamic_showcase.aethel`. This note does not resolve that
collision.

`Row(T)` as a temporary capability that cannot be stored is a proposed
type-system requirement, not a blanket consequence of an established
“no-escaping-views” rule. The documented borrow rules allow returned
caller-rooted views and forbid borrowed closures from escaping; they do not
state that broader blanket rule. Retaining an `Entity`-like identity rather
than a dense row across structural operations remains a design goal.

The proposed structural API defers `spawn` and `despawn` commands to a
`step(state, event)` boundary and freezes the live set during the step. One
possible command ordering is FIFO in call order; this is design intent, not
modelled behavior. One proposed overflow policy is to reject a command with an
explicit `StoreFull` result while leaving the buffer and logical store
unchanged, rather than silently dropping it; this policy is not decided and
must be specified before implementation. `StoreSpec.lean` instead models each
operation as an immediate `Step`, with no command buffer, batch ordering, or
live-set freeze.

The design-intent capacity API is
`Result(Entity(T), StoreFull)`; a fixed-capacity store could use it to avoid
allocation after setup. Neither a capacity bound nor a zero-allocation claim
is represented by the reference implementation, whose `next : Nat` is
unbounded and whose issued history grows via `List` cons.

## Relations, cache validity, and ordering

Relations are proposed as dense tables. A relation row may cache its target's
resolved dense row alongside its handle and world epoch:

```text
(handle, cached_row, cached_epoch)
```

The proposed cache invariant is
`cached_epoch == world.epoch → resolve(handle) == Some(cached_row)`. It is
not a law of `StoreSpec.lean`: `resolve`, epoch advancement, and cache
invalidation are not defined there, so validity remains an invariant to
specify and prove later. A `drop` stale-target policy and sort-by-target or
parent-before-child relation processing are also design choices, not modelled
store behavior.

## Buffered fields and access obligations

Fields marked `@buffered` are proposed to use distinct previous and current
columns. Systems would read `prev.field`, write `field`, and swap the columns
at the step boundary. Given distinct allocations, no aliasing obligation
arises **between the previous and current columns**. This does not eliminate
the remaining obligations: each column access still needs validity, bounds,
initialization, and permission evidence, and any claimed parallel or
cross-column disjointness still needs its own justification.

Distinct previous/current columns can make cyclic follows deterministic:
each follow reads a prior-step snapshot rather than observing update order in
the current step. This behavior and the `@buffered` annotation are design
intent, not part of the Lean store model.

## Query lowering and floating-point behavior

Queries are intended to lower to tile loops with per-tile occupancy masks to
exclude unoccupied lanes. The correctness result for a lowering is **to be
proved**, not established:

```text
scatter . compute . gather == naive loop
```

Prefetching is intended to be semantics-free and not affect program results;
that claim also requires a proof. Vectorized floating-point operations are
intended to retain strict floating-point behavior by default. Fusion that
changes rounding would be permitted only when explicitly allowed.

## Benchmark plan

Compare candidate layouts and growth strategies using medians, a pinned CPU,
and checksums checked against the logical model. Record workload shape,
capacity, tile width, compiler/toolchain, and allocation measurements
alongside timings. Do not make a speed claim without measurements, and report
trade-offs such as allocation count, payload copying, memory use, and scan
time rather than treating one benchmark result as universal.

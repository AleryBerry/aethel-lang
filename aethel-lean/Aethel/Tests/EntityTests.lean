import Aethel.Entities.StoreSpec

/-!
# Entity-store counterexample tests

Eight named counterexamples, one per failure mode of a naive entity store. Each
test pairs a *law-breaking* implementation (which we prove violates one of the
four `EntityStore` laws) with the *law-satisfying* reference implementation from
`Aethel.Entities.StoreSpec`.

For brevity every broken implementation lives over the trivial store type
`Option Nat` (a single shared cell): enough state to expose the exact defect
without any machinery. The exact law being broken is stated next to each test.
-/

namespace Aethel.Tests.EntityTests

open Aethel.Entities

/-! ### 1. `stale_handle_reuse_aba`

A slot is reused without bumping its generation, so an old handle reaches a
fresh value (ABA); when the generation wraps around, the stale handle is
indistinguishable from a newly-issued one. Breaks `fresh`: `spawn` hands out a
handle that is already in `issued`.
-/

def staleHandleIssued : Finset Handle := ⟨[⟨0, 0⟩]⟩

def staleHandleBroken : EntityStore Option Nat :=
  { spawn := fun _ v => .ok (⟨⟨0, 0⟩, v⟩, some v)
    despawn := fun s _ => (s, none)
    get := fun s _ => s
    issued := fun _ => staleHandleIssued }

theorem stale_handle_reuse_aba : ¬ LawFresh staleHandleBroken := by
  intro hFresh
  have hNot := hFresh 0 none ⟨⟨0, 0⟩, 0⟩ (some 0) rfl
  have hIn : (⟨⟨0, 0⟩, 0⟩).handle ∈ staleHandleBroken.issued none := by
    simp [staleHandleBroken, staleHandleIssued, Entity.handle]
  exact hNot hIn

-- Correct pairing: the generational reference implementation satisfies `fresh`.
example : LawFresh (refOps (T := Nat)) := ref_satisfies_fresh

/-! ### 2. `self_follow_alias`

An entity reads and writes the same row with no double buffering, so every
handle aliases one shared cell. Breaks `frame`: spawning `h1` overwrites what
`h2` reads even though `h1 ≠ h2`.
-/

def aliasBroken : EntityStore Option Nat :=
  { spawn := fun _ v => .ok (⟨⟨0, 0⟩, v⟩, some v)
    despawn := fun s _ => (s, none)
    get := fun s _ => s
    issued := fun _ => Finset.empty }

theorem self_follow_alias : ¬ LawFrame aliasBroken := by
  intro hFrame
  have hC := (hFrame none ⟨0, 0⟩ ⟨1, 0⟩ (by decide)).1 0 ⟨⟨0, 0⟩, 0⟩ (some 0) rfl rfl
  simpa [aliasBroken] using hC

example : LawFrame (refOps (T := Nat)) := ref_satisfies_frame

/-! ### 3. `despawn_during_iteration`

Immediate despawn during iteration must be a deferred command buffer; a naive
implementation that "defers" by simply leaving the value in place never kills
the handle. Breaks `despawn_kills`: after `despawn h` the value is still there.
-/

def lazyDespawnBroken : EntityStore Option Nat :=
  { spawn := fun _ v => .ok (⟨⟨0, 0⟩, v⟩, some v)
    despawn := fun s _ => (s, s)
    get := fun s _ => s
    issued := fun _ => Finset.empty }

theorem despawn_during_iteration : ¬ LawDespawnKills lazyDespawnBroken := by
  intro hKills
  have hC := (hKills (some 0) ⟨0, 0⟩ 0 (some 0) rfl).1
  simpa [lazyDespawnBroken] using hC

example : LawDespawnKills (refOps (T := Nat)) := ref_satisfies_despawn_kills

/-! ### 4. `compaction_moves_target`

A swap-and-pop compaction moves a live entity to a different slot, but a raw
dense index is still used afterwards. Breaks `frame`: despawning `h1` (which
triggers compaction) clobbers the value read through `h2`.
-/

def compactionBroken : EntityStore Option Nat :=
  { spawn := fun _ v => .ok (⟨⟨0, 0⟩, v⟩, some v)
    despawn := fun _ _ => (none, none)
    get := fun s _ => s
    issued := fun _ => Finset.empty }

theorem compaction_moves_target : ¬ LawFrame compactionBroken := by
  intro hFrame
  have hC := (hFrame (some 0) ⟨0, 0⟩ ⟨1, 0⟩ (by decide)).2 none none rfl
  simpa [compactionBroken] using hC

example : LawFrame (refOps (T := Nat)) := ref_satisfies_frame

/-! ### 5. `cyclic_follow_order_dependence`

Following a cycle, the result depends on update order unless previous-step reads
are used. Breaks `frame`: a spawn of `h1` mutates the cell that `h2` observes.
-/

def cyclicBroken : EntityStore Option Nat :=
  { spawn := fun _ v => .ok (⟨⟨1, 0⟩, v⟩, some v)
    despawn := fun s _ => (s, s)
    get := fun s h => if h = ⟨0, 0⟩ then s else none
    issued := fun _ => Finset.empty }

theorem cyclic_follow_order_dependence : ¬ LawFrame cyclicBroken := by
  intro hFrame
  have hC := (hFrame none ⟨1, 0⟩ ⟨0, 0⟩ (by decide)).1 0 ⟨⟨1, 0⟩, 0⟩ (some 0) rfl rfl
  simpa [cyclicBroken] using hC

example : LawFrame (refOps (T := Nat)) := ref_satisfies_frame

/-! ### 6. `generation_saturation`

Retiring a slot must distinguish *retirement* from *wrapping*; a saturated
generation counter that wraps reuses a handle that is still recorded as issued.
Breaks `fresh`.
-/

def saturatedIssued : Finset Handle := ⟨[⟨0, 1⟩]⟩

def generationBroken : EntityStore Option Nat :=
  { spawn := fun _ v => .ok (⟨⟨0, 1⟩, v⟩, some v)
    despawn := fun s _ => (s, none)
    get := fun s _ => s
    issued := fun _ => saturatedIssued }

theorem generation_saturation : ¬ LawFresh generationBroken := by
  intro hFresh
  have hNot := hFresh 0 none ⟨⟨0, 1⟩, 0⟩ (some 0) rfl
  have hIn : (⟨⟨0, 1⟩, 0⟩).handle ∈ generationBroken.issued none := by
    simp [generationBroken, saturatedIssued, Entity.handle]
  exact hNot hIn

example : LawFresh (refOps (T := Nat)) := ref_satisfies_fresh

/-! ### 7. `foreign_world_handle`

A handle from another store (a different generation, or never issued by this
store) must not reach a value here. Breaks `frame`: because the store keys by raw
index only, spawning `⟨0, 1⟩` changes what the foreign handle `⟨0, 0⟩` reads.
-/

def foreignBroken : EntityStore Option Nat :=
  { spawn := fun _ v => .ok (⟨⟨0, 1⟩, v⟩, some v)
    despawn := fun s _ => (s, none)
    get := fun s h => if h.index = 0 then s else none
    issued := fun _ => Finset.empty }

theorem foreign_world_handle : ¬ LawFrame foreignBroken := by
  intro hFrame
  have hC := (hFrame none ⟨0, 1⟩ ⟨0, 0⟩ (by decide)).1 0 ⟨⟨0, 1⟩, 0⟩ (some 0) rfl rfl
  simpa [foreignBroken] using hC

example : LawFrame (refOps (T := Nat)) := ref_satisfies_frame

/-! ### 8. `stale_epoch_cache`

A cached row index whose epoch is stale returns a value that was already
overwritten. Breaks `spawn_get`: `get` of a freshly spawned handle returns a
stale value rather than the one just stored.
-/

def staleCacheBroken : EntityStore Option Nat :=
  { spawn := fun _ v => .ok (⟨⟨0, 0⟩, v⟩, some v)
    despawn := fun s _ => (s, none)
    get := fun s _ => match s with | none => none | some x => some (x + 1)
    issued := fun _ => Finset.empty }

theorem stale_epoch_cache : ¬ LawSpawnGet staleCacheBroken := by
  intro hSpawnGet
  have hC := hSpawnGet 0 none ⟨⟨0, 0⟩, 0⟩ (some 0) rfl
  simpa [staleCacheBroken] using hC

example : LawSpawnGet (refOps (T := Nat)) := ref_satisfies_spawn_get

end Aethel.Tests.EntityTests

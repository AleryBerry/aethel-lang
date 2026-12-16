import Aethel.Entities.StoreSpec
import Aethel.Entities.Pool
import Aethel.Entities.PoolLaws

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

example : Aethel.Entities.Pool.WellFormed
    (Aethel.Entities.Pool.empty (T := Nat) 7 3) :=
  Aethel.Entities.Pool.empty_wellFormed 7 3

/-! ### 1. `stale_handle_reuse_aba`

A slot is reused without bumping its generation, so an old handle reaches a
fresh value (ABA); when the generation wraps around, the stale handle is
indistinguishable from a newly-issued one. Breaks `fresh`: `spawn` hands out a
handle that is already in `issued`.
-/

def staleHandleIssued : List Handle := [⟨0, 0⟩]

def staleHandleBroken : EntityStore Option Nat :=
  { spawn := fun _ v => .ok (⟨⟨0, 0⟩, v⟩, some v)
    despawn := fun s _ => (s, none)
    get := fun s _ => s
    issued := fun _ => staleHandleIssued }

theorem stale_handle_reuse_aba : ¬ LawFresh staleHandleBroken := by
  intro hFresh
  have hNot := hFresh 0 none ({ handle := ⟨0, 0⟩, value := 0 } : Entity Nat) (some 0) rfl
  have hIn : (⟨0, 0⟩ : Handle) ∈ staleHandleBroken.issued none := by
    simp [staleHandleBroken, staleHandleIssued]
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
    issued := fun _ => [] }

theorem self_follow_alias : ¬ LawFrame aliasBroken := by
  intro hFrame
  have hC := (hFrame none ⟨0, 0⟩ ⟨1, 0⟩ (by decide)).1 0 ⟨⟨0, 0⟩, 0⟩ (some 0) rfl rfl
  simp [aliasBroken] at hC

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
    issued := fun _ => [] }

theorem despawn_during_iteration : ¬ LawDespawnKills lazyDespawnBroken := by
  intro hKills
  have hC := (hKills (some 0) ⟨0, 0⟩ 0 (some 0) rfl).1
  simp [lazyDespawnBroken] at hC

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
    issued := fun _ => [] }

theorem compaction_moves_target : ¬ LawFrame compactionBroken := by
  intro hFrame
  have hC := (hFrame (some 0) ⟨0, 0⟩ ⟨1, 0⟩ (by decide)).2 none none rfl
  simp [compactionBroken] at hC

example : LawFrame (refOps (T := Nat)) := ref_satisfies_frame

/-! ### 5. `cyclic_follow_order_dependence`

Following a cycle, the result depends on update order unless previous-step reads
are used. Breaks `frame`: a spawn of `h1` mutates the cell that `h2` observes.
-/

def cyclicBroken : EntityStore Option Nat :=
  { spawn := fun _ v => .ok (⟨⟨1, 0⟩, v⟩, some v)
    despawn := fun s _ => (s, s)
    get := fun s h => if h = ⟨0, 0⟩ then s else none
    issued := fun _ => [] }

theorem cyclic_follow_order_dependence : ¬ LawFrame cyclicBroken := by
  intro hFrame
  have hC := (hFrame none ⟨1, 0⟩ ⟨0, 0⟩ (by decide)).1 0 ⟨⟨1, 0⟩, 0⟩ (some 0) rfl rfl
  simp [cyclicBroken] at hC

example : LawFrame (refOps (T := Nat)) := ref_satisfies_frame

/-! ### 6. `generation_saturation`

Retiring a slot must distinguish *retirement* from *wrapping*; a saturated
generation counter that wraps reuses a handle that is still recorded as issued.
Breaks `fresh`.
-/

def saturatedIssued : List Handle := [⟨0, 1⟩]

def generationBroken : EntityStore Option Nat :=
  { spawn := fun _ v => .ok (⟨⟨0, 1⟩, v⟩, some v)
    despawn := fun s _ => (s, none)
    get := fun s _ => s
    issued := fun _ => saturatedIssued }

theorem generation_saturation : ¬ LawFresh generationBroken := by
  intro hFresh
  have hNot := hFresh 0 none ({ handle := ⟨0, 1⟩, value := 0 } : Entity Nat) (some 0) rfl
  have hIn : (⟨0, 1⟩ : Handle) ∈ generationBroken.issued none := by
    simp [generationBroken, saturatedIssued]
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
    issued := fun _ => [] }

theorem foreign_world_handle : ¬ LawFrame foreignBroken := by
  intro hFrame
  have hC := (hFrame none ⟨0, 1⟩ ⟨0, 0⟩ (by decide)).1 0 ⟨⟨0, 1⟩, 0⟩ (some 0) rfl rfl
  simp [foreignBroken] at hC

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
    issued := fun _ => [] }

theorem stale_epoch_cache : ¬ LawSpawnGet staleCacheBroken := by
  intro hSpawnGet
  have hC := hSpawnGet 0 none ⟨⟨0, 0⟩, 0⟩ (some 0) rfl
  simp [staleCacheBroken] at hC

example : LawSpawnGet (refOps (T := Nat)) := ref_satisfies_spawn_get

end Aethel.Tests.EntityTests

namespace Aethel.Tests.EntityTests.PoolTests

open Aethel.Entities

/-! Concrete finite-pool regressions.  These are component checks and do not
count as full-language litmus fixtures. -/

#guard Aethel.Entities.Pool.unpackHandle 0 == none
#guard Aethel.Entities.Pool.unpackHandle
  (Aethel.Entities.Pool.packHandle 3 7 11) == some (3, 7, 11)

example : Aethel.Entities.Pool.unpackHandle
    (Aethel.Entities.Pool.packHandle 3 7 11) = some (3, 7, 11) := by
  apply Aethel.Entities.Pool.unpack_packHandle <;>
    (first | decide | (simp only [Aethel.Entities.Pool.brandLimit,
      Aethel.Entities.Pool.generationLimit, Aethel.Entities.Pool.slotLimit]; decide))

example (h : Handle) : Aethel.Entities.Pool.get
    (Aethel.Entities.Pool.empty (T := Nat) 9 2) h =
    Aethel.Entities.Pool.ghostMapValue
      (Aethel.Entities.Pool.empty (T := Nat) 9 2) h := by
  apply Aethel.Entities.Pool.get_eq_ghostMapValue
  intro h row hrow
  simp [Aethel.Entities.Pool.empty] at hrow

example (h1 h2 : Handle) (hne : h1 ≠ h2) :
    ∀ v e s', Aethel.Entities.Pool.spawn
        (Aethel.Entities.Pool.empty (T := Nat) 9 2) v = .ok (e, s') →
      e.handle = h1 → Aethel.Entities.Pool.get s' h2 =
        Aethel.Entities.Pool.get (Aethel.Entities.Pool.empty (T := Nat) 9 2) h2 := by
  apply Aethel.Entities.Pool.spawn_frame_on_wf
  · intro h row hrow
    simp [Aethel.Entities.Pool.empty] at hrow
  · exact hne

def oneSpawn := Aethel.Entities.Pool.spawn (Aethel.Entities.Pool.empty (T := Nat) 3 2) 99

#guard (match oneSpawn with
  | .ok (entity, store) => Aethel.Entities.Pool.get store entity.handle == some 99
  | .err _ => false)

def oneSpawnHandle : Handle := match oneSpawn with
  | .ok (entity, _) => entity.handle
  | .err _ => ⟨0, 0⟩

#guard Aethel.Entities.Pool.get
  (Aethel.Entities.Pool.empty (T := Nat) 4 2) oneSpawnHandle == none

def spawnedPair :=
  match Aethel.Entities.Pool.spawn (Aethel.Entities.Pool.empty (T := Nat) 5 2) 10 with
  | .err _ => none
  | .ok (first, s1) =>
    match Aethel.Entities.Pool.spawn s1 20 with
    | .err _ => none
    | .ok (second, s2) => some (first, second, s2)

def compacted := match spawnedPair with
  | none => none
  | some (first, second, s) =>
    let (removed, s') := Aethel.Entities.Pool.despawn s first.handle
    some (removed, Aethel.Entities.Pool.get s' second.handle,
      s'.denseSlots 0, s'.denseLength)

#guard compacted == some (some 10, some 20, some 1, 1)

def oneSpawnAtCapacity : Result (Entity Nat × Pool.Store Nat) Full :=
  Pool.spawn (Pool.empty (T := Nat) 3 1) 99

def fullAfterOne : Bool := match oneSpawnAtCapacity with
  | .err _ => false
  | .ok (_, s) => match Pool.spawn s 100 with
    | .err .full => true
    | .ok _ => false

#guard fullAfterOne

example : LawSpawnGet (Pool.ops (T := Nat)) := Pool.spawn_satisfies_spawn_get
example : LawFresh (Pool.ops (T := Nat)) := Pool.spawn_satisfies_fresh

def staleAfterDespawn : Bool := match oneSpawn with
  | .err _ => false
  | .ok (entity, s) =>
    let (_, s') := Aethel.Entities.Pool.despawn s entity.handle
    Aethel.Entities.Pool.get s' entity.handle == none

#guard staleAfterDespawn

def reuseAfterDespawn : Bool := match oneSpawn with
  | .err _ => false
  | .ok (oldEntity, s) =>
    let (_, released) := Aethel.Entities.Pool.despawn s oldEntity.handle
    match Aethel.Entities.Pool.spawn released 101 with
    | .err _ => false
    | .ok (newEntity, reused) =>
      oldEntity.handle.index == newEntity.handle.index &&
        oldEntity.handle.generation != newEntity.handle.generation &&
        Aethel.Entities.Pool.get reused oldEntity.handle == none &&
        Aethel.Entities.Pool.get reused newEntity.handle == some 101

#guard reuseAfterDespawn

def saturatedEncoding : Nat := Aethel.Entities.Pool.packHandle 1
  Aethel.Entities.Pool.generationMax (Aethel.Entities.Pool.slotLimit - 1)

#guard saturatedEncoding != 0

end Aethel.Tests.EntityTests.PoolTests

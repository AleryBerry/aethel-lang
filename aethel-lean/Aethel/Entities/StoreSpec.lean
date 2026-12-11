import Std

/-!
# Entity store: abstract specification and reference implementation

This file defines the *specification* of a generational entity store, before any
concrete implementation. An entity store hands out handles (index + generation
epoch) to callers, keeps every value that is currently alive, and remembers every
handle it has ever issued.

The abstract model is deliberately minimal:

  `store = (live : Handle → Option T)` paired with `(issued : Finset Handle)`.

`live h` is `some v` exactly when handle `h` currently addresses value `v`;
`issued` is the set of every handle the store has ever returned. Four laws
(`spawn_get`, `despawn_kills`, `frame`, `fresh`) are stated as propositions over
an abstract store-interface, and a concrete reference implementation is shown to
satisfy all four — every proof is complete, with no holes, no placeholders, and
no trusted shortcuts.
-/

namespace Aethel.Entities

/-- A generational handle: a slot index plus a generation (epoch) counter. -/
structure Handle where
  index : Nat
  generation : Nat
  deriving DecidableEq

/-- An entity handed out on `spawn`: the value plus the handle that addresses it. -/
structure Entity (T : Type u) where
  handle : Handle
  value : T

/-- The result of an operation that can fail with a store error. -/
inductive Result (α : Type u) (ε : Type v) where
  | ok : α → Result α ε
  | err : ε → Result α ε

/-- The store is full: no fresh handle is available to hand out. -/
inductive Full where
  | full

/--
A finite set of handles, represented as a list. Membership (`∈`) is the set
relation. The reference implementation only ever inserts *fresh* handles, so the
underlying list is duplicate-free in practice; the laws only ever test
membership, so no separate deduplication invariant is required here.
-/
structure Finset (α : Type u) where
  entries : List α

namespace Finset

protected def mem (a : α) (s : Finset α) : Prop := a ∈ s.entries

instance : Membership α (Finset α) := ⟨Finset.mem⟩

/-- The empty set. -/
def empty : Finset α := ⟨[]⟩

theorem mem_empty (a : α) : a ∈ (empty : Finset α) ↔ False := by
  simp [Membership.mem, Finset.mem, empty]

/-- Insert `a` into `s`. -/
def insert (a : α) (s : Finset α) : Finset α := ⟨a :: s.entries⟩

theorem mem_insert_self (a : α) (s : Finset α) : a ∈ insert a s := by
  simp [Membership.mem, Finset.mem, insert]

theorem mem_insert_of_ne {a b : α} (s : Finset α) (hne : a ≠ b) :
    a ∈ insert b s ↔ a ∈ s := by
  simp only [Membership.mem, Finset.mem, insert, List.mem_cons]
  constructor
  · intro h
    rcases h with hEq | hMem
    · exact False.elim (hne hEq)
    · exact hMem
  · intro hMem
    exact Or.inr hMem

end Finset

/-- The abstract entity store: live handles plus the set of every handle ever returned. -/
structure Store (T : Type u) where
  live : Handle → Option T
  issued : Finset Handle

/--
Store operations, threading the store explicitly. `S` is the concrete store
type; the laws below quantify over *any* such implementation, making them the
specification rather than one particular data structure.
-/
structure EntityStore (S : Type u → Type u) (T : Type u) where
  spawn : S T → T → Result (Entity T × S T) Full
  despawn : S T → Handle → Option T × S T
  get : S T → Handle → Option T
  issued : S T → Finset Handle

/-- One step of store evolution. -/
inductive Step (ops : EntityStore S T) : S T → S T → Prop where
  | spawn {s s'} (v : T) (e : Entity T) : ops.spawn s v = .ok (e, s') → Step ops s s'
  | despawn {s s'} (h : Handle) (v : Option T) : ops.despawn s h = (v, s') → Step ops s s'

/-- Reflexive-transitive reachability between stores. -/
inductive Reachable (ops : EntityStore S T) : S T → S T → Prop where
  | refl (s : S T) : Reachable ops s s
  | step {s s' s'' : S T} : Step ops s s' → Reachable ops s' s'' → Reachable ops s s''

/-- `spawn_get`: spawning `v` and receiving handle `h` makes `get h` equal `some v`. -/
def LawSpawnGet (ops : EntityStore S T) : Prop :=
  ∀ v s e s', ops.spawn s v = .ok (e, s') → ops.get s' e.handle = some v

/-- `despawn_kills`: despawning a live handle makes it `none` forever. -/
def LawDespawnKills (ops : EntityStore S T) : Prop :=
  ∀ s h v s', ops.despawn s h = (some v, s') →
    ops.get s' h = none ∧ ∀ s'', Reachable ops s' s'' → ops.get s'' h = none

/-- `frame`: operations on `h1` leave `get h2` unchanged when `h1 ≠ h2`. -/
def LawFrame (ops : EntityStore S T) : Prop :=
  ∀ s h1 h2, h1 ≠ h2 →
    (∀ v e s', ops.spawn s v = .ok (e, s') → e.handle = h1 → ops.get s' h2 = ops.get s h2) ∧
    (∀ v s', ops.despawn s h1 = (v, s') → ops.get s' h2 = ops.get s h2)

/-- `fresh`: spawn never returns a handle that was already issued. -/
def LawFresh (ops : EntityStore S T) : Prop :=
  ∀ v s e s', ops.spawn s v = .ok (e, s') → e.handle ∉ ops.issued s

/-! ## Reference implementation

A concrete store that threads the abstract store with a monotone slot counter.
Two well-formedness invariants are carried structurally so that `fresh` and the
"forever" part of `despawn_kills` hold unconditionally:

* `wf_index`: every issued handle has `index < next`, so the next spawned handle
  `⟨next, 0⟩` is genuinely fresh.
* `wf_live`: every live handle is issued, so a despawned handle is known to be
  issued and therefore never re-spawned.
-/

structure RefStore (T : Type u) where
  live : Handle → Option T
  issued : Finset Handle
  next : Nat
  wf_index : ∀ h, h ∈ issued → h.index < next
  wf_live : ∀ h v, live h = some v → h ∈ issued

namespace RefStore

def get (s : RefStore T) (h : Handle) : Option T := s.live h

def despawn (s : RefStore T) (h : Handle) : Option T × RefStore T :=
  (s.live h,
   { live := fun h' => if h' = h then none else s.live h'
     issued := s.issued
     next := s.next
     wf_index := s.wf_index
     wf_live := by
       intro h' w hLive
       dsimp at hLive
       by_cases hEq : h' = h
       · exfalso
         rw [hEq] at hLive
         rw [if_pos rfl] at hLive
         cases hLive
       · rw [if_neg hEq] at hLive
         exact s.wf_live h' w hLive })

def spawn (s : RefStore T) (v : T) : Result (Entity T × RefStore T) Full :=
  let h : Handle := ⟨s.next, 0⟩
  .ok (⟨h, v⟩,
   { live := fun h' => if h' = h then some v else s.live h'
     issued := Finset.insert h s.issued
     next := s.next + 1
     wf_index := by
       intro h' hMem
       by_cases hEq : h' = h
       · rw [hEq]
         dsimp [Handle.index]
         omega
       · have hMem' : h' ∈ s.issued := (Finset.mem_insert_of_ne s.issued hEq).mp hMem
         have hlt := s.wf_index h' hMem'
         omega
     wf_live := by
       intro h' w hLive
       dsimp at hLive
       by_cases hEq : h' = h
       · rw [hEq]
         exact Finset.mem_insert_self h s.issued
       · rw [if_neg hEq] at hLive
         have hMem : h' ∈ s.issued := s.wf_live h' w hLive
         exact (Finset.mem_insert_of_ne s.issued hEq).mpr hMem })

/-- The empty reference store. -/
def empty : RefStore T :=
  { live := fun _ => none
    issued := Finset.empty
    next := 0
    wf_index := by
      intro h hMem
      exact False.elim ((Finset.mem_empty h).mp hMem)
    wf_live := by
      intro h v hLive
      cases hLive }

end RefStore

/-- The reference implementation, packaged as an abstract `EntityStore`. -/
def refOps {T : Type u} : EntityStore RefStore T :=
  { spawn := RefStore.spawn
    despawn := RefStore.despawn
    get := RefStore.get
    issued := RefStore.issued }

/-! ## The reference implementation satisfies the four laws -/

private theorem preserved_step {T : Type u} (h : Handle) {s s' : RefStore T}
    (hP : RefStore.get s h = none ∧ h ∈ s.issued)
    (hStep : Step (refOps (T := T)) s s') :
    RefStore.get s' h = none ∧ h ∈ s'.issued := by
  rcases hP with ⟨hNone, hIssued⟩
  cases hStep with
  | spawn v e hSpawn =>
    dsimp [RefStore.spawn] at hSpawn
    injection hSpawn with hPair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    have hlt := s.wf_index h hIssued
    have hNe : h ≠ ⟨s.next, 0⟩ := by
      intro hEq
      rw [hEq] at hlt
      dsimp [Handle.index] at hlt
      omega
    constructor
    · dsimp [RefStore.get]
      rw [if_neg hNe]
      exact hNone
    · exact (Finset.mem_insert_of_ne s.issued hNe).mpr hIssued
  | despawn h2 v hDespawn =>
    dsimp [RefStore.despawn] at hDespawn
    injection hDespawn with hLive hS'
    subst s'
    constructor
    · dsimp [RefStore.get]
      by_cases hEq : h = h2
      · rw [hEq]
        simp
      · rw [if_neg hEq]
        exact hNone
    · exact hIssued

private theorem preserved_reachable {T : Type u} (h : Handle) :
    ∀ {s s'' : RefStore T}, Reachable (refOps (T := T)) s s'' →
    RefStore.get s h = none → h ∈ s.issued → RefStore.get s'' h = none := by
  intro s s'' hReach
  induction hReach with
  | refl s0 =>
    intro hNone _hIssued
    exact hNone
  | step hStep hReach' ih =>
    intro hNone hIssued
    have hP' := preserved_step h ⟨hNone, hIssued⟩ hStep
    exact ih hP'.1 hP'.2

theorem ref_satisfies_spawn_get {T : Type u} : LawSpawnGet (refOps (T := T)) := by
  intro v s e s' hSpawn
  dsimp [RefStore.spawn] at hSpawn
  injection hSpawn with hPair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  dsimp [RefStore.get]
  simp

theorem ref_satisfies_despawn_kills {T : Type u} : LawDespawnKills (refOps (T := T)) := by
  intro s h v s' hDespawn
  dsimp [RefStore.despawn] at hDespawn
  injection hDespawn with hLive hS'
  subst s'
  constructor
  · dsimp [RefStore.get]
    simp
  · intro s'' hReach
    have hIssued : h ∈ s.issued := s.wf_live h v hLive
    have hP' : RefStore.get s' h = none ∧ h ∈ s'.issued := by
      constructor
      · dsimp [RefStore.get]
        simp
      · exact hIssued
    exact preserved_reachable h hReach hP'.1 hP'.2

theorem ref_satisfies_frame {T : Type u} : LawFrame (refOps (T := T)) := by
  intro s h1 h2 hNe
  constructor
  · intro v e s' hSpawn hEq
    dsimp [RefStore.spawn] at hSpawn
    injection hSpawn with hPair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    have hEq' : h1 = ⟨s.next, 0⟩ := by
      simpa using hEq.symm
    subst h1
    dsimp [RefStore.get]
    rw [if_neg]
    · rfl
    · intro hEq2
      exact hNe hEq2.symm
  · intro v s' hDespawn
    dsimp [RefStore.despawn] at hDespawn
    injection hDespawn with hLive hS'
    subst s'
    dsimp [RefStore.get]
    rw [if_neg]
    · rfl
    · intro hEq2
      exact hNe hEq2.symm

theorem ref_satisfies_fresh {T : Type u} : LawFresh (refOps (T := T)) := by
  intro v s e s' hSpawn
  dsimp [RefStore.spawn] at hSpawn
  injection hSpawn with hPair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  dsimp [refOps, Entity.handle]
  intro hMem
  have hlt := s.wf_index ⟨s.next, 0⟩ hMem
  dsimp [Handle.index] at hlt
  omega

end Aethel.Entities

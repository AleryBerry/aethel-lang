import Aethel.Entities.PoolRuntime

/-!
Sequential pool reservations. A claim is one linearized increment of the brand
counter. The allocator supplies a first failure or an actual payload capacity.
Resources here are ownership tokens, including zero-length slices. The trace
records successful acquisitions and releases, excluding failed requests.
-/
namespace Aethel.Entities.Pool.Allocation

open Aethel.Entities.Pool.Runtime

structure Reservation where
  brand : Nat
  capacity : Nat
  payloadCapacity : Nat
  deriving DecidableEq, Repr

structure Fits (r : Reservation) (s : Store T) : Prop where
  brand_eq : s.brand = r.brand
  capacity_eq : s.capacity = r.capacity
  reserved : r.capacity ≤ r.payloadCapacity

inductive Buffer where
  | slots | rows | payload
  deriving DecidableEq, Repr

inductive Event where
  | take (b : Buffer)
  | free (b : Buffer)
  deriving DecidableEq, Repr

/-- Each pool has its own ownership stack, keyed externally by its brand.
A mismatched release is a fault, distinguishable from an empty stack. -/
def replay : List Event → List Buffer → Option (List Buffer)
  | [], held => some held
  | .take b :: es, held => replay es (b :: held)
  | .free b :: es, c :: held => if b = c then replay es held else none
  | .free _ :: _, [] => none

inductive Supply where
  | fail (atBuffer : Buffer)
  | grant
  deriving DecidableEq, Repr

inductive Error where
  | capacityTooLarge | brandExhausted | outOfMemory
  deriving DecidableEq, Repr

structure Outcome where
  next : Nat
  result : Except Error Reservation
  events : List Event
  deriving Repr

def init (next n : Nat) (supply : Supply) : Outcome :=
  if slotLimit < n then ⟨next, .error .capacityTooLarge, []⟩
  else if brandLimit ≤ next then ⟨next, .error .brandExhausted, []⟩
  else match supply with
    | .fail .slots => ⟨next+1, .error .outOfMemory, []⟩
    | .fail .rows => ⟨next+1, .error .outOfMemory, [.take .slots, .free .slots]⟩
    | .fail .payload => ⟨next+1, .error .outOfMemory,
        [.take .slots, .take .rows, .free .rows, .free .slots]⟩
    | .grant => ⟨next+1, .ok ⟨next, n, n⟩, [.take .slots, .take .rows, .take .payload]⟩

/-- Declarative outcomes and net ownership. No prescribed implementation of unwind. -/
def InitSpec (next n : Nat) (supply : Supply) (out : Outcome) : Prop :=
  match out.result with
  | .error .capacityTooLarge => slotLimit < n ∧ out.next = next ∧ out.events = []
  | .error .brandExhausted =>
    n ≤ slotLimit ∧ brandLimit ≤ next ∧ out.next = next ∧ out.events = []
  | .error .outOfMemory =>
    n ≤ slotLimit ∧ next < brandLimit ∧ (∃ b, supply = .fail b) ∧
    out.next = next + 1 ∧ replay out.events [] = some []
  | .ok r =>
    n ≤ slotLimit ∧ next < brandLimit ∧ r.brand = next ∧ r.capacity = n ∧
    supply = .grant ∧ r.payloadCapacity = n ∧
    out.next = next + 1 ∧ replay out.events [] = some [.payload, .rows, .slots]

theorem init_refines (next n : Nat) (supply : Supply) :
    InitSpec next n supply (init next n supply) := by
  unfold init
  repeat' split
  all_goals simp_all [InitSpec, replay]

variable {next n : Nat} {supply : Supply} {r : Reservation}

theorem init_success (h : (init next n supply).result = .ok r) :
    n ≤ slotLimit ∧ next < brandLimit ∧ r.brand = next ∧ r.capacity = n ∧
    supply = .grant ∧ r.payloadCapacity = n ∧
    (init next n supply).next = next + 1 ∧
    replay (init next n supply).events [] = some [.payload, .rows, .slots] := by
  simpa only [InitSpec, h] using init_refines next n supply

theorem init_runtime (T : Type) (positive : 0 < next) (h : (init next n supply).result = .ok r) :
    Fits r (empty (T := T) r.brand n) ∧ Valid (empty (T := T) r.brand n) ∧
    Chain (empty (T := T) r.brand n) (List.range n) ∧
    Linked (fun i => initialLink n (i+1)) (initialLink n 0) (List.range n) := by
  obtain ⟨cap, lim, brand, size, _, grant, _⟩ := init_success h
  have hb : 0 < r.brand := brand.symm ▸ positive
  have hb' : r.brand < brandLimit := brand.symm ▸ lim
  exact ⟨⟨rfl, (Nat.min_eq_left cap).trans size.symm,
      size ▸ grant ▸ Nat.le_refl n⟩,
    (empty_valid r.brand n hb hb').1,
    (by simpa only [Nat.min_eq_left cap] using (empty_valid (T := T) r.brand n hb hb').2),
    initial_linked _⟩

/-- The runtime counter starts at one. Even a failed allocation may advance it. -/
theorem counter_mono (next n : Nat) (supply : Supply) :
    next ≤ (init next n supply).next := by
  unfold init
  repeat' split
  all_goals simp

theorem brand_fresh (positive : 0 < next) (h : (init next n supply).result = .ok r) :
    0 < r.brand ∧ r.brand < brandLimit ∧
    (∀ old, old < next → old ≠ r.brand) ∧ r.brand < (init next n supply).next := by
  obtain ⟨_, lim, brand, _, _, _, inc, _⟩ := init_success h
  exact ⟨brand.symm ▸ positive, brand.symm ▸ lim, fun _ lt => Nat.ne_of_lt (brand.symm ▸ lt),
    by simp [brand, inc]⟩

def deinit : List Event := [.free .payload, .free .rows, .free .slots]

theorem deinit_once (h : (init next n supply).result = .ok r) :
    (replay (init next n supply).events []).bind (replay deinit) = some [] ∧
    replay deinit [] = none := by
  simp only [(init_success h).2.2.2.2.2.2, Option.bind_some, deinit, replay, ↓reduceIte,
    and_self]

variable {s t : Store T} {i : Nat} {xs : List Nat}

/-- A successful pop gives room in both the row map and the payload columns.
The same reservation witnesses the updated runtime invariant. -/
theorem spawn_reserved (fits : Fits r s) (ok : Valid s) (chain : Chain s (i :: xs)) (v : T) :
    i < r.capacity ∧ s.denseLength < r.capacity ∧ s.denseLength < r.payloadCapacity ∧
    Fits r (spawnedStore s i v) ∧ Valid (spawnedStore s i v) ∧ Chain (spawnedStore s i v) xs := by
  obtain ⟨_, valid, tail⟩ := spawn_refines ok chain v
  have room : s.denseLength < r.capacity := by
    simpa only [spawnedStore, fits.capacity_eq, Nat.succ_le_iff] using valid.length_le_capacity
  refine ⟨fits.capacity_eq ▸ ((chain.2 i).mp List.mem_cons_self).1, room,
    Nat.lt_of_lt_of_le room fits.reserved, ?_, valid, tail⟩
  exact ⟨by simpa only [spawnedStore] using fits.brand_eq,
    by simpa only [spawnedStore] using fits.capacity_eq, fits.reserved⟩

theorem despawn_reserved (fits : Fits r s) (ok : Valid s) (chain : Chain s xs)
    {h : Handle} {v : T} (out : despawn s h = (some v, t)) :
    Fits r t ∧ Valid t ∧ Chain t (release s (h.index % slotLimit) xs) := by
  refine ⟨?_, despawn_refines ok chain out⟩
  obtain ⟨_, _, row, moved, _, _, _, _, rfl⟩ := despawn_success_decompose s h v t out
  exact ⟨by simpa [despawnedStore] using fits.brand_eq,
    by simpa [despawnedStore] using fits.capacity_eq, fits.reserved⟩

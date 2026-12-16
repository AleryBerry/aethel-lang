import Aethel.Entities.PoolRuntime

/-!
Representable runtime image model with an explicit `freeHead`/`freeNext`
intrusive free list, preserving `Image.Valid` and refining `EntityStore`.
-/
namespace Aethel.Entities.Pool.Runtime

def Representable (s : Store T) : Prop :=
  0 < s.brand ∧ s.brand < brandLimit ∧ s.capacity ≤ slotLimit ∧
  ∀ i, i < s.capacity → s.generation i < generationLimit

theorem valid_representable {s : Store T} (ok : Valid s) : Representable s :=
  ⟨ok.brand_range.1, ok.brand_range.2, ok.capacity_le_slotLimit,
   fun i _ => by have := ok.gen_bound i; unfold generationMax generationLimit at *; omega⟩

structure Image (T : Type u) where
  store : Store T
  freeHead : Option Nat
  freeNext : Nat → Option Nat

namespace Image

def Valid (m : Image T) : Prop :=
  ∃ xs, Runtime.Valid m.store ∧ Chain m.store xs ∧ Linked m.freeNext m.freeHead xs

def initial (brand capacity : Nat) : Image T :=
  let n := min capacity slotLimit
  { store := empty brand capacity
    freeHead := initialLink n 0
    freeNext := fun i => initialLink n (i + 1) }

theorem initial_valid {brand capacity : Nat} (hb : 0 < brand) (hb' : brand < brandLimit) :
    Valid (T := T) (initial brand capacity) := by
  obtain ⟨hv, hc⟩ := empty_valid (T := T) brand capacity hb hb'
  exact ⟨List.range (min capacity slotLimit), hv, hc, initial_linked _⟩

def spawn (m : Image T) (value : T) : Result (Entity T × Image T) Full :=
  match m.freeHead with
  | none => .err .full
  | some i =>
    let e : Entity T := ⟨⟨logicalIndex m.store.brand i, m.store.generation i⟩, value⟩
    .ok (e, { store := spawnedStore m.store i value
              freeHead := m.freeNext i
              freeNext := m.freeNext })

def despawn (m : Image T) (h : Handle) : Option T × Image T :=
  match Pool.despawn m.store h with
  | (none, _) => (none, m)
  | (some v, t) =>
    let i := h.index % slotLimit
    if m.store.generation i = generationMax then
      (some v, { store := t, freeHead := m.freeHead, freeNext := m.freeNext })
    else
      (some v, { store := t, freeHead := some i, freeNext := updateAt m.freeNext i m.freeHead })

def get (m : Image T) (h : Handle) : Option T :=
  Pool.get m.store h

def contains (m : Image T) (h : Handle) : Bool :=
  (Pool.get m.store h).isSome

def length (m : Image T) : Nat :=
  m.store.denseLength

theorem spawn_valid {m : Image T} (ok : Valid m) (value : T) :
    match spawn m value with
    | .err .full => True
    | .ok (_, m') => Valid m' := by
  obtain ⟨xs, sv, ch, lk⟩ := ok
  cases hhead : m.freeHead with
  | none => simp [spawn, hhead]
  | some i =>
    rw [hhead] at lk
    obtain ⟨tail, rfl, lk'⟩ := pop_linked lk
    obtain ⟨_, sv', ch'⟩ := spawn_refines sv ch value
    simp only [spawn, hhead]
    exact ⟨tail, sv', ch', lk'⟩

theorem despawn_valid {m : Image T} (ok : Valid m) (h : Handle) :
    Valid (despawn m h).2 := by
  obtain ⟨xs, sv, ch, lk⟩ := ok
  cases hout : Pool.despawn m.store h with
  | mk res t =>
    cases res with
    | none =>
      simp only [despawn, hout]
      exact ⟨xs, sv, ch, lk⟩
    | some v =>
      obtain ⟨sv', ch'⟩ := despawn_refines sv ch hout
      obtain ⟨_, _, _, _, st, _, _, _, _⟩ := despawn_success_decompose m.store h v t hout
      have absent : h.index % slotLimit ∉ xs := by
        intro mem
        have := (ch.2 _).mp mem
        rw [st] at this
        cases this.2
      simp only [despawn, hout]
      split
      · rename_i hmax
        refine ⟨release m.store (h.index % slotLimit) xs, sv', ch', ?_⟩
        simpa [release, hmax] using lk
      · rename_i hnot
        refine ⟨release m.store (h.index % slotLimit) xs, sv', ch', ?_⟩
        simpa [release, hnot] using push_linked lk absent

inductive Op (T : Type u) where
  | spawn (value : T)
  | get (handle : Handle)
  | contains (handle : Handle)
  | despawn (handle : Handle)
  | length

inductive Response (T : Type u) where
  | spawn (result : Result (Entity T) Full)
  | get (value : Option T)
  | contains (present : Bool)
  | despawn (value : Option T)
  | length (count : Nat)

def step (m : Image T) : Op T → Response T × Image T
  | .spawn v =>
    match spawn m v with
    | .ok (e, m') => (.spawn (.ok e), m')
    | .err .full => (.spawn (.err .full), m)
  | .get h => (.get (get m h), m)
  | .contains h => (.contains (contains m h), m)
  | .despawn h =>
    let (v, m') := despawn m h
    (.despawn v, m')
  | .length => (.length (length m), m)

def ops : EntityStore Image T where
  spawn m v :=
    match spawn m v with
    | .ok (e, m') => .ok (e, m')
    | .err .full => .err .full
  get := get
  despawn := despawn
  issued m := m.store.issuedHandles

inductive Trace : Image T → List (Op T) → List (Response T) → Image T → Prop where
  | nil (m : Image T) : Trace m [] [] m
  | cons {m₀ m₁ m₂ : Image T} {op : Op T} {ops : List (Op T)}
      {r : Response T} {rs : List (Response T)} :
      step m₀ op = (r, m₁) →
      Trace m₁ ops rs m₂ →
      Trace m₀ (op :: ops) (r :: rs) m₂

theorem step_preserves_valid {m m' : Image T} (ok : Valid m) (op : Op T) (r : Response T)
    (hstep : step m op = (r, m')) : Valid m' := by
  cases op with
  | spawn v =>
    have hv := spawn_valid ok v
    simp only [step] at hstep
    cases hs : spawn m v with
    | ok p =>
      simp only [hs] at hstep hv
      cases hstep
      exact hv
    | err e =>
      simp only [hs] at hstep
      cases e
      cases hstep
      exact ok
  | get h =>
    simp only [step] at hstep
    cases hstep
    exact ok
  | contains h =>
    simp only [step] at hstep
    cases hstep
    exact ok
  | despawn h =>
    simp only [step] at hstep
    cases hstep
    exact despawn_valid ok h
  | length =>
    simp only [step] at hstep
    cases hstep
    exact ok

theorem trace_preserves_valid {m₀ m₁ : Image T} {ops : List (Op T)} {rs : List (Response T)}
    (ok : Valid m₀) (ht : Trace m₀ ops rs m₁) : Valid m₁ := by
  induction ht with
  | nil => exact ok
  | cons hstep _ ih => exact ih (step_preserves_valid ok _ _ hstep)

end Image

end Aethel.Entities.Pool.Runtime

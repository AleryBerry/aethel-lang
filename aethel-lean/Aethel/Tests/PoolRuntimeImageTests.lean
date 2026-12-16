import Aethel.Entities.PoolRuntimeImage

namespace Aethel.Tests.PoolRuntimeImageTests

open Aethel.Entities
open Aethel.Entities.Pool
open Aethel.Entities.Pool.Runtime

theorem representable_initial {T : Type u} (brand capacity : Nat)
    (hb : 0 < brand) (hb' : brand < brandLimit) :
    Representable (Image.initial (T := T) brand capacity).store := by
  obtain ⟨_, hv, _, _⟩ := Image.initial_valid (T := T) hb hb'
  exact valid_representable hv

theorem spawn_head_refines {T : Type u} {m : Image T} (ok : Image.Valid m) (v : T)
    {i : Nat} (hhead : m.freeHead = some i) :
    ∃ e m', Image.spawn m v = .ok (e, m') ∧ Image.Valid m' ∧ m'.freeHead = m.freeNext i := by
  have hv := Image.spawn_valid ok v
  simp only [Image.spawn, hhead] at hv ⊢
  exact ⟨_, _, rfl, hv, rfl⟩

theorem despawn_pushes_free_head {T : Type u} {m : Image T} (_ok : Image.Valid m)
    {h : Handle} {v : T} {t : Pool.Store T} (hout : despawn m.store h = (some v, t))
    (hnot : m.store.generation (h.index % slotLimit) ≠ generationMax) :
    (Image.despawn m h).2.freeHead = some (h.index % slotLimit) ∧
    (Image.despawn m h).2.freeNext (h.index % slotLimit) = m.freeHead := by
  simp [Image.despawn, hout, hnot, updateAt]

theorem full_image_returns_full {T : Type u} {m : Image T} (hnone : m.freeHead = none) (v : T) :
    Image.spawn m v = .err .full := by
  simp [Image.spawn, hnone]

theorem retired_slot_not_linked {T : Type u} {m : Image T} (ok : Image.Valid m)
    {h : Handle} {v : T} {t : Pool.Store T} (hout : despawn m.store h = (some v, t))
    (hmax : m.store.generation (h.index % slotLimit) = generationMax) :
    (Image.despawn m h).2.freeHead = m.freeHead ∧
    Image.Valid (Image.despawn m h).2 := by
  refine ⟨by simp [Image.despawn, hout, hmax], Image.despawn_valid ok h⟩

-- Edge regressions: capacity 0/1/2, brand 0 vs brandLimit - 1, full allocation, LIFO reuse, swap-pop
#guard ((Image.initial (T := Nat) 1 0).freeHead).isNone
#guard ((Image.initial (T := Nat) 1 1).freeHead) == some 0
#guard ((Image.initial (T := Nat) 1 2).freeNext 0) == some 1
#guard ((Image.initial (T := Nat) (brandLimit - 1) 1).store.brand) == brandLimit - 1

-- Full allocation on capacity 1
#guard
  let m0 := Image.initial (T := Nat) 1 1
  match Image.spawn m0 42 with
  | .ok (_, m1) =>
    match Image.spawn m1 99 with
    | .err .full => true
    | _ => false
  | .err _ => false

-- LIFO reuse and swap-pop (capacity 2: spawn 0, spawn 1, despawn 0, check length == 1 and get 1 == some 20)
#guard
  let m0 := Image.initial (T := Nat) 1 2
  match Image.spawn m0 10 with
  | .ok (e0, m1) =>
    match Image.spawn m1 20 with
    | .ok (e1, m2) =>
      let (v0, m3) := Image.despawn m2 e0.handle
      v0 == some 10 && Image.length m3 == 1 && Image.get m3 e1.handle == some 20 &&
      m3.freeHead == some 0
    | .err _ => false
  | .err _ => false

end Aethel.Tests.PoolRuntimeImageTests

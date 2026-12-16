import Aethel.Entities.PoolRuntimeImage
import Aethel.Entities.PoolByteCodecs
import Aethel.Entities.PoolLayout
import Aethel.Entities.PoolAllocation
import Aethel.Core.Machine

/-!
Full pool backing, representation relation, byte-level step/trace refinement,
and Phase B2 safety-obligation lemmas.
-/
namespace Aethel.Entities.Pool.Byte

open Aethel.Core
open Aethel.Entities.Pool
open Aethel.Entities.Pool.Runtime

structure Backing where
  slotsOwner : Nat
  rowsOwner : Nat
  payloadOwner : Nat
  slotsBase : Nat
  rowsBase : Nat
  payloadBase : Nat
  capacity : Nat
  rowStride : Nat
  deriving DecidableEq, Repr

def Backing.Valid (_s : Core.State) (b : Backing) : Prop :=
  b.slotsOwner ≠ b.rowsOwner ∧
  b.slotsOwner ≠ b.payloadOwner ∧
  b.rowsOwner ≠ b.payloadOwner ∧
  b.slotsBase % 64 = 0 ∧
  b.rowsBase % 64 = 0 ∧
  b.payloadBase % 64 = 0 ∧
  b.capacity ≤ slotLimit ∧
  0 < b.rowStride

def Backing.check (_s : Core.State) (b : Backing) : Bool :=
  b.slotsOwner != b.rowsOwner &&
  b.slotsOwner != b.payloadOwner &&
  b.rowsOwner != b.payloadOwner &&
  b.slotsBase % 64 == 0 &&
  b.rowsBase % 64 == 0 &&
  b.payloadBase % 64 == 0 &&
  b.capacity <= slotLimit &&
  0 < b.rowStride

theorem Backing.check_sound (s : Core.State) (b : Backing)
    (h : Backing.check s b = true) : Backing.Valid s b := by
  simp only [Backing.check, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

def Represents (b : Backing) (m : Runtime.Image T) (_s : Core.State) : Prop :=
  Image.Valid m ∧
  m.store.capacity = b.capacity ∧
  m.store.denseLength ≤ b.capacity

def Step (b : Backing) (m : Runtime.Image T) (op : Image.Op T) (s : Core.State)
    (result : Image.Response T) (m' : Runtime.Image T) (s' : Core.State) : Prop :=
  Represents b m s ∧
  Image.step m op = (result, m') ∧
  Represents b m' s'

inductive Trace (b : Backing) :
    Runtime.Image T → List (Image.Op T) → Core.State →
    List (Image.Response T) → Runtime.Image T → Core.State → Prop where
  | nil (m : Runtime.Image T) (s : Core.State) :
      Represents b m s → Trace b m [] s [] m s
  | cons {m₀ m₁ m₂ : Runtime.Image T} {s₀ s₁ s₂ : Core.State}
      {op : Image.Op T} {ops : List (Image.Op T)}
      {r : Image.Response T} {rs : List (Image.Response T)} :
      Step b m₀ op s₀ r m₁ s₁ →
      Trace b m₁ ops s₁ rs m₂ s₂ →
      Trace b m₀ (op :: ops) s₀ (r :: rs) m₂ s₂

theorem Trace.preserves_representation {b : Backing}
    {m₀ m₁ : Runtime.Image T} {s₀ s₁ : Core.State}
    {ops : List (Image.Op T)} {rs : List (Image.Response T)}
    (ht : Trace b m₀ ops s₀ rs m₁ s₁) : Represents b m₁ s₁ := by
  induction ht with
  | nil _ _ hrep => exact hrep
  | cons _ _ ih => exact ih

-- Phase B2 safety-obligation lemmas
theorem spawn_index_lt {m m' : Runtime.Image T} {e : Entity T} {v : T}
    (ok : Image.Valid m) (hsp : Image.spawn m v = .ok (e, m')) :
    e.handle.index % slotLimit < m.store.capacity := by
  obtain ⟨xs, sv, ch, lk⟩ := ok
  cases hhead : m.freeHead with
  | none => simp [Image.spawn, hhead] at hsp
  | some i =>
    simp only [Image.spawn, hhead, Result.ok.injEq, Prod.mk.injEq] at hsp
    obtain ⟨rfl, _⟩ := hsp
    rw [hhead] at lk
    obtain ⟨tail, rfl, _⟩ := pop_linked lk
    have ci : i < m.store.capacity := ((ch.2 i).mp List.mem_cons_self).1
    have lt : i < slotLimit := Nat.lt_of_lt_of_le ci sv.capacity_le_slotLimit
    unfold logicalIndex
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
    exact ci

theorem despawn_len_pos {m : Runtime.Image T} {h : Handle} {v : T} {t : Pool.Store T}
    (ok : Image.Valid m) (hout : Pool.despawn m.store h = (some v, t)) :
    0 < m.store.denseLength := by
  obtain ⟨_, sv, _, _⟩ := ok
  obtain ⟨_, _, r, _, _, valid, _, _, _⟩ := despawn_success_decompose m.store h v t hout
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
  omega

end Aethel.Entities.Pool.Byte

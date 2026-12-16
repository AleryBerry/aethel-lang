import Aethel.Laws.PointCollections
import Init.Data.Array.Perm

namespace Aethel.PointCollections

open LawAutoProver PointLaws CacheLayout Core

def checkPerm [DecidableEq α] (current old : Array α) : Bool :=
  current.toList.isPerm old.toList

theorem checkPerm_iff [DecidableEq α] (current old : Array α) :
    checkPerm current old = true ↔ current.Perm old := by
  rw [Array.perm_iff_toList_perm]
  exact List.isPerm_iff

example : checkPerm (#[1, 3, 1] : Array Nat) #[3, 1, 1] = true := by decide
example : checkPerm (#[1, 3, 1] : Array Nat) #[3, 1, 3] = false := by decide

/-- Swap only when both indices are valid. Invalid input has no successful result. -/
def checkedSwap (array : Array α) (i j : Nat) : Option (Array α) :=
  if hi : i < array.size then
    if hj : j < array.size then some (array.swap i j hi hj) else none
  else none

theorem checkedSwap_perm {array result : Array α} {i j : Nat}
    (ran : checkedSwap array i j = some result) : result.Perm array := by
  unfold checkedSwap at ran
  split at ran
  · rename_i hi
    split at ran
    · rename_i hj
      cases ran
      exact Array.swap_perm hi hj
    · contradiction
  · contradiction

theorem checkedSwap_of_provedBounds {array : Array α} {facts : List LawProp}
    {i j length : LawExpr} {env : Env}
    (lengthAgrees : length.eval env = array.size)
    (left : provePoint facts (indexGoal i length) = true)
    (right : provePoint facts (indexGoal j length) = true)
    (valid : ∀ fact ∈ facts, fact.Holds env) :
    ∃ result, checkedSwap array (i.eval env) (j.eval env) = some result ∧ result.Perm array := by
  have hi := index_sound left valid
  have hj := index_sound right valid
  rw [lengthAgrees] at hi hj
  let result := array.swap (i.eval env) (j.eval env) hi hj
  exact ⟨result, by simp [checkedSwap, hi, hj, result], Array.swap_perm hi hj⟩

def runSwaps (array : Array α) : List (Nat × Nat) → Option (Array α)
  | [] => some array
  | (i, j) :: rest => (checkedSwap array i j).bind fun next => runSwaps next rest

/-- The invariant for any finite execution consisting of validated swaps. -/
theorem runSwaps_perm {array result : Array α} {steps : List (Nat × Nat)}
    (ran : runSwaps array steps = some result) : result.Perm array := by
  induction steps generalizing array with
  | nil =>
    cases ran
    exact .refl _
  | cons step rest ih =>
    obtain ⟨next, swapped, continued⟩ := Option.bind_eq_some_iff.mp ran
    exact (ih continued).trans (checkedSwap_perm swapped)

def columnValues (table : Nat → Nat → UInt8) (length column : Nat) : Array UInt8 :=
  Array.ofFn (n := length) fun i => table i.val column

private def swapColumn (table : Nat → Nat → UInt8) (i j f : Nat) : Nat → Nat → UInt8 :=
  writeByteTable (writeByteTable table i f (table j f)) j f (table i f)

theorem swapColumn_perm (table : Nat → Nat → UInt8) {length i j : Nat} (f : Nat)
    (hi : i < length) (hj : j < length) :
    (columnValues (swapColumn table i j f) length f).Perm (columnValues table length f) := by
  let original := columnValues table length f
  have bi : i < original.size := by simpa [original, columnValues] using hi
  have bj : j < original.size := by simpa [original, columnValues] using hj
  have equal : columnValues (swapColumn table i j f) length f = original.swap i j bi bj := by
    apply Array.ext
    · simp [original, columnValues]
    · intro k _ h
      rw [Array.getElem_swap bi bj h]
      simp only [original, columnValues, Array.getElem_ofFn, swapColumn, writeByteTable, and_true]
      by_cases ki : k = i <;> by_cases kj : k = j <;> simp_all
  rw [equal]
  exact Array.swap_perm bi bj

/-- Two physical stores using the pre-swap values refine the logical swap
    for every represented layout. The selected column retains its multiset. -/
theorem physical_column_swap {state : State} {owner : OwnerId} {layout : CollectionLayout}
    {length fields i j f : Nat} {table : Nat → Nat → UInt8}
    (layoutValid : layout.Valid) (represented : ByteCollectionRep state owner layout length fields table)
    (hi : i < length) (hj : j < length) (hf : f < fields) :
    let first := state.store ⟨owner, collectionSlot layout length fields i f⟩ (table j f)
    let final := first.store ⟨owner, collectionSlot layout length fields j f⟩ (table i f)
    ByteCollectionRep final owner layout length fields (swapColumn table i j f) ∧
      (columnValues (swapColumn table i j f) length f).Perm (columnValues table length f) := by
  exact ⟨byteCollection_write_simulation layoutValid (table i f) hj hf
    (byteCollection_write_simulation layoutValid (table j f) hi hf represented),
    swapColumn_perm table f hi hj⟩

example : runSwaps (#[3, 1, 3, 2] : Array Nat) [(0, 1), (2, 3)] = some #[1, 3, 2, 3] := by decide
example : runSwaps (#[3, 1] : Array Nat) [(0, 2)] = none := by decide

/-! ## Collection Proof Source Elaborator (`admitCollectionProofSource`) -/

structure ArrParam where
  name : String
  bits : Nat
  isArray : Bool
  isMut : Bool := false
  id : Nat := 0

structure ArrFn where
  name : String
  params : List ArrParam
  resultBits : Nat
  resultId : Nat
  nextVar : Nat
  nextArr : Nat
  arrayParamResults : List (Nat × Nat)
  flow : ArrFlow
  preconditions : List ArrProp
  postconditions : List ArrProp
  widths : Aethel.PointCollections.ArrWidthCtx :=
    { scalarBits := fun _ => none, arrayBits := fun _ => none }
  scalarCopies : List (Nat × Nat) := []
  arrayCopies : List (Nat × Nat) := []
  scalarWidthEntries : List (Nat × Nat) := []
  arrayWidthEntries : List (Nat × Nat) := []

structure AdmittedCollection (package : PointPackage.CheckedSnapshot) where
  function : ArrFn
  functions : List ArrFn := []
  widths : ArrWidthArtifact
  certificates : List ArrFunctionCertificate

end Aethel.PointCollections

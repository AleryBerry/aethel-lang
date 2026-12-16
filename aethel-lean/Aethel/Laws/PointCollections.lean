import Aethel.Laws.PointFlow
import Aethel.Borrow.LinearIndexSolver
import Aethel.Borrow.IndexedBorrow
import Init.Data.Array.Perm

namespace Aethel.PointCollections

open LawAutoProver PointLaws CacheLayout Core

/-- The caller binds length and capacity to the current logical collection
    version. These obligations remain independent of its physical layout. -/
def indexGoal (index length : LawExpr) : LawProp := .lt index length

def sliceGoal (first stop length : LawExpr) : LawProp :=
  .and (.le first stop) (.le stop length)

def pushGoal (length capacity : LawExpr) : LawProp := .lt length capacity

/-- The expressions describe one collection version. The elaborator is
    responsible for constructing a new version after a length-changing operation. -/
structure Shape where
  length : LawExpr
  capacity : LawExpr

inductive Access where
  | element (index : LawExpr)
  | slice (first stop : LawExpr)
  | push

def Access.goal (shape : Shape) : Access → LawProp
  | .element index => indexGoal index shape.length
  | .slice first stop => sliceGoal first stop shape.length
  | .push => pushGoal shape.length shape.capacity

def Access.require (access : Access) (shape : Shape) (next : PointPackage.Flow) :
    PointPackage.Flow :=
  .obligations [access.goal shape] next

theorem index_sound {facts : List LawProp} {index length : LawExpr} {env : Env}
    (checked : provePoint facts (indexGoal index length) = true)
    (valid : ∀ fact ∈ facts, fact.Holds env) : index.eval env < length.eval env :=
  provePoint_sound facts _ env checked valid

theorem slice_sound {facts : List LawProp} {first stop length : LawExpr} {env : Env}
    (checked : provePoint facts (sliceGoal first stop length) = true)
    (valid : ∀ fact ∈ facts, fact.Holds env) :
    first.eval env ≤ stop.eval env ∧ stop.eval env ≤ length.eval env :=
  provePoint_sound facts _ env checked valid

theorem push_sound {facts : List LawProp} {length capacity : LawExpr} {env : Env}
    (checked : provePoint facts (pushGoal length capacity) = true)
    (valid : ∀ fact ∈ facts, fact.Holds env) : length.eval env < capacity.eval env :=
  provePoint_sound facts _ env checked valid

theorem select_store_same (table : Nat → Nat → UInt8) (i f : Nat) (value : UInt8) :
    writeByteTable table i f value i f = value := by
  simp [writeByteTable]

theorem select_store_other (table : Nat → Nat → UInt8) (i j f g : Nat) (value : UInt8)
    (distinct : i ≠ j ∨ f ≠ g) :
    writeByteTable table i f value j g = table j g := by
  unfold writeByteTable
  split
  · rename_i h
    exact False.elim (distinct.elim (fun ne => ne h.1.symm) (fun ne => ne h.2.symm))
  · rfl

/-- Interpret the same logical write and subsequent read under any valid
    layout, including the padded lanes of an AoSoA tail. -/
theorem select_store_rep {state : State} {owner : OwnerId} {layout : CollectionLayout}
    {length fields i j f g : Nat} {table : Nat → Nat → UInt8}
    (layoutValid : layout.Valid) (represented : ByteCollectionRep state owner layout length fields table)
    (writeRow : i < length) (writeField : f < fields) (readRow : j < length) (readField : g < fields)
    (value : UInt8) :
    (state.store ⟨owner, collectionSlot layout length fields i f⟩ value).byte
        ⟨owner, collectionSlot layout length fields j g⟩ =
      some (writeByteTable table i f value j g) :=
  byteCollection_write_simulation layoutValid value writeRow writeField represented j readRow g readField

theorem slice_index_sound {facts : List LawProp} {first stop length index : LawExpr}
    {env : Env} (sliceChecked : provePoint facts (sliceGoal first stop length) = true)
    (indexChecked : provePoint facts (indexGoal index (.sub stop first)) = true)
    (valid : ∀ fact ∈ facts, fact.Holds env) :
    first.eval env + index.eval env < length.eval env := by
  obtain ⟨ordered, bounded⟩ := slice_sound sliceChecked valid
  have within := index_sound indexChecked valid
  change index.eval env < stop.eval env - first.eval env at within
  omega

theorem select_store_distinct_rows {facts : List LawProp} {i j : LawExpr} {env : Env}
    (checked : provePoint facts (.ne i j) = true)
    (valid : ∀ fact ∈ facts, fact.Holds env) (table : Nat → Nat → UInt8)
    (f g : Nat) (value : UInt8) :
    writeByteTable table (i.eval env) f value (j.eval env) g = table (j.eval env) g :=
  select_store_other table _ _ _ _ value
    (.inl (provePoint_sound facts (.ne i j) env checked valid))

/-- The selected byte offset fits the physical image when the symbolic
    row bound has been proved. A column is already typed by the layout. -/
theorem proved_index_slot_fits {facts : List LawProp} {index len : LawExpr} {env : Env}
    (collection : ByteCollection) (column : Fin collection.fields)
    (lengthAgrees : len.eval env = collection.length)
    (checked : provePoint facts (indexGoal index len) = true)
    (valid : ∀ fact ∈ facts, fact.Holds env) :
    collection.cellOffset (index.eval env) column <
      (collection.layout.encodeBytes collection.length collection.fields (fun _ _ => 0)).length := by
  have within := index_sound checked valid
  rw [lengthAgrees] at within
  rw [CollectionLayout.encodeBytes_length]
  exact collectionSlot_fits collection.valid within column.isLt

/-- The affine solver's slice certificate can justify retaining a fact about
    a read through a different slice after a write. -/
theorem select_store_disjoint_slices {width : Nat} {env : Nat → BitVec width}
    {left right : LinearIndexSolver.Slice} {a b : Interval} {i j : Nat}
    (leftResolved : left.resolve env = some a) (rightResolved : right.resolve env = some b)
    (disjoint : LinearIndexSolver.certifyDisjoint left right = true)
    (writeMember : a.Contains i) (readMember : b.Contains j)
    (table : Nat → Nat → UInt8) (f g : Nat) (value : UInt8) :
    writeByteTable table i f value j g = table j g := by
  apply select_store_other table i j f g value
  left
  intro same
  subst j
  exact LinearIndexSolver.certifyDisjoint_sound leftResolved rightResolved disjoint
    ⟨writeMember, readMember⟩

theorem physical_read_after_disjoint_slice_write
    {width : Nat} {env : Nat → BitVec width}
    {left right : LinearIndexSolver.Slice} {a b : Interval}
    {state : State} {owner : OwnerId} {layout : CollectionLayout}
    {length fields i j f g : Nat} {table : Nat → Nat → UInt8}
    (leftResolved : left.resolve env = some a) (rightResolved : right.resolve env = some b)
    (disjoint : LinearIndexSolver.certifyDisjoint left right = true)
    (writeMember : a.Contains i) (readMember : b.Contains j)
    (layoutValid : layout.Valid) (represented : ByteCollectionRep state owner layout length fields table)
    (writeRow : i < length) (writeField : f < fields) (readRow : j < length) (readField : g < fields)
    (value : UInt8) :
    (state.store ⟨owner, collectionSlot layout length fields i f⟩ value).byte
        ⟨owner, collectionSlot layout length fields j g⟩ = some (table j g) := by
  rw [select_store_rep layoutValid represented writeRow writeField readRow readField value,
    select_store_disjoint_slices leftResolved rightResolved disjoint writeMember readMember table f g value]

/-- The finite check and the independent half-open interval specification
    agree, including for an empty slice. -/
def checkForall (first stop length : Nat) (test : Nat → Bool) : Bool :=
  decide (first ≤ stop ∧ stop ≤ length) &&
    (List.range' first (stop - first)).all test

theorem checkForall_iff {first stop length : Nat} {test : Nat → Bool}
    {predicate : Nat → Prop} (agrees : ∀ i, test i = true ↔ predicate i) :
    checkForall first stop length test = true ↔
      first ≤ stop ∧ stop ≤ length ∧ ∀ i, first ≤ i → i < stop → predicate i := by
  simp only [checkForall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1]
  constructor
  · rintro ⟨⟨ordered, bounded⟩, checked⟩
    exact ⟨ordered, bounded, fun i low high => (agrees i).mp (checked i ⟨low, by omega⟩)⟩
  · rintro ⟨ordered, bounded, holds⟩
    exact ⟨⟨ordered, bounded⟩, fun i ⟨low, high⟩ => (agrees i).mpr (holds i low (by omega))⟩

/-- The same finite slice predicate is checked on logical elements or on
    their physical bytes, for every represented layout. -/
theorem checkForall_rep {state : State} {owner : OwnerId} {layout : CollectionLayout}
    {length fields first stop column : Nat} {table : Nat → Nat → UInt8}
    (represented : ByteCollectionRep state owner layout length fields table)
    (columnFits : column < fields) (test : Nat → UInt8 → Bool) :
    checkForall first stop length
      (fun i => (state.byte ⟨owner, collectionSlot layout length fields i column⟩).any (test i)) =
    checkForall first stop length (fun i => test i (table i column)) := by
  unfold checkForall
  by_cases bounds : first ≤ stop ∧ stop ≤ length
  · simp only [bounds]
    have same : ∀ i ∈ List.range' first (stop - first),
        (state.byte ⟨owner, collectionSlot layout length fields i column⟩).any (test i) =
          test i (table i column) := by
      intro i member
      have inRange := List.mem_range'_1.mp member
      have fits : i < length := by omega
      rw [represented i fits column columnFits]
      rfl
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro checked i member
      rw [← same i member]
      exact checked i member
    · intro checked i member
      rw [same i member]
      exact checked i member
  · simp [bounds]

example : checkForall 2 2 2 (fun _ => false) = true := by decide
example : checkForall 3 2 3 (fun _ => true) = false := by decide
example : checkForall 0 3 3 (fun i => decide (i < 2)) = false := by decide

example : provePoint [] (sliceGoal (.const 2) (.const 2) (.const 2)) = true := by decide
example : provePoint [] (indexGoal (.const 0) (.const 0)) = false := by decide
example : provePoint [] (indexGoal (.const 3) (.const 3)) = false := by decide
example : provePoint [] (pushGoal (.const 3) (.const 3)) = false := by decide

/-! ## Symbolic Array, Slice, McCarthy Select/Store, and Quantifier Verification -/

structure ArrVal where
  len : Nat
  data : Nat → Nat

def ArrVal.toArray (v : ArrVal) : Array Nat :=
  Array.ofFn (n := v.len) fun i => v.data i.val

def ArrVal.write (v : ArrVal) (idx val : Nat) : ArrVal :=
  { v with data := fun k => if k = idx then val else v.data k }

def ArrVal.swap (v : ArrVal) (i j : Nat) : ArrVal :=
  { v with data := fun k => if k = i then v.data j else if k = j then v.data i else v.data k }

theorem ArrVal.swap_toArray_eq (v : ArrVal) {i j : Nat}
    (hi : i < v.len) (hj : j < v.len) :
    (v.swap i j).toArray =
      v.toArray.swap i j (by simpa [ArrVal.toArray] using hi) (by simpa [ArrVal.toArray] using hj) := by
  apply Array.ext
  · simp [ArrVal.toArray, ArrVal.swap]
  · intro k _ h
    rw [Array.getElem_swap (by simpa [ArrVal.toArray] using hi) (by simpa [ArrVal.toArray] using hj) h]
    simp only [ArrVal.toArray, ArrVal.swap, Array.getElem_ofFn]

theorem ArrVal.swap_perm (v : ArrVal) {i j : Nat}
    (hi : i < v.len) (hj : j < v.len) :
    (v.swap i j).toArray.Perm v.toArray := by
  rw [ArrVal.swap_toArray_eq v hi hj]
  exact Array.swap_perm _ _

abbrev ArrEnv := Nat → ArrVal
abbrev ArrState := Env × ArrEnv

structure ArrWidthCtx where
  scalarBits : Nat → Option Nat
  arrayBits : Nat → Option Nat

def ArrWidthEntriesCompatible (entries : List (Nat × Nat)) : Prop :=
  ∀ id bits₁ bits₂, (id, bits₁) ∈ entries → (id, bits₂) ∈ entries → bits₁ = bits₂

def arrWidthEntriesAgree : List (Nat × Nat) → Bool
  | [] => true
  | (id, bits) :: rest =>
    rest.all (fun (otherId, otherBits) => decide (id ≠ otherId ∨ bits = otherBits)) &&
      arrWidthEntriesAgree rest

theorem arrWidthEntriesAgree_sound (entries : List (Nat × Nat))
    (hAgree : arrWidthEntriesAgree entries = true) :
    ArrWidthEntriesCompatible entries := by
  induction entries with
  | nil =>
    simp [ArrWidthEntriesCompatible]
  | cons head rest ih =>
    rcases head with ⟨headId, headBits⟩
    simp only [arrWidthEntriesAgree, Bool.and_eq_true] at hAgree
    have hRest := ih hAgree.2
    intro key bits₁ bits₂ h₁ h₂
    rcases List.mem_cons.mp h₁ with hHead₁ | hTail₁
    · cases hHead₁
      rcases List.mem_cons.mp h₂ with hHead₂ | hTail₂
      · cases hHead₂
        rfl
      · have hPair := List.all_eq_true.mp hAgree.1 (headId, bits₂) hTail₂
        have hSame := of_decide_eq_true hPair
        rcases hSame with hNe | hBits
        · exact False.elim (hNe rfl)
        · exact hBits
    · rcases List.mem_cons.mp h₂ with hHead₂ | hTail₂
      · cases hHead₂
        have hPair := List.all_eq_true.mp hAgree.1 (headId, bits₁) hTail₁
        have hSame := of_decide_eq_true hPair
        rcases hSame with hNe | hBits
        · exact False.elim (hNe rfl)
        · exact hBits.symm
      · exact hRest key bits₁ bits₂ hTail₁ hTail₂

structure ArrWidthArtifact where
  scalarEntries : List (Nat × Nat)
  arrayEntries : List (Nat × Nat)
  scalarCompatible : ArrWidthEntriesCompatible scalarEntries
  arrayCompatible : ArrWidthEntriesCompatible arrayEntries

def ArrWidthArtifact.toCtx (artifact : ArrWidthArtifact) : ArrWidthCtx :=
  { scalarBits := fun id => (artifact.scalarEntries.find? (·.1 == id)).map Prod.snd
    arrayBits := fun id => (artifact.arrayEntries.find? (·.1 == id)).map Prod.snd }

private theorem widthEntry_lookup_of_mem (entries : List (Nat × Nat))
    (hCompatible : ArrWidthEntriesCompatible entries) {id bits : Nat}
    (hMem : (id, bits) ∈ entries) :
    (entries.find? (·.1 == id)).map Prod.snd = some bits := by
  induction entries with
  | nil => cases hMem
  | cons head rest ih =>
    rcases head with ⟨headId, headBits⟩
    by_cases hSame : headId = id
    · have hHead : (id, headBits) ∈ (headId, headBits) :: rest := by simp [hSame]
      have hBits := hCompatible id headBits bits hHead hMem
      simp [hSame, hBits]
    · have hMemRest : (id, bits) ∈ rest := by
        rcases List.mem_cons.mp hMem with hHead | hTail
        · have hKeyEq : id = headId := congrArg Prod.fst hHead
          exact False.elim (hSame hKeyEq.symm)
        · exact hTail
      have hCompatibleRest : ArrWidthEntriesCompatible rest := by
        intro key bits₁ bits₂ h₁ h₂
        exact hCompatible key bits₁ bits₂
          (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂)
      simp only [List.find?_cons, beq_false_of_ne hSame]
      exact ih hCompatibleRest hMemRest

theorem ArrWidthArtifact.scalarBits_of_entry (artifact : ArrWidthArtifact)
    {id bits : Nat} (hEntry : (id, bits) ∈ artifact.scalarEntries) :
    artifact.toCtx.scalarBits id = some bits := by
  exact widthEntry_lookup_of_mem artifact.scalarEntries artifact.scalarCompatible hEntry

theorem ArrWidthArtifact.arrayBits_of_entry (artifact : ArrWidthArtifact)
    {id bits : Nat} (hEntry : (id, bits) ∈ artifact.arrayEntries) :
    artifact.toCtx.arrayBits id = some bits := by
  exact widthEntry_lookup_of_mem artifact.arrayEntries artifact.arrayCompatible hEntry

theorem ArrWidthArtifact.scalarBits_supported (artifact : ArrWidthArtifact) {id bits : Nat}
    (hBits : artifact.toCtx.scalarBits id = some bits) :
    (id, bits) ∈ artifact.scalarEntries := by
  cases hFind : artifact.scalarEntries.find? (·.1 == id) with
  | none => simp [ArrWidthArtifact.toCtx, hFind] at hBits
  | some pair =>
    rcases pair with ⟨key, value⟩
    have hValue : value = bits := by
      simpa [ArrWidthArtifact.toCtx, hFind] using hBits
    have hKeyPred : (key == id) = true := by
      exact List.find?_some (p := fun p : Nat × Nat => p.1 == id) hFind
    have hKey : key = id := beq_iff_eq.mp hKeyPred
    subst key
    subst value
    exact List.mem_of_find?_eq_some hFind

theorem ArrWidthArtifact.arrayBits_supported (artifact : ArrWidthArtifact) {id bits : Nat}
    (hBits : artifact.toCtx.arrayBits id = some bits) :
    (id, bits) ∈ artifact.arrayEntries := by
  cases hFind : artifact.arrayEntries.find? (·.1 == id) with
  | none => simp [ArrWidthArtifact.toCtx, hFind] at hBits
  | some pair =>
    rcases pair with ⟨key, value⟩
    have hValue : value = bits := by
      simpa [ArrWidthArtifact.toCtx, hFind] using hBits
    have hKeyPred : (key == id) = true := by
      exact List.find?_some (p := fun p : Nat × Nat => p.1 == id) hFind
    have hKey : key = id := beq_iff_eq.mp hKeyPred
    subst key
    subst value
    exact List.mem_of_find?_eq_some hFind

structure ArrFunctionWidthEvidence (artifact : ArrWidthArtifact)
    (scalarEntries arrayEntries : List (Nat × Nat)) : Prop where
  scalarEntriesInArtifact :
    ∀ id bits, (id, bits) ∈ scalarEntries → (id, bits) ∈ artifact.scalarEntries
  arrayEntriesInArtifact :
    ∀ id bits, (id, bits) ∈ arrayEntries → (id, bits) ∈ artifact.arrayEntries

theorem ArrFunctionWidthEvidence.scalarLookup
    {artifact : ArrWidthArtifact} {scalarEntries arrayEntries : List (Nat × Nat)}
    (evidence : ArrFunctionWidthEvidence artifact scalarEntries arrayEntries)
    {id bits : Nat} (hEntry : (id, bits) ∈ scalarEntries) :
    artifact.toCtx.scalarBits id = some bits :=
  artifact.scalarBits_of_entry (evidence.scalarEntriesInArtifact id bits hEntry)

theorem ArrWidthArtifact.toCtx_eq_of_entries_eq {a b : ArrWidthArtifact}
    (hScalar : a.scalarEntries = b.scalarEntries)
    (hArray : a.arrayEntries = b.arrayEntries) :
    a.toCtx = b.toCtx := by
  cases a
  cases b
  simp only [] at hScalar hArray
  subst hScalar
  subst hArray
  rfl

theorem ArrFunctionWidthEvidence.arrayLookup
    {artifact : ArrWidthArtifact} {scalarEntries arrayEntries : List (Nat × Nat)}
    (evidence : ArrFunctionWidthEvidence artifact scalarEntries arrayEntries)
    {id bits : Nat} (hEntry : (id, bits) ∈ arrayEntries) :
    artifact.toCtx.arrayBits id = some bits :=
  artifact.arrayBits_of_entry (evidence.arrayEntriesInArtifact id bits hEntry)

def fitsWidth (bits value : Nat) : Prop :=
  value < 2 ^ bits

def ArrVal.Fits (v : ArrVal) (bits : Nat) : Prop :=
  ∀ idx, idx < v.len → fitsWidth bits (v.data idx)

def ArrVal.ofList (vals : List Nat) : ArrVal :=
  { len := vals.length, data := fun k => vals[k]?.getD 0 }

theorem ArrVal.ofList_fits (vals : List Nat) (bits : Nat)
    (hFits : ∀ value ∈ vals, fitsWidth bits value) :
    (ArrVal.ofList vals).Fits bits := by
  induction vals with
  | nil =>
    intro idx hIdx
    change idx < 0 at hIdx
    omega
  | cons value tail ih =>
    intro idx hIdx
    change idx < (value :: tail).length at hIdx
    by_cases hZero : idx = 0
    · subst idx
      have hValue := hFits value (by simp)
      simpa [ArrVal.Fits, ArrVal.ofList] using hValue
    · obtain ⟨j, hj⟩ : ∃ j, idx = j + 1 := by
        refine ⟨idx - 1, ?_⟩
        omega
      subst idx
      have hTailBound : j < tail.length := by
        simp only [List.length_cons] at hIdx
        omega
      have hTailFits : ∀ v ∈ tail, fitsWidth bits v := by
        intro v hv
        exact hFits v (List.mem_cons_of_mem value hv)
      have hTail := ih hTailFits j hTailBound
      simpa [ArrVal.Fits, ArrVal.ofList] using hTail

example (bits : Nat) (vals : List Nat)
    (hFits : ∀ value ∈ vals, fitsWidth bits value) :
    (ArrVal.ofList vals).Fits bits :=
  ArrVal.ofList_fits vals bits hFits

def WellTypedArrState (widths : ArrWidthCtx) (st : ArrState) : Prop :=
  (∀ id bits, widths.scalarBits id = some bits → fitsWidth bits (st.1 id)) ∧
  (∀ id bits idx, widths.arrayBits id = some bits →
    idx < (st.2 id).len → fitsWidth bits ((st.2 id).data idx))

def ArrState.setScalar (st : ArrState) (id value : Nat) : ArrState :=
  (fun k => if k = id then value else st.1 k, st.2)

def ArrState.setArray (st : ArrState) (id : Nat) (value : ArrVal) : ArrState :=
  (st.1, fun k => if k = id then value else st.2 k)

theorem arrayInit_values_preserves_wellTyped (widths : ArrWidthCtx) (st : ArrState)
    (arrId bits : Nat) (vals : List Nat) (hTyped : WellTypedArrState widths st)
    (hWidth : widths.arrayBits arrId = some bits)
    (hFits : ∀ value ∈ vals, fitsWidth bits value) :
    WellTypedArrState widths (st.setArray arrId (ArrVal.ofList vals)) := by
  constructor
  · intro id width hScalarWidth
    simp only [ArrState.setArray]
    exact hTyped.1 id width hScalarWidth
  · intro id width idx hArrayWidth hBound
    by_cases hId : id = arrId
    · subst id
      rw [hWidth] at hArrayWidth
      cases hArrayWidth
      simp only [ArrState.setArray] at hBound ⊢
      exact ArrVal.ofList_fits vals bits hFits idx hBound
    · simp [ArrState.setArray, hId] at hBound ⊢
      exact hTyped.2 id width idx hArrayWidth hBound

theorem wellTypedArrState_read_range (widths : ArrWidthCtx) (st : ArrState)
    (arrayId idx bits : Nat) (hTyped : WellTypedArrState widths st)
    (hWidth : widths.arrayBits arrayId = some bits)
    (hBound : idx < (st.2 arrayId).len) :
    fitsWidth bits ((st.2 arrayId).data idx) :=
  hTyped.2 arrayId bits idx hWidth hBound

theorem wellTypedArrState_array_fits (widths : ArrWidthCtx) (st : ArrState)
    (id bits : Nat) (hTyped : WellTypedArrState widths st)
    (hWidth : widths.arrayBits id = some bits) :
    (st.2 id).Fits bits :=
  fun idx hBound => hTyped.2 id bits idx hWidth hBound

theorem ArrVal.write_fits (v : ArrVal) (bits idx value : Nat)
    (hFits : v.Fits bits) (hValue : fitsWidth bits value) :
    (v.write idx value).Fits bits := by
  intro k hk
  simp only [ArrVal.write]
  by_cases hEq : k = idx
  · simp [hEq]
    exact hValue
  · simp [hEq]
    exact hFits k hk

theorem ArrVal.swap_fits (v : ArrVal) (bits i j : Nat)
    (hFits : v.Fits bits) (hi : i < v.len) (hj : j < v.len) :
    (v.swap i j).Fits bits := by
  intro k hk
  simp only [ArrVal.swap]
  by_cases hI : k = i
  · subst k
    simp
    exact hFits j hj
  · by_cases hJ : k = j
    · subst k
      simp [hI]
      exact hFits i hi
    · simp [hI, hJ]
      exact hFits k hk

theorem arrayRead_preserves_wellTyped (widths : ArrWidthCtx) (st : ArrState)
    (dst src idx bits : Nat) (hTyped : WellTypedArrState widths st)
    (hDstWidth : widths.scalarBits dst = some bits)
    (hSrcWidth : widths.arrayBits src = some bits)
    (hBound : idx < (st.2 src).len) :
    WellTypedArrState widths (st.setScalar dst ((st.2 src).data idx)) := by
  constructor
  · intro id width hWidth
    by_cases hId : id = dst
    · subst id
      have hSrc := hTyped.2 src bits idx hSrcWidth hBound
      rw [hDstWidth] at hWidth
      cases hWidth
      simp [ArrState.setScalar]
      exact hSrc
    · simp [ArrState.setScalar, hId]
      exact hTyped.1 id width hWidth
  · intro id width k hWidth hBound'
    simp only [ArrState.setScalar]
    exact hTyped.2 id width k hWidth hBound'

theorem arrayWrite_preserves_wellTyped (widths : ArrWidthCtx) (st : ArrState)
    (dst src idx value bits : Nat) (hTyped : WellTypedArrState widths st)
    (hDstWidth : widths.arrayBits dst = some bits)
    (hSrcWidth : widths.arrayBits src = some bits)
    (_hBound : idx < (st.2 src).len)
    (hValue : fitsWidth bits value) :
    WellTypedArrState widths (st.setArray dst ((st.2 src).write idx value)) := by
  constructor
  · intro id width hWidth
    simp only [ArrState.setArray]
    exact hTyped.1 id width hWidth
  · intro id width k hWidth hBound'
    by_cases hId : id = dst
    · subst id
      have hSourceFits := wellTypedArrState_array_fits widths st src bits hTyped hSrcWidth
      rw [hDstWidth] at hWidth
      cases hWidth
      simp only [ArrState.setArray] at hBound' ⊢
      exact ArrVal.write_fits (st.2 src) bits idx value hSourceFits hValue k hBound'
    · simp [ArrState.setArray, hId] at hBound' ⊢
      exact hTyped.2 id width k hWidth hBound'

theorem arraySwap_preserves_wellTyped (widths : ArrWidthCtx) (st : ArrState)
    (dst src i j bits : Nat) (hTyped : WellTypedArrState widths st)
    (hDstWidth : widths.arrayBits dst = some bits)
    (hSrcWidth : widths.arrayBits src = some bits)
    (hi : i < (st.2 src).len) (hj : j < (st.2 src).len) :
    WellTypedArrState widths (st.setArray dst ((st.2 src).swap i j)) := by
  constructor
  · intro id width hWidth
    simp only [ArrState.setArray]
    exact hTyped.1 id width hWidth
  · intro id width k hWidth hBound'
    by_cases hId : id = dst
    · subst id
      have hSourceFits := wellTypedArrState_array_fits widths st src bits hTyped hSrcWidth
      rw [hDstWidth] at hWidth
      cases hWidth
      simp only [ArrState.setArray] at hBound' ⊢
      exact ArrVal.swap_fits (st.2 src) bits i j hSourceFits hi hj k hBound'
    · simp [ArrState.setArray, hId] at hBound' ⊢
      exact hTyped.2 id width k hWidth hBound'

theorem arrayCopy_preserves_wellTyped (widths : ArrWidthCtx) (st : ArrState)
    (dst src bits : Nat) (hTyped : WellTypedArrState widths st)
    (hDstWidth : widths.arrayBits dst = some bits)
    (hSrcWidth : widths.arrayBits src = some bits) :
    WellTypedArrState widths (st.setArray dst (st.2 src)) := by
  constructor
  · intro id width hWidth
    simp only [ArrState.setArray]
    exact hTyped.1 id width hWidth
  · intro id width k hWidth hBound
    by_cases hId : id = dst
    · subst id
      rw [hDstWidth] at hWidth
      cases hWidth
      simp only [ArrState.setArray] at hBound ⊢
      exact hTyped.2 src bits k hSrcWidth hBound
    · simp [ArrState.setArray, hId] at hBound ⊢
      exact hTyped.2 id width k hWidth hBound

example : fitsWidth 8 255 := by change 255 < 2 ^ 8; decide

example : ¬ fitsWidth 8 256 := by change ¬ 256 < 2 ^ 8; decide

example (v : ArrVal) (bits idx value : Nat)
    (hFits : v.Fits bits) (hValue : fitsWidth bits value) :
    (v.write idx value).Fits bits :=
  ArrVal.write_fits v bits idx value hFits hValue

example (v : ArrVal) (bits i j : Nat)
    (hFits : v.Fits bits) (hi : i < v.len) (hj : j < v.len) :
    (v.swap i j).Fits bits :=
  ArrVal.swap_fits v bits i j hFits hi hj

example (widths : ArrWidthCtx) (st : ArrState) (src idx bits : Nat)
    (hTyped : WellTypedArrState widths st)
    (hWidth : widths.arrayBits src = some bits)
    (hBound : idx < (st.2 src).len) :
    fitsWidth bits ((st.2 src).data idx) :=
  wellTypedArrState_read_range widths st src idx bits hTyped hWidth hBound

mutual
inductive ArrTerm where
  | var (id : Nat)
  | store (base : ArrTerm) (idx val : ArrExpr)
  | swapTerm (base : ArrTerm) (i j : ArrExpr)
  deriving DecidableEq

inductive ArrExpr where
  | var (id : Nat)
  | const (n : Nat)
  | arrLen (arr : Nat)
  | select (arr : ArrTerm) (idx : ArrExpr)
  | add (a b : ArrExpr)
  | sub (a b : ArrExpr)
  | mulConst (c : Nat) (e : ArrExpr)
  | min (a b : ArrExpr)
  | max (a b : ArrExpr)
  deriving DecidableEq
end

inductive ArrProp where
  | tt
  | ff
  | eq (a b : ArrExpr)
  | ne (a b : ArrExpr)
  | le (a b : ArrExpr)
  | lt (a b : ArrExpr)
  | not (a : ArrProp)
  | and (a b : ArrProp)
  | or (a b : ArrProp)
  | imp (a b : ArrProp)
  | forallRange (k : Nat) (lo hi : ArrExpr) (body : ArrProp)
  | perm (arrId oldArrId : Nat)
  deriving DecidableEq

mutual
def ArrTerm.eval : ArrTerm → ArrState → ArrVal
  | .var id, (_, aenv) => aenv id
  | .store base idx val, st => (base.eval st).write (idx.eval st) (val.eval st)
  | .swapTerm base i j, st => (base.eval st).swap (i.eval st) (j.eval st)

def ArrExpr.eval : ArrExpr → ArrState → Nat
  | .var id, (env, _) => env id
  | .const n, _ => n
  | .arrLen arr, (_, aenv) => (aenv arr).len
  | .select arr idx, st => (arr.eval st).data (idx.eval st)
  | .add a b, st => a.eval st + b.eval st
  | .sub a b, st => a.eval st - b.eval st
  | .mulConst c e, st => c * e.eval st
  | .min a b, st => Nat.min (a.eval st) (b.eval st)
  | .max a b, st => Nat.max (a.eval st) (b.eval st)
end

def ArrExpr.fitsOn (_widths : ArrWidthCtx) (st : ArrState) (bits : Nat) (e : ArrExpr) : Prop :=
  fitsWidth bits (e.eval st)

theorem arrayInit_preserves_wellTyped (widths : ArrWidthCtx) (st : ArrState)
    (arrId bits : Nat) (elems : List ArrExpr)
    (hTyped : WellTypedArrState widths st)
    (hWidth : widths.arrayBits arrId = some bits)
    (hFits : ∀ value ∈ elems.map (·.eval st), fitsWidth bits value) :
    WellTypedArrState widths
      (st.setArray arrId (ArrVal.ofList (elems.map (·.eval st)))) :=
  arrayInit_values_preserves_wellTyped widths st arrId bits
    (elems.map (·.eval st)) hTyped hWidth hFits

def ArrProp.Holds : ArrProp → ArrState → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .eq a b, st => a.eval st = b.eval st
  | .ne a b, st => a.eval st ≠ b.eval st
  | .le a b, st => a.eval st ≤ b.eval st
  | .lt a b, st => a.eval st < b.eval st
  | .not a, st => ¬ a.Holds st
  | .and a b, st => a.Holds st ∧ b.Holds st
  | .or a b, st => a.Holds st ∨ b.Holds st
  | .imp a b, st => a.Holds st → b.Holds st
  | .forallRange k lo hi body, (env, aenv) =>
    ∀ idx, lo.eval (env, aenv) ≤ idx → idx < hi.eval (env, aenv) →
      body.Holds (fun id' => if id' = k then idx else env id', aenv)
  | .perm a b, (_, aenv) => (aenv a).toArray.Perm (aenv b).toArray

theorem ArrExpr.fitsOn_iff_widthGoal (widths : ArrWidthCtx) (st : ArrState)
    (bits : Nat) (e : ArrExpr) :
    e.fitsOn widths st bits ↔
      (ArrProp.lt e (.const (2 ^ bits))).Holds st := Iff.rfl

def ArrProp.evalBool : ArrProp → ArrState → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .eq a b, st => decide (a.eval st = b.eval st)
  | .ne a b, st => decide (a.eval st ≠ b.eval st)
  | .le a b, st => decide (a.eval st ≤ b.eval st)
  | .lt a b, st => decide (a.eval st < b.eval st)
  | .not a, st => !a.evalBool st
  | .and a b, st => a.evalBool st && b.evalBool st
  | .or a b, st => a.evalBool st || b.evalBool st
  | .imp a b, st => !a.evalBool st || b.evalBool st
  | .forallRange _ _ _ _, _ => false
  | .perm _ _, _ => false

/-! ### Scalar Abstraction & Congruence Proving -/

inductive ArrAtomKey where
  | len (arr : Nat)
  | sel (arr : ArrTerm) (idx : ArrExpr)
  deriving DecidableEq

mutual
private def termKeys : ArrTerm → List ArrAtomKey
  | .var _ => []
  | .store base idx val => termKeys base ++ exprKeys idx ++ exprKeys val
  | .swapTerm base i j => termKeys base ++ exprKeys i ++ exprKeys j

private def exprKeys : ArrExpr → List ArrAtomKey
  | .var _ | .const _ => []
  | .arrLen arr => [.len arr]
  | .select arr idx => termKeys arr ++ exprKeys idx ++ [.sel arr idx]
  | .add a b | .sub a b | .min a b | .max a b => exprKeys a ++ exprKeys b
  | .mulConst _ e => exprKeys e
end

private def propKeys : ArrProp → List ArrAtomKey
  | .tt | .ff | .perm _ _ => []
  | .eq a b | .ne a b | .le a b | .lt a b => exprKeys a ++ exprKeys b
  | .not a => propKeys a
  | .and a b | .or a b | .imp a b => propKeys a ++ propKeys b
  | .forallRange _ lo hi _ => exprKeys lo ++ exprKeys hi

private def indexOfKey (keys : List ArrAtomKey) (k : ArrAtomKey) : Nat :=
  match keys with
  | [] => 0
  | x :: xs => if x == k then 0 else 1 + indexOfKey xs k

private theorem indexOfKey_getElem (keys : List ArrAtomKey) (k : ArrAtomKey)
    (hMem : k ∈ keys) :
    ∃ h : indexOfKey keys k < keys.length, keys[indexOfKey keys k] = k := by
  induction keys with
  | nil => cases hMem
  | cons x xs ih =>
    simp only [indexOfKey]
    by_cases hEq : x = k
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨Nat.zero_lt_succ _, rfl⟩
    · have hNe : (x == k) = false := beq_false_of_ne hEq
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      have hTail : k ∈ xs := by
        rcases List.mem_cons.mp hMem with rfl | hT
        · exact False.elim (hEq rfl)
        · exact hT
      obtain ⟨hLt, hGet⟩ := ih hTail
      refine ⟨by rw [Nat.add_comm]; exact Nat.succ_lt_succ hLt, ?_⟩
      simp only [Nat.add_comm 1, List.getElem_cons_succ]
      exact hGet

private def absExpr (keys : List ArrAtomKey) (base : Nat) : ArrExpr → LawExpr
  | .var id => .var id
  | .const n => .const n
  | .arrLen arr => .var (base + indexOfKey keys (.len arr))
  | .select arr idx => .var (base + indexOfKey keys (.sel arr idx))
  | .add a b => .add (absExpr keys base a) (absExpr keys base b)
  | .sub a b => .sub (absExpr keys base a) (absExpr keys base b)
  | .mulConst c e => .mulConst c (absExpr keys base e)
  | .min a b => .min (absExpr keys base a) (absExpr keys base b)
  | .max a b => .max (absExpr keys base a) (absExpr keys base b)

private def absProp (keys : List ArrAtomKey) (base : Nat) : ArrProp → Option LawProp
  | .tt => some .tt
  | .ff => some .ff
  | .eq a b => some (.eq (absExpr keys base a) (absExpr keys base b))
  | .ne a b => some (.ne (absExpr keys base a) (absExpr keys base b))
  | .le a b => some (.le (absExpr keys base a) (absExpr keys base b))
  | .lt a b => some (.lt (absExpr keys base a) (absExpr keys base b))
  | .not a => (absProp keys base a).map .not
  | .and a b =>
    match absProp keys base a, absProp keys base b with
    | some la, some lb => some (.and la lb)
    | _, _ => none
  | .or a b =>
    match absProp keys base a, absProp keys base b with
    | some la, some lb => some (.or la lb)
    | _, _ => none
  | .imp a b =>
    match absProp keys base a, absProp keys base b with
    | some la, some lb => some (.imp la lb)
    | _, _ => none
  | .forallRange _ _ _ _ | .perm _ _ => none

private def absEnv (keys : List ArrAtomKey) (base : Nat) (st : ArrState) : Env :=
  fun id =>
    if id < base then st.1 id
    else match keys[id - base]? with
      | some (.len arr) => (st.2 arr).len
      | some (.sel arr idx) => (arr.eval st).data (idx.eval st)
      | none => 0

mutual
private def maxArrTermVar : ArrTerm → Nat
  | .var _ => 0
  | .store base idx val => Nat.max (maxArrTermVar base) (Nat.max (maxArrExprVar idx) (maxArrExprVar val))
  | .swapTerm base i j => Nat.max (maxArrTermVar base) (Nat.max (maxArrExprVar i) (maxArrExprVar j))

private def maxArrExprVar : ArrExpr → Nat
  | .var id => id + 1
  | .const _ | .arrLen _ => 0
  | .select arr idx => Nat.max (maxArrTermVar arr) (maxArrExprVar idx)
  | .add a b | .sub a b | .min a b | .max a b => Nat.max (maxArrExprVar a) (maxArrExprVar b)
  | .mulConst _ e => maxArrExprVar e
end

private def maxArrPropVar : ArrProp → Nat
  | .tt | .ff | .perm _ _ => 0
  | .eq a b | .ne a b | .le a b | .lt a b => Nat.max (maxArrExprVar a) (maxArrExprVar b)
  | .not a => maxArrPropVar a
  | .and a b | .or a b | .imp a b => Nat.max (maxArrPropVar a) (maxArrPropVar b)
  | .forallRange k lo hi body => Nat.max (k + 1) (Nat.max (maxArrExprVar lo) (Nat.max (maxArrExprVar hi) (maxArrPropVar body)))

private theorem absExpr_eval (keys : List ArrAtomKey) (base : Nat) (st : ArrState)
    (e : ArrExpr) (hBase : maxArrExprVar e ≤ base)
    (hKeys : ∀ k ∈ exprKeys e, k ∈ keys) :
    (absExpr keys base e).eval (absEnv keys base st) = e.eval st := by
  cases e with
  | var id =>
    have hLt : id < base := by simp [maxArrExprVar] at hBase; omega
    simp [absExpr, LawExpr.eval, absEnv, hLt, ArrExpr.eval]
  | const n => rfl
  | arrLen arr =>
    have hMem : ArrAtomKey.len arr ∈ keys := hKeys _ (by simp [exprKeys])
    obtain ⟨hLt, hGet⟩ := indexOfKey_getElem keys (.len arr) hMem
    simp only [absExpr, LawExpr.eval, absEnv]
    have hNot : ¬ (base + indexOfKey keys (.len arr) < base) := by omega
    simp only [hNot, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem hLt, hGet]
    rfl
  | select arr idx =>
    have hMem : ArrAtomKey.sel arr idx ∈ keys := hKeys _ (by simp [exprKeys])
    obtain ⟨hLt, hGet⟩ := indexOfKey_getElem keys (.sel arr idx) hMem
    simp only [absExpr, LawExpr.eval, absEnv]
    have hNot : ¬ (base + indexOfKey keys (.sel arr idx) < base) := by omega
    simp only [hNot, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem hLt, hGet]
    rfl
  | add a b =>
    simp only [absExpr, LawExpr.eval, ArrExpr.eval]
    rw [absExpr_eval keys base st a (Nat.le_trans (Nat.le_max_left _ _) hBase) (fun k hk => hKeys k (by simp [exprKeys, hk])),
        absExpr_eval keys base st b (Nat.le_trans (Nat.le_max_right _ _) hBase) (fun k hk => hKeys k (by simp [exprKeys, hk]))]
  | sub a b =>
    simp only [absExpr, LawExpr.eval, ArrExpr.eval]
    rw [absExpr_eval keys base st a (Nat.le_trans (Nat.le_max_left _ _) hBase) (fun k hk => hKeys k (by simp [exprKeys, hk])),
        absExpr_eval keys base st b (Nat.le_trans (Nat.le_max_right _ _) hBase) (fun k hk => hKeys k (by simp [exprKeys, hk]))]
  | mulConst c e' =>
    simp only [absExpr, LawExpr.eval, ArrExpr.eval]
    rw [absExpr_eval keys base st e' (by simpa [maxArrExprVar] using hBase) (fun k hk => hKeys k (by simpa [exprKeys] using hk))]
  | min a b =>
    simp only [absExpr, LawExpr.eval, ArrExpr.eval]
    rw [absExpr_eval keys base st a (Nat.le_trans (Nat.le_max_left _ _) hBase) (fun k hk => hKeys k (by simp [exprKeys, hk])),
        absExpr_eval keys base st b (Nat.le_trans (Nat.le_max_right _ _) hBase) (fun k hk => hKeys k (by simp [exprKeys, hk]))]
  | max a b =>
    simp only [absExpr, LawExpr.eval, ArrExpr.eval]
    rw [absExpr_eval keys base st a (Nat.le_trans (Nat.le_max_left _ _) hBase) (fun k hk => hKeys k (by simp [exprKeys, hk])),
        absExpr_eval keys base st b (Nat.le_trans (Nat.le_max_right _ _) hBase) (fun k hk => hKeys k (by simp [exprKeys, hk]))]

private theorem absProp_holds (keys : List ArrAtomKey) (base : Nat) (st : ArrState)
    (p : ArrProp) (lp : LawProp) (hAbs : absProp keys base p = some lp)
    (hBase : maxArrPropVar p ≤ base)
    (hKeys : ∀ k ∈ propKeys p, k ∈ keys) :
    lp.Holds (absEnv keys base st) ↔ p.Holds st := by
  induction p generalizing lp with
  | tt => cases hAbs; simp [LawProp.Holds, ArrProp.Holds]
  | ff => cases hAbs; simp [LawProp.Holds, ArrProp.Holds]
  | eq a b =>
    cases hAbs
    simp only [maxArrPropVar, Nat.max_le] at hBase
    have ha := absExpr_eval keys base st a hBase.1 (fun k hk => hKeys k (by simp [propKeys, hk]))
    have hb := absExpr_eval keys base st b hBase.2 (fun k hk => hKeys k (by simp [propKeys, hk]))
    simp [LawProp.Holds, ArrProp.Holds, ha, hb]
  | ne a b =>
    cases hAbs
    simp only [maxArrPropVar, Nat.max_le] at hBase
    have ha := absExpr_eval keys base st a hBase.1 (fun k hk => hKeys k (by simp [propKeys, hk]))
    have hb := absExpr_eval keys base st b hBase.2 (fun k hk => hKeys k (by simp [propKeys, hk]))
    simp [LawProp.Holds, ArrProp.Holds, ha, hb]
  | le a b =>
    cases hAbs
    simp only [maxArrPropVar, Nat.max_le] at hBase
    have ha := absExpr_eval keys base st a hBase.1 (fun k hk => hKeys k (by simp [propKeys, hk]))
    have hb := absExpr_eval keys base st b hBase.2 (fun k hk => hKeys k (by simp [propKeys, hk]))
    simp [LawProp.Holds, ArrProp.Holds, ha, hb]
  | lt a b =>
    cases hAbs
    simp only [maxArrPropVar, Nat.max_le] at hBase
    have ha := absExpr_eval keys base st a hBase.1 (fun k hk => hKeys k (by simp [propKeys, hk]))
    have hb := absExpr_eval keys base st b hBase.2 (fun k hk => hKeys k (by simp [propKeys, hk]))
    simp [LawProp.Holds, ArrProp.Holds, ha, hb]
  | not a ih =>
    simp only [absProp, Option.map_eq_some_iff] at hAbs
    obtain ⟨la, hA, rfl⟩ := hAbs
    have ha := ih la hA hBase (fun k hk => hKeys k (by simpa [propKeys] using hk))
    simp [LawProp.Holds, ArrProp.Holds, ha]
  | and a b iha ihb =>
    simp only [absProp] at hAbs
    cases hA : absProp keys base a <;> cases hB : absProp keys base b <;> simp [hA, hB] at hAbs
    subst hAbs
    simp only [maxArrPropVar, Nat.max_le] at hBase
    have ha := iha _ hA hBase.1 (fun k hk => hKeys k (by simp [propKeys, hk]))
    have hb := ihb _ hB hBase.2 (fun k hk => hKeys k (by simp [propKeys, hk]))
    simp [LawProp.Holds, ArrProp.Holds, ha, hb]
  | or a b iha ihb =>
    simp only [absProp] at hAbs
    cases hA : absProp keys base a <;> cases hB : absProp keys base b <;> simp [hA, hB] at hAbs
    subst hAbs
    simp only [maxArrPropVar, Nat.max_le] at hBase
    have ha := iha _ hA hBase.1 (fun k hk => hKeys k (by simp [propKeys, hk]))
    have hb := ihb _ hB hBase.2 (fun k hk => hKeys k (by simp [propKeys, hk]))
    simp [LawProp.Holds, ArrProp.Holds, ha, hb]
  | imp a b iha ihb =>
    simp only [absProp] at hAbs
    cases hA : absProp keys base a <;> cases hB : absProp keys base b <;> simp [hA, hB] at hAbs
    subst hAbs
    simp only [maxArrPropVar, Nat.max_le] at hBase
    have ha := iha _ hA hBase.1 (fun k hk => hKeys k (by simp [propKeys, hk]))
    have hb := ihb _ hB hBase.2 (fun k hk => hKeys k (by simp [propKeys, hk]))
    simp [LawProp.Holds, ArrProp.Holds, ha, hb]
  | forallRange _ _ _ _ | perm _ _ => simp [absProp] at hAbs

private def maxListNat : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxListNat xs)

private theorem maxListNat_mem {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ maxListNat xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hT
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hT) (Nat.le_max_right _ _)

private def maxKeyVar : ArrAtomKey → Nat
  | .len _ => 0
  | .sel _ idx => maxArrExprVar idx

private def congruenceHyps (keys : List ArrAtomKey) (base : Nat) : List LawProp :=
  keys.flatMap fun k1 =>
    keys.filterMap fun k2 =>
      match k1, k2 with
      | .sel a1 i1, .sel a2 i2 =>
        if a1 == a2 && i1 != i2 &&
           (exprKeys i1).all (keys.contains ·) &&
           (exprKeys i2).all (keys.contains ·) then
          some (.imp (.eq (absExpr keys base i1) (absExpr keys base i2))
                     (.eq (.var (base + indexOfKey keys k1)) (.var (base + indexOfKey keys k2))))
        else none
      | _, _ => none

private theorem congruenceHyps_holds (keys : List ArrAtomKey) (base : Nat) (st : ArrState)
    (hBase : ∀ k ∈ keys, maxKeyVar k ≤ base) :
    ∀ h ∈ congruenceHyps keys base, h.Holds (absEnv keys base st) := by
  intro h hh
  simp only [congruenceHyps, List.mem_flatMap, List.mem_filterMap] at hh
  obtain ⟨k1, hk1, k2, hk2, hSome⟩ := hh
  cases k1 with
  | len _ => simp at hSome
  | sel a1 i1 =>
    cases k2 with
    | len _ => simp at hSome
    | sel a2 i2 =>
      simp only at hSome
      split at hSome
      · next hCond =>
        cases hSome
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hCond
        obtain ⟨⟨⟨hEqArr, _⟩, hK1⟩, hK2⟩ := hCond
        have hEqArr' : a1 = a2 := beq_iff_eq.mp hEqArr
        subst hEqArr'
        intro hIdxEq
        have hi1 := absExpr_eval keys base st i1 (hBase _ hk1) hK1
        have hi2 := absExpr_eval keys base st i2 (hBase _ hk2) hK2
        have hIdxEval : i1.eval st = i2.eval st := by rw [← hi1, ← hi2]; exact hIdxEq
        obtain ⟨hLt1, hGet1⟩ := indexOfKey_getElem keys (.sel a1 i1) hk1
        obtain ⟨hLt2, hGet2⟩ := indexOfKey_getElem keys (.sel a1 i2) hk2
        simp only [LawProp.Holds, LawExpr.eval, absEnv]
        have hN1 : ¬ (base + indexOfKey keys (.sel a1 i1) < base) := by omega
        have hN2 : ¬ (base + indexOfKey keys (.sel a1 i2) < base) := by omega
        simp only [hN1, hN2, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [List.getElem?_eq_getElem hLt1, hGet1, List.getElem?_eq_getElem hLt2, hGet2]
        simp [hIdxEval]
      · simp at hSome

def flattenArrProp : ArrProp → List ArrProp
  | .and a b => flattenArrProp a ++ flattenArrProp b
  | .not (.or a b) => [.not a, .not b]
  | .not (.and a b) => [.or (.not a) (.not b)]
  | p => [p]

theorem flattenArrProp_holds (p : ArrProp) (st : ArrState) (hp : p.Holds st) :
    ∀ f ∈ flattenArrProp p, f.Holds st := by
  cases p with
  | and a b =>
    intro f hf
    simp only [flattenArrProp, List.mem_append] at hf
    rcases hf with hA | hB
    · exact flattenArrProp_holds a st hp.1 f hA
    · exact flattenArrProp_holds b st hp.2 f hB
  | not sub =>
    cases sub with
    | or a b =>
      intro f hf
      simp only [flattenArrProp, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · exact fun ha => hp (Or.inl ha)
      · exact fun hb => hp (Or.inr hb)
    | and a b =>
      intro f hf
      simp only [flattenArrProp, List.mem_singleton] at hf
      subst hf
      by_cases ha : a.Holds st
      · exact Or.inr (fun hb => hp ⟨ha, hb⟩)
      · exact Or.inl ha
    | _ =>
      intro f hf
      simp only [flattenArrProp, List.mem_singleton] at hf
      subst hf
      exact hp
  | _ =>
    intro f hf
    simp only [flattenArrProp, List.mem_singleton] at hf
    subst hf
    exact hp

def flattenArrFacts (facts : List ArrProp) : List ArrProp :=
  facts.flatMap flattenArrProp

theorem flattenArrFacts_holds (facts : List ArrProp) (st : ArrState)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ flattenArrFacts facts, f.Holds st := by
  intro f hf
  obtain ⟨p, hp, hfp⟩ := List.mem_flatMap.mp hf
  exact flattenArrProp_holds p st (hValid p hp) f hfp

private def subDerivedFacts : LawProp → List LawProp
  | .lt a (.sub b c) => [.lt (.add a c) b, .lt a b, .le c b]
  | .lt a b => [.lt (.sub b (.const 1)) b, .le a (.sub b (.const 1)), .eq (.add (.sub b (.const 1)) (.const 1)) b, .lt (.sub (.sub b (.const 1)) a) (.sub b a), .lt (.sub b a) (.sub (.add b (.const 1)) a)]
  | .le a b => [.lt (.sub b a) (.sub (.add b (.const 1)) a)]
  | _ => []

private theorem subDerivedFacts_sound (p : LawProp) (env : Env) (hp : p.Holds env) :
    ∀ q ∈ subDerivedFacts p, q.Holds env := by
  intro q hq
  cases p with
  | lt a b =>
    cases b with
    | sub b1 c1 =>
      simp only [subDerivedFacts, List.mem_cons, List.mem_nil_iff, or_false] at hq
      dsimp [LawProp.Holds, LawExpr.eval] at hp
      rcases hq with rfl | rfl | rfl <;> dsimp [LawProp.Holds, LawExpr.eval] <;> omega
    | _ =>
      simp only [subDerivedFacts, List.mem_cons, List.mem_nil_iff, or_false] at hq
      dsimp [LawProp.Holds, LawExpr.eval] at hp
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp [LawProp.Holds, LawExpr.eval] <;> omega
  | le a b =>
    simp only [subDerivedFacts, List.mem_singleton] at hq
    subst hq
    dsimp [LawProp.Holds, LawExpr.eval] at hp ⊢
    omega
  | _ => simp [subDerivedFacts] at hq

private def transDerivedFacts (flat : List LawProp) : LawProp → List LawProp
  | .lt a b => flat.filterMap fun f => match f with
    | .le b' c => if b == b' then some (.lt a c) else none
    | .lt b' c => if b == b' then some (.lt a c) else none
    | _ => none
  | .le a b => flat.filterMap fun f => match f with
    | .lt b' c => if b == b' then some (.lt a c) else none
    | .le b' c => if b == b' then some (.le a c) else none
    | _ => none
  | _ => []

private theorem transDerivedFacts_sound (flat : List LawProp) (p : LawProp) (env : Env)
    (hFlat : ∀ f ∈ flat, f.Holds env) (hp : p.Holds env) :
    ∀ q ∈ transDerivedFacts flat p, q.Holds env := by
  intro q hq
  cases p with
  | lt a b =>
    simp only [transDerivedFacts, List.mem_filterMap] at hq
    obtain ⟨f, hf, hSome⟩ := hq
    have hF := hFlat f hf
    cases f with
    | le b' c | lt b' c =>
      dsimp only at hSome
      split at hSome
      · next hEq =>
        cases hSome
        have hBeq := beq_iff_eq.mp hEq
        subst hBeq
        dsimp [LawProp.Holds] at hp hF ⊢
        omega
      · cases hSome
    | _ => simp at hSome
  | le a b =>
    simp only [transDerivedFacts, List.mem_filterMap] at hq
    obtain ⟨f, hf, hSome⟩ := hq
    have hF := hFlat f hf
    cases f with
    | lt b' c | le b' c =>
      dsimp only at hSome
      split at hSome
      · next hEq =>
        cases hSome
        have hBeq := beq_iff_eq.mp hEq
        subst hBeq
        dsimp [LawProp.Holds] at hp hF ⊢
        omega
      · cases hSome
    | _ => simp at hSome
  | _ => simp [transDerivedFacts] at hq

private def enrichLawFactsStep (hyps : List LawProp) : List LawProp :=
  let flat := hyps ++ hyps.map (PointLaws.rewriteAll hyps)
  let d1 := flat ++ flat.flatMap subDerivedFacts
  (d1 ++ d1.flatMap (transDerivedFacts d1)).eraseDups

private theorem enrichLawFactsStep_sound (hyps : List LawProp) (env : Env)
    (hValid : ∀ f ∈ hyps, f.Holds env) :
    ∀ f ∈ enrichLawFactsStep hyps, f.Holds env := by
  intro f hf
  simp only [enrichLawFactsStep, List.mem_eraseDups] at hf
  have hFlat : ∀ g ∈ hyps ++ hyps.map (PointLaws.rewriteAll hyps), g.Holds env := by
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hValid g h1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
      exact (PointLaws.rewriteAll_iff hyps q env hValid).mpr (hValid q hq)
  have hD1 : ∀ g ∈ (hyps ++ hyps.map (PointLaws.rewriteAll hyps)) ++
      (hyps ++ hyps.map (PointLaws.rewriteAll hyps)).flatMap subDerivedFacts, g.Holds env := by
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hFlat g h1
    · obtain ⟨q, hq, hqg⟩ := List.mem_flatMap.mp h2
      exact subDerivedFacts_sound q env (hFlat q hq) g hqg
  rcases List.mem_append.mp hf with h1 | h2
  · exact hD1 f h1
  · obtain ⟨q, hq, hqf⟩ := List.mem_flatMap.mp h2
    exact transDerivedFacts_sound _ q env hD1 (hD1 q hq) f hqf

def proveArrScalar (facts : List ArrProp) (goal : ArrProp) : Bool :=
  let flat := flattenArrFacts facts
  let keys := (flat.flatMap propKeys ++ propKeys goal).eraseDups
  let base := maxListNat (maxArrPropVar goal :: flat.map maxArrPropVar ++ keys.map maxKeyVar)
  match absProp keys base goal with
  | none => false
  | some lGoal =>
    let lFacts0 := flat.filterMap (absProp keys base) ++ congruenceHyps keys base
    let lFacts := enrichLawFactsStep lFacts0
    provePoint lFacts lGoal || provePoint (.not lGoal :: lFacts) .ff

theorem proveArrScalar_sound (facts : List ArrProp) (goal : ArrProp) (st : ArrState)
    (hPrv : proveArrScalar facts goal = true)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    goal.Holds st := by
  unfold proveArrScalar at hPrv
  dsimp only at hPrv
  split at hPrv
  · simp at hPrv
  · next lGoal hG =>
    let flat := flattenArrFacts facts
    let keys := (flat.flatMap propKeys ++ propKeys goal).eraseDups
    let base := maxListNat (maxArrPropVar goal :: flat.map maxArrPropVar ++ keys.map maxKeyVar)
    have hFlatValid : ∀ f ∈ flat, f.Holds st := flattenArrFacts_holds facts st hValid
    have hGoalBase : maxArrPropVar goal ≤ base :=
      maxListNat_mem List.mem_cons_self
    have hGoalKeys : ∀ k ∈ propKeys goal, k ∈ keys := by
      intro k hk
      exact List.mem_eraseDups.mpr (List.mem_append_right _ hk)
    have hFacts0Hold : ∀ lf ∈ flat.filterMap (absProp keys base) ++ congruenceHyps keys base,
        lf.Holds (absEnv keys base st) := by
      intro lf hlf
      rcases List.mem_append.mp hlf with h1 | h2
      · obtain ⟨f, hf, hAbsF⟩ := List.mem_filterMap.mp h1
        have hFB : maxArrPropVar f ≤ base :=
          maxListNat_mem (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hf)))
        have hFK : ∀ k ∈ propKeys f, k ∈ keys := by
          intro k hk
          exact List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, hk⟩))
        exact (absProp_holds keys base st f lf hAbsF hFB hFK).mpr (hFlatValid f hf)
      · exact congruenceHyps_holds keys base st
          (fun k hk => maxListNat_mem (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hk))))
          lf h2
    have hLFacts : ∀ lf ∈ enrichLawFactsStep (flat.filterMap (absProp keys base) ++ congruenceHyps keys base),
        lf.Holds (absEnv keys base st) :=
      enrichLawFactsStep_sound _ (absEnv keys base st) hFacts0Hold
    apply (absProp_holds keys base st goal lGoal hG hGoalBase hGoalKeys).mp
    simp only [Bool.or_eq_true] at hPrv
    rcases hPrv with h1 | h2
    · exact provePoint_sound _ lGoal (absEnv keys base st) h1 hLFacts
    · by_cases hG' : lGoal.Holds (absEnv keys base st)
      · exact hG'
      · exact False.elim (provePoint_sound _ .ff (absEnv keys base st) h2 (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hT
          · exact hG'
          · exact hLFacts f hT))

/-! ### McCarthy Select/Store Simplification -/

private def simplifySelectExpr (facts : List ArrProp) : ArrTerm → ArrExpr → ArrExpr
  | .var a, j => .select (.var a) j
  | .store base i v, j =>
    if proveArrScalar facts (.eq i j) then v
    else if proveArrScalar facts (.ne i j) then simplifySelectExpr facts base j
    else .select (.store base i v) j
  | .swapTerm base i j, k =>
    if proveArrScalar facts (.eq k i) then simplifySelectExpr facts base j
    else if proveArrScalar facts (.eq k j) then simplifySelectExpr facts base i
    else if proveArrScalar facts (.and (.ne k i) (.ne k j)) then simplifySelectExpr facts base k
    else .select (.swapTerm base i j) k

private theorem simplifySelectExpr_eval (facts : List ArrProp) (t : ArrTerm) (j : ArrExpr)
    (st : ArrState) (hValid : ∀ f ∈ facts, f.Holds st) :
    (simplifySelectExpr facts t j).eval st = (t.eval st).data (j.eval st) := by
  cases t with
  | var a => rfl
  | store base i v =>
    simp only [simplifySelectExpr]
    split
    · next hEq =>
      have hEval : i.eval st = j.eval st := proveArrScalar_sound facts (.eq i j) st hEq hValid
      simp [ArrTerm.eval, ArrVal.write, hEval]
    · split
      · next hNe =>
        have hEval : i.eval st ≠ j.eval st := proveArrScalar_sound facts (.ne i j) st hNe hValid
        simp [ArrTerm.eval, ArrVal.write, Ne.symm hEval, simplifySelectExpr_eval facts base j st hValid]
      · rfl
  | swapTerm base i j' =>
    simp only [simplifySelectExpr]
    split
    · next hEqI =>
      have hEval : j.eval st = i.eval st := proveArrScalar_sound facts (.eq j i) st hEqI hValid
      simp [ArrTerm.eval, ArrVal.swap, hEval, simplifySelectExpr_eval facts base j' st hValid]
    · split
      · next hEqJ =>
        have hEval : j.eval st = j'.eval st := proveArrScalar_sound facts (.eq j j') st hEqJ hValid
        rw [simplifySelectExpr_eval facts base i st hValid]
        by_cases hIJ : j'.eval st = i.eval st
        · simp [ArrTerm.eval, ArrVal.swap, hEval, hIJ]
        · simp [ArrTerm.eval, ArrVal.swap, hEval, hIJ]
      · split
        · next hNe =>
          have hEval := proveArrScalar_sound facts (.and (.ne j i) (.ne j j')) st hNe hValid
          have h1 : j.eval st ≠ i.eval st := hEval.1
          have h2 : j.eval st ≠ j'.eval st := hEval.2
          simp [ArrTerm.eval, ArrVal.swap, h1, h2, simplifySelectExpr_eval facts base j st hValid]
        · rfl

mutual
def simplifyArrExpr (facts : List ArrProp) : ArrExpr → ArrExpr
  | .select arr idx => simplifySelectExpr facts arr (simplifyArrExpr facts idx)
  | .add a b => .add (simplifyArrExpr facts a) (simplifyArrExpr facts b)
  | .sub a b => .sub (simplifyArrExpr facts a) (simplifyArrExpr facts b)
  | .mulConst c e => .mulConst c (simplifyArrExpr facts e)
  | .min a b => .min (simplifyArrExpr facts a) (simplifyArrExpr facts b)
  | .max a b => .max (simplifyArrExpr facts a) (simplifyArrExpr facts b)
  | e => e
end

private theorem simplifyArrExpr_eval (facts : List ArrProp) (e : ArrExpr) (st : ArrState)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    (simplifyArrExpr facts e).eval st = e.eval st := by
  cases e with
  | var _ | const _ | arrLen _ => rfl
  | select arr idx =>
    simp only [simplifyArrExpr, ArrExpr.eval]
    rw [simplifySelectExpr_eval facts arr _ st hValid, simplifyArrExpr_eval facts idx st hValid]
  | add a b =>
    simp only [simplifyArrExpr, ArrExpr.eval]
    rw [simplifyArrExpr_eval facts a st hValid, simplifyArrExpr_eval facts b st hValid]
  | sub a b =>
    simp only [simplifyArrExpr, ArrExpr.eval]
    rw [simplifyArrExpr_eval facts a st hValid, simplifyArrExpr_eval facts b st hValid]
  | mulConst c e' =>
    simp only [simplifyArrExpr, ArrExpr.eval]
    rw [simplifyArrExpr_eval facts e' st hValid]
  | min a b =>
    simp only [simplifyArrExpr, ArrExpr.eval]
    rw [simplifyArrExpr_eval facts a st hValid, simplifyArrExpr_eval facts b st hValid]
  | max a b =>
    simp only [simplifyArrExpr, ArrExpr.eval]
    rw [simplifyArrExpr_eval facts a st hValid, simplifyArrExpr_eval facts b st hValid]

def simplifyArrProp (facts : List ArrProp) : ArrProp → ArrProp
  | .eq a b => .eq (simplifyArrExpr facts a) (simplifyArrExpr facts b)
  | .ne a b => .ne (simplifyArrExpr facts a) (simplifyArrExpr facts b)
  | .le a b => .le (simplifyArrExpr facts a) (simplifyArrExpr facts b)
  | .lt a b => .lt (simplifyArrExpr facts a) (simplifyArrExpr facts b)
  | .not a => .not (simplifyArrProp facts a)
  | .and a b => .and (simplifyArrProp facts a) (simplifyArrProp facts b)
  | .or a b => .or (simplifyArrProp facts a) (simplifyArrProp facts b)
  | .imp a b => .imp (simplifyArrProp facts a) (simplifyArrProp facts b)
  | p => p

theorem simplifyArrProp_holds (facts : List ArrProp) (p : ArrProp) (st : ArrState)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    (simplifyArrProp facts p).Holds st ↔ p.Holds st := by
  induction p with
  | tt | ff | forallRange _ _ _ _ | perm _ _ => rfl
  | eq a b | ne a b | le a b | lt a b =>
    simp only [simplifyArrProp, ArrProp.Holds, simplifyArrExpr_eval facts _ st hValid]
  | not a ih => simp only [simplifyArrProp, ArrProp.Holds, ih]
  | and a b iha ihb => simp only [simplifyArrProp, ArrProp.Holds, iha, ihb]
  | or a b iha ihb => simp only [simplifyArrProp, ArrProp.Holds, iha, ihb]
  | imp a b iha ihb => simp only [simplifyArrProp, ArrProp.Holds, iha, ihb]

/-! ### Variable Substitution, Quantifier Instantiation, and Range Proving -/

mutual
def substArrTermVar (k : Nat) (rep : ArrExpr) : ArrTerm → ArrTerm
  | .var a => .var a
  | .store base idx val => .store (substArrTermVar k rep base) (substArrExprVar k rep idx) (substArrExprVar k rep val)
  | .swapTerm base i j => .swapTerm (substArrTermVar k rep base) (substArrExprVar k rep i) (substArrExprVar k rep j)

def substArrExprVar (k : Nat) (rep : ArrExpr) : ArrExpr → ArrExpr
  | .var id => if id == k then rep else .var id
  | .const n => .const n
  | .arrLen a => .arrLen a
  | .select arr idx => .select (substArrTermVar k rep arr) (substArrExprVar k rep idx)
  | .add a b => .add (substArrExprVar k rep a) (substArrExprVar k rep b)
  | .sub a b => .sub (substArrExprVar k rep a) (substArrExprVar k rep b)
  | .mulConst c e => .mulConst c (substArrExprVar k rep e)
  | .min a b => .min (substArrExprVar k rep a) (substArrExprVar k rep b)
  | .max a b => .max (substArrExprVar k rep a) (substArrExprVar k rep b)
end

private theorem substArrTermVar_eval (k : Nat) (rep : ArrExpr) (t : ArrTerm) (env : Env) (aenv : ArrEnv) :
    (substArrTermVar k rep t).eval (env, aenv) =
      t.eval (fun id => if id = k then rep.eval (env, aenv) else env id, aenv) := by
  cases t with
  | var _ => rfl
  | store base idx val =>
    simp only [substArrTermVar, ArrTerm.eval]
    rw [substArrTermVar_eval k rep base env aenv,
        substArrExprVar_eval k rep idx env aenv,
        substArrExprVar_eval k rep val env aenv]
  | swapTerm base i j =>
    simp only [substArrTermVar, ArrTerm.eval]
    rw [substArrTermVar_eval k rep base env aenv,
        substArrExprVar_eval k rep i env aenv,
        substArrExprVar_eval k rep j env aenv]
where
  substArrExprVar_eval (k : Nat) (rep : ArrExpr) (e : ArrExpr) (env : Env) (aenv : ArrEnv) :
      (substArrExprVar k rep e).eval (env, aenv) =
        e.eval (fun id => if id = k then rep.eval (env, aenv) else env id, aenv) := by
    cases e with
    | var id =>
      simp only [substArrExprVar]
      by_cases h : id = k
      · subst h; simp [ArrExpr.eval]
      · simp [beq_false_of_ne h, h, ArrExpr.eval]
    | const _ | arrLen _ => rfl
    | select arr idx =>
      simp only [substArrExprVar, ArrExpr.eval]
      rw [substArrTermVar_eval k rep arr env aenv, substArrExprVar_eval k rep idx env aenv]
    | add a b =>
      simp only [substArrExprVar, ArrExpr.eval]
      rw [substArrExprVar_eval k rep a env aenv, substArrExprVar_eval k rep b env aenv]
    | sub a b =>
      simp only [substArrExprVar, ArrExpr.eval]
      rw [substArrExprVar_eval k rep a env aenv, substArrExprVar_eval k rep b env aenv]
    | mulConst c e' =>
      simp only [substArrExprVar, ArrExpr.eval]
      rw [substArrExprVar_eval k rep e' env aenv]
    | min a b =>
      simp only [substArrExprVar, ArrExpr.eval]
      rw [substArrExprVar_eval k rep a env aenv, substArrExprVar_eval k rep b env aenv]
    | max a b =>
      simp only [substArrExprVar, ArrExpr.eval]
      rw [substArrExprVar_eval k rep a env aenv, substArrExprVar_eval k rep b env aenv]

def substArrPropVar (k : Nat) (rep : ArrExpr) : ArrProp → ArrProp
  | .tt => .tt
  | .ff => .ff
  | .eq a b => .eq (substArrExprVar k rep a) (substArrExprVar k rep b)
  | .ne a b => .ne (substArrExprVar k rep a) (substArrExprVar k rep b)
  | .le a b => .le (substArrExprVar k rep a) (substArrExprVar k rep b)
  | .lt a b => .lt (substArrExprVar k rep a) (substArrExprVar k rep b)
  | .not a => .not (substArrPropVar k rep a)
  | .and a b => .and (substArrPropVar k rep a) (substArrPropVar k rep b)
  | .or a b => .or (substArrPropVar k rep a) (substArrPropVar k rep b)
  | .imp a b => .imp (substArrPropVar k rep a) (substArrPropVar k rep b)
  | .forallRange k' lo hi body =>
    if k' == k then .forallRange k' (substArrExprVar k rep lo) (substArrExprVar k rep hi) body
    else .forallRange k' (substArrExprVar k rep lo) (substArrExprVar k rep hi) (substArrPropVar k rep body)
  | .perm a b => .perm a b

def ArrProp.quantifierFree : ArrProp → Bool
  | .tt | .ff | .eq _ _ | .ne _ _ | .le _ _ | .lt _ _ | .perm _ _ => true
  | .not a => a.quantifierFree
  | .and a b | .or a b | .imp a b => a.quantifierFree && b.quantifierFree
  | .forallRange _ _ _ _ => false

theorem substArrPropVar_holds (k : Nat) (rep : ArrExpr) (p : ArrProp) (env : Env) (aenv : ArrEnv)
    (hQF : p.quantifierFree = true) :
    (substArrPropVar k rep p).Holds (env, aenv) ↔
      p.Holds (fun id => if id = k then rep.eval (env, aenv) else env id, aenv) := by
  induction p with
  | tt | ff | perm _ _ => rfl
  | eq a b | ne a b | le a b | lt a b =>
    simp only [substArrPropVar, ArrProp.Holds, substArrTermVar_eval.substArrExprVar_eval]
  | not a ih =>
    simp only [ArrProp.quantifierFree] at hQF
    simp only [substArrPropVar, ArrProp.Holds, ih hQF]
  | and a b iha ihb =>
    simp only [ArrProp.quantifierFree, Bool.and_eq_true] at hQF
    simp only [substArrPropVar, ArrProp.Holds, iha hQF.1, ihb hQF.2]
  | or a b iha ihb =>
    simp only [ArrProp.quantifierFree, Bool.and_eq_true] at hQF
    simp only [substArrPropVar, ArrProp.Holds, iha hQF.1, ihb hQF.2]
  | imp a b iha ihb =>
    simp only [ArrProp.quantifierFree, Bool.and_eq_true] at hQF
    simp only [substArrPropVar, ArrProp.Holds, iha hQF.1, ihb hQF.2]
  | forallRange _ _ _ _ => simp [ArrProp.quantifierFree] at hQF

/-! ### Quantifier Instantiation, Range Proving, and Permutation Closure -/

private def exprCandidates : ArrExpr → List ArrExpr
  | .select _ idx => [idx]
  | .add a b | .sub a b | .min a b | .max a b => exprCandidates a ++ exprCandidates b
  | .mulConst _ e => exprCandidates e
  | _ => []

private def propCandidates : ArrProp → List ArrExpr
  | .eq a b | .ne a b | .le a b | .lt a b => [a, b] ++ exprCandidates a ++ exprCandidates b
  | .not a => propCandidates a
  | .and a b | .or a b | .imp a b => propCandidates a ++ propCandidates b
  | .forallRange _ lo hi _ => [.const 0, lo, .sub hi (.const 1)]
  | _ => []

def instantiateForalls (facts : List ArrProp) (goal : ArrProp) : List ArrProp :=
  let cands := (.const 0 :: facts.flatMap propCandidates ++ propCandidates goal).eraseDups
  let insts := facts.flatMap fun f =>
    match f with
    | .forallRange k lo hi body =>
      if body.quantifierFree then
        cands.filterMap fun e =>
          if proveArrScalar facts (.and (.le lo e) (.lt e hi)) then
            some (substArrPropVar k e body)
          else none
      else []
    | _ => []
  facts ++ insts

theorem instantiateForalls_sound (facts : List ArrProp) (goal : ArrProp) (st : ArrState)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ instantiateForalls facts goal, f.Holds st := by
  intro f hf
  unfold instantiateForalls at hf
  rcases List.mem_append.mp hf with hOrig | hInst
  · exact hValid f hOrig
  · simp only [List.mem_flatMap] at hInst
    obtain ⟨q, hq, hMem⟩ := hInst
    cases q with
    | forallRange k lo hi body =>
      simp only at hMem
      split at hMem
      · next hQF =>
        simp only [List.mem_filterMap] at hMem
        obtain ⟨e, _, hSome⟩ := hMem
        split at hSome
        · next hBounds =>
          cases hSome
          have hB := proveArrScalar_sound facts (.and (.le lo e) (.lt e hi)) st hBounds hValid
          have hQ := hValid _ hq (e.eval st) hB.1 hB.2
          exact (substArrPropVar_holds k e body st.1 st.2 hQF).mpr hQ
        · simp at hSome
      · simp at hMem
    | _ => simp at hMem

mutual
def ArrTerm.avoidsVar (v : Nat) : ArrTerm → Bool
  | .var _ => true
  | .store base idx val => base.avoidsVar v && idx.avoidsVar v && val.avoidsVar v
  | .swapTerm base i j => base.avoidsVar v && i.avoidsVar v && j.avoidsVar v

def ArrExpr.avoidsVar (v : Nat) : ArrExpr → Bool
  | .var id => id != v
  | .const _ | .arrLen _ => true
  | .select arr idx => arr.avoidsVar v && idx.avoidsVar v
  | .add a b | .sub a b | .min a b | .max a b => a.avoidsVar v && b.avoidsVar v
  | .mulConst _ e => e.avoidsVar v
end

def ArrProp.avoidsVar (v : Nat) : ArrProp → Bool
  | .tt | .ff | .perm _ _ => true
  | .eq a b | .ne a b | .le a b | .lt a b => a.avoidsVar v && b.avoidsVar v
  | .not a => a.avoidsVar v
  | .and a b | .or a b | .imp a b => a.avoidsVar v && b.avoidsVar v
  | .forallRange k lo hi body => lo.avoidsVar v && hi.avoidsVar v && (k == v || body.avoidsVar v)

private theorem ArrTerm.eval_congr_var {v : Nat} {t : ArrTerm} (hAv : t.avoidsVar v = true)
    {env1 env2 : Env} {aenv : ArrEnv} (hEq : ∀ k, k ≠ v → env1 k = env2 k) :
    t.eval (env1, aenv) = t.eval (env2, aenv) := by
  cases t with
  | var _ => rfl
  | store base idx val =>
    simp only [ArrTerm.avoidsVar, Bool.and_eq_true] at hAv
    simp only [ArrTerm.eval]
    rw [ArrTerm.eval_congr_var hAv.1.1 hEq, eval_congr_var_expr hAv.1.2 hEq, eval_congr_var_expr hAv.2 hEq]
  | swapTerm base i j =>
    simp only [ArrTerm.avoidsVar, Bool.and_eq_true] at hAv
    simp only [ArrTerm.eval]
    rw [ArrTerm.eval_congr_var hAv.1.1 hEq, eval_congr_var_expr hAv.1.2 hEq, eval_congr_var_expr hAv.2 hEq]
where
  eval_congr_var_expr {v : Nat} {e : ArrExpr} (hAv : e.avoidsVar v = true)
      {env1 env2 : Env} {aenv : ArrEnv} (hEq : ∀ k, k ≠ v → env1 k = env2 k) :
      e.eval (env1, aenv) = e.eval (env2, aenv) := by
    cases e with
    | var id =>
      simp only [ArrExpr.avoidsVar, bne_iff_ne] at hAv
      exact hEq id hAv
    | const _ | arrLen _ => rfl
    | select arr idx =>
      simp only [ArrExpr.avoidsVar, Bool.and_eq_true] at hAv
      simp only [ArrExpr.eval]
      rw [ArrTerm.eval_congr_var hAv.1 hEq, eval_congr_var_expr hAv.2 hEq]
    | add a b | sub a b | min a b | max a b =>
      simp only [ArrExpr.avoidsVar, Bool.and_eq_true] at hAv
      simp only [ArrExpr.eval]
      rw [eval_congr_var_expr hAv.1 hEq, eval_congr_var_expr hAv.2 hEq]
    | mulConst _ e' =>
      simp only [ArrExpr.avoidsVar] at hAv
      simp only [ArrExpr.eval]
      rw [eval_congr_var_expr hAv hEq]

theorem ArrProp.holds_congr_var {v : Nat} {p : ArrProp} (hAv : p.avoidsVar v = true)
    {env1 env2 : Env} {aenv : ArrEnv} (hEq : ∀ k, k ≠ v → env1 k = env2 k) :
    p.Holds (env1, aenv) ↔ p.Holds (env2, aenv) := by
  induction p generalizing env1 env2 with
  | tt | ff | perm _ _ => rfl
  | eq a b | ne a b | le a b | lt a b =>
    simp only [ArrProp.avoidsVar, Bool.and_eq_true] at hAv
    simp only [ArrProp.Holds, ArrTerm.eval_congr_var.eval_congr_var_expr hAv.1 hEq,
      ArrTerm.eval_congr_var.eval_congr_var_expr hAv.2 hEq]
  | not a ih => exact not_congr (ih hAv hEq)
  | and a b iha ihb =>
    simp only [ArrProp.avoidsVar, Bool.and_eq_true] at hAv
    exact and_congr (iha hAv.1 hEq) (ihb hAv.2 hEq)
  | or a b iha ihb =>
    simp only [ArrProp.avoidsVar, Bool.and_eq_true] at hAv
    exact or_congr (iha hAv.1 hEq) (ihb hAv.2 hEq)
  | imp a b iha ihb =>
    simp only [ArrProp.avoidsVar, Bool.and_eq_true] at hAv
    exact imp_congr (iha hAv.1 hEq) (ihb hAv.2 hEq)
  | forallRange k lo hi body ih =>
    simp only [ArrProp.avoidsVar, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hAv
    have hLo := ArrTerm.eval_congr_var.eval_congr_var_expr (aenv := aenv) hAv.1.1 hEq
    have hHi := ArrTerm.eval_congr_var.eval_congr_var_expr (aenv := aenv) hAv.1.2 hEq
    constructor
    · intro h idx hL hH
      rw [← hLo] at hL; rw [← hHi] at hH
      have hB := h idx hL hH
      rcases hAv.2 with rfl | hBody
      · have hEnv : (fun id' => if id' = k then idx else env1 id') =
                    (fun id' => if id' = k then idx else env2 id') := by
          funext id'; split; rfl; exact hEq id' (by assumption)
        rw [← hEnv]; exact hB
      · exact (ih hBody (fun id' hNe => by
          by_cases hk : id' = k <;> simp [hk, hEq id' hNe])).mp hB
    · intro h idx hL hH
      rw [hLo] at hL; rw [hHi] at hH
      have hB := h idx hL hH
      rcases hAv.2 with rfl | hBody
      · have hEnv : (fun id' => if id' = k then idx else env1 id') =
                    (fun id' => if id' = k then idx else env2 id') := by
          funext id'; split; rfl; exact hEq id' (by assumption)
        rw [hEnv]; exact hB
      · exact (ih hBody (fun id' hNe => by
          by_cases hk : id' = k <;> simp [hk, hEq id' hNe])).mpr hB

private def bodyMatches (k1 : Nat) (b1 : ArrProp) (k2 : Nat) (b2 : ArrProp) : Bool :=
  b1.quantifierFree && b2.quantifierFree &&
    ((k1 == k2 && b1 == b2) || (b1.avoidsVar k2 && substArrPropVar k1 (.var k2) b1 == b2))

def proveForallRange (facts : List ArrProp) (k : Nat) (lo hi : ArrExpr) (body : ArrProp) : Bool :=
  if proveArrScalar facts (.le hi lo) then true
  else if facts.any (fun f =>
    match f with
    | .forallRange k' lo' hi' body' =>
      bodyMatches k' body' k body &&
      proveArrScalar facts (.and (.le lo' lo) (.le hi hi'))
    | _ => false) then true
  else if facts.any (fun f =>
    match f with
    | .forallRange k' lo' mid body' =>
      bodyMatches k' body' k body &&
      proveArrScalar facts (.and (.le lo' lo) (.le hi (.add mid (.const 1)))) &&
      proveArrScalar facts (substArrPropVar k mid body)
    | _ => false) then true
  else if facts.any (fun f =>
    match f with
    | .forallRange k' lo' hi' body' =>
      bodyMatches k' body' k body &&
      proveArrScalar facts (.and (.le lo' (.add lo (.const 1))) (.le hi hi')) &&
      proveArrScalar facts (substArrPropVar k lo body)
    | _ => false) then true
  else false

private theorem bodyMatches_holds {k1 : Nat} {b1 : ArrProp} {k2 : Nat} {b2 : ArrProp}
    (hMatch : bodyMatches k1 b1 k2 b2 = true) :
    b1.quantifierFree = true ∧ b2.quantifierFree = true ∧
    (∀ (env : Env) (aenv : ArrEnv) (idx : Nat),
      b1.Holds (fun id => if id = k1 then idx else env id, aenv) →
      b2.Holds (fun id => if id = k2 then idx else env id, aenv)) := by
  simp only [bodyMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hMatch
  refine ⟨hMatch.1.1, hMatch.1.2, fun env aenv idx h1 => ?_⟩
  rcases hMatch.2 with ⟨rfl, rfl⟩ | ⟨hAv, rfl⟩
  · exact h1
  · rw [substArrPropVar_holds k1 (.var k2) b1 _ aenv hMatch.1.1]
    simp only [ArrExpr.eval, ↓reduceIte]
    exact (ArrProp.holds_congr_var hAv (fun id hNe => by
      by_cases hk : id = k1 <;> simp [hk, hNe])).mp h1

theorem proveForallRange_sound (facts : List ArrProp) (k : Nat) (lo hi : ArrExpr) (body : ArrProp)
    (st : ArrState) (hPrv : proveForallRange facts k lo hi body = true)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    (ArrProp.forallRange k lo hi body).Holds st := by
  rcases st with ⟨env, aenv⟩
  unfold proveForallRange at hPrv
  split at hPrv
  · next hEmpty =>
    have hLe := proveArrScalar_sound facts (.le hi lo) (env, aenv) hEmpty hValid
    intro idx hLo hHi
    simp only [ArrProp.Holds] at hLe
    omega
  · split at hPrv
    · next hNarr =>
      obtain ⟨q, hq, hCond⟩ := List.any_eq_true.mp hNarr
      cases q with
      | forallRange k' lo' hi' body' =>
        simp only [Bool.and_eq_true] at hCond
        obtain ⟨hM, hB⟩ := hCond
        obtain ⟨_, _, hBodyImp⟩ := bodyMatches_holds hM
        have hB' := proveArrScalar_sound facts (.and (.le lo' lo) (.le hi hi')) (env, aenv) hB hValid
        intro idx hLo hHi
        exact hBodyImp env aenv idx (hValid _ hq idx (Nat.le_trans hB'.1 hLo) (Nat.lt_of_lt_of_le hHi hB'.2))
      | _ => simp at hCond
    · split at hPrv
      · next hRight =>
        obtain ⟨q, hq, hCond⟩ := List.any_eq_true.mp hRight
        cases q with
        | forallRange k' lo' mid body' =>
          simp only [Bool.and_eq_true] at hCond
          obtain ⟨⟨hM, hB⟩, hMid⟩ := hCond
          obtain ⟨_, hQF, hBodyImp⟩ := bodyMatches_holds hM
          have hB' := proveArrScalar_sound facts (.and (.le lo' lo) (.le hi (.add mid (.const 1)))) (env, aenv) hB hValid
          have hMid' := proveArrScalar_sound facts (substArrPropVar k mid body) (env, aenv) hMid hValid
          intro idx hLo hHi
          by_cases hLt : idx < mid.eval (env, aenv)
          · exact hBodyImp env aenv idx (hValid _ hq idx (Nat.le_trans hB'.1 hLo) hLt)
          · have hEq : idx = mid.eval (env, aenv) := by
              simp only [ArrProp.Holds, ArrExpr.eval] at hB'
              omega
            subst hEq
            exact (substArrPropVar_holds k mid body env aenv hQF).mp hMid'
        | _ => simp at hCond
      · split at hPrv
        · next hLeft =>
          obtain ⟨q, hq, hCond⟩ := List.any_eq_true.mp hLeft
          cases q with
          | forallRange k' lo' hi' body' =>
            simp only [Bool.and_eq_true] at hCond
            obtain ⟨⟨hM, hB⟩, hLoVal⟩ := hCond
            obtain ⟨_, hQF, hBodyImp⟩ := bodyMatches_holds hM
            have hB' := proveArrScalar_sound facts (.and (.le lo' (.add lo (.const 1))) (.le hi hi')) (env, aenv) hB hValid
            have hLo' := proveArrScalar_sound facts (substArrPropVar k lo body) (env, aenv) hLoVal hValid
            intro idx hLo hHi
            by_cases hEq : idx = lo.eval (env, aenv)
            · subst hEq
              exact (substArrPropVar_holds k lo body env aenv hQF).mp hLo'
            · exact hBodyImp env aenv idx (hValid _ hq idx (by simp only [ArrProp.Holds, ArrExpr.eval] at hB'; omega) (Nat.lt_of_lt_of_le hHi hB'.2))
          | _ => simp at hCond
        · contradiction

private def permStep (edges : List (Nat × Nat)) (curr : List Nat) : List Nat :=
  (curr ++ edges.filterMap (fun (a, b) =>
    if curr.contains a then some b else if curr.contains b then some a else none)).eraseDups

private def permReachable (edges : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, curr => curr
  | n + 1, curr => permReachable edges n (permStep edges curr)

def provePerm (facts : List ArrProp) (a b : Nat) : Bool :=
  if a == b then true
  else
    let edges := facts.filterMap fun f => match f with | .perm x y => some (x, y) | _ => none
    (permReachable edges (edges.length + 1) [a]).contains b

private theorem permStep_sound (edges : List (Nat × Nat)) (curr : List Nat) (a : Nat) (aenv : ArrEnv)
    (hEdges : ∀ p ∈ edges, (aenv p.1).toArray.Perm (aenv p.2).toArray)
    (hCurr : ∀ x ∈ curr, (aenv x).toArray.Perm (aenv a).toArray) :
    ∀ x ∈ permStep edges curr, (aenv x).toArray.Perm (aenv a).toArray := by
  intro x hx
  unfold permStep at hx
  rw [List.mem_eraseDups] at hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact hCurr x h1
  · simp only [List.mem_filterMap] at h2
    obtain ⟨⟨u, v⟩, huv, hSome⟩ := h2
    have hUV := hEdges (u, v) huv
    split at hSome
    · next hU =>
      cases hSome
      exact hUV.symm.trans (hCurr u (List.contains_iff_mem.mp hU))
    · split at hSome
      · next hV =>
        cases hSome
        exact hUV.trans (hCurr v (List.contains_iff_mem.mp hV))
      · simp at hSome

private theorem permReachable_sound (edges : List (Nat × Nat)) (n : Nat) (curr : List Nat) (a : Nat) (aenv : ArrEnv)
    (hEdges : ∀ p ∈ edges, (aenv p.1).toArray.Perm (aenv p.2).toArray)
    (hCurr : ∀ x ∈ curr, (aenv x).toArray.Perm (aenv a).toArray) :
    ∀ x ∈ permReachable edges n curr, (aenv x).toArray.Perm (aenv a).toArray := by
  induction n generalizing curr with
  | zero => exact hCurr
  | succ m ih => exact ih _ (permStep_sound edges curr a aenv hEdges hCurr)

theorem provePerm_sound (facts : List ArrProp) (a b : Nat) (st : ArrState)
    (hPrv : provePerm facts a b = true) (hValid : ∀ f ∈ facts, f.Holds st) :
    (ArrProp.perm a b).Holds st := by
  unfold provePerm at hPrv
  split at hPrv
  · next hEq =>
    have hEq' : a = b := beq_iff_eq.mp hEq
    subst hEq'
    exact Array.Perm.refl _
  · dsimp only at hPrv
    have hEdges : ∀ p ∈ facts.filterMap (fun f => match f with | .perm x y => some (x, y) | _ => none),
        (st.2 p.1).toArray.Perm (st.2 p.2).toArray := by
      intro ⟨u, v⟩ huv
      obtain ⟨f, hf, hSome⟩ := List.mem_filterMap.mp huv
      cases f with
      | perm x y => cases hSome; exact hValid _ hf
      | _ => simp at hSome
    have hB := permReachable_sound _ _ [a] a st.2 hEdges (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact Array.Perm.refl _) b (List.contains_iff_mem.mp hPrv)
    exact hB.symm

def proveArrPoint (facts : List ArrProp) (goal : ArrProp) : Bool :=
  let facts' := instantiateForalls (facts.map (simplifyArrProp facts)) goal
  let goal' := simplifyArrProp facts' goal
  match goal' with
  | .forallRange k lo hi body => proveForallRange facts' k lo hi body
  | .perm a b => provePerm facts' a b
  | _ => proveArrScalar facts' goal'

theorem proveArrPoint_sound (facts : List ArrProp) (goal : ArrProp) (st : ArrState)
    (hPrv : proveArrPoint facts goal = true)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    goal.Holds st := by
  unfold proveArrPoint at hPrv
  dsimp only at hPrv
  let facts0 := facts.map (simplifyArrProp facts)
  have hV0 : ∀ f ∈ facts0, f.Holds st := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact (simplifyArrProp_holds facts g st hValid).mpr (hValid g hg)
  let facts' := instantiateForalls facts0 goal
  have hV' : ∀ f ∈ facts', f.Holds st := instantiateForalls_sound facts0 goal st hV0
  have hGoal : (simplifyArrProp facts' goal).Holds st → goal.Holds st :=
    (simplifyArrProp_holds facts' goal st hV').mp
  apply hGoal
  cases hG' : simplifyArrProp facts' goal with
  | forallRange k lo hi body =>
    rw [hG'] at hPrv
    exact proveForallRange_sound facts' k lo hi body st hPrv hV'
  | perm a b =>
    rw [hG'] at hPrv
    exact provePerm_sound facts' a b st hPrv hV'
  | _ =>
    rw [hG'] at hPrv
    exact proveArrScalar_sound facts' _ st hPrv hV'

def refuteArrFacts (facts : List ArrProp) : Bool :=
  proveArrPoint facts .ff

theorem refuteArrFacts_sound (facts : List ArrProp) (st : ArrState)
    (hRef : refuteArrFacts facts = true) (hValid : ∀ f ∈ facts, f.Holds st) : False :=
  proveArrPoint_sound facts .ff st hRef hValid

def findArrCounterexample (paramNames : List String) (paramWidths : List Nat)
    (facts : List ArrProp) (failedGoal : ArrProp) : String :=
  let base0 := maxListNat (maxArrPropVar failedGoal :: facts.map maxArrPropVar)
  let negFacts : List ArrProp := match failedGoal with
    | .forallRange k lo hi body =>
      let skId := base0 + 1
      [.le lo (.var skId), .lt (.var skId) hi, .not (substArrPropVar k (.var skId) body)]
    | _ => [.not failedGoal]
  let allFacts := negFacts ++ flattenArrFacts facts
  let keys := (allFacts.flatMap propKeys).eraseDups
  let base := maxListNat (allFacts.map maxArrPropVar ++ keys.map maxKeyVar)
  let lFacts := allFacts.filterMap (absProp keys base) ++ congruenceHyps keys base
  let widths := paramWidths ++ List.replicate (base + keys.length + 2) 32
  match PointLaws.findReachableWitness widths lFacts with
  | none => ""
  | some vals =>
    let env := fun i => vals[i]?.getD 0
    let paramParts := paramNames.zipIdx.filterMap fun (nm, i) =>
      if nm.isEmpty then none else some s!"{nm} = {env i}"
    let keyParts := keys.zipIdx.filterMap fun (k, idx) =>
      match k with
      | .len a => some s!"arr_{a}.len = {env (base + idx)}"
      | .sel (.var a) i =>
        let li := absExpr keys base i
        some s!"arr_{a}[{li.eval env}] = {env (base + idx)}"
      | .sel _ _ => none
    let parts := (paramParts ++ keyParts).eraseDups
    if parts.isEmpty then "" else s!" (counterexample: {String.intercalate ", " parts})"

mutual
private def debugArrTerm : ArrTerm → String
  | .var id => s!"arr_{id}"
  | .store base idx value => s!"store({debugArrTerm base}, {debugArrExpr idx}, {debugArrExpr value})"
  | .swapTerm base i j => s!"swap({debugArrTerm base}, {debugArrExpr i}, {debugArrExpr j})"

private def debugArrExpr : ArrExpr → String
  | .var id => s!"v{id}"
  | .const n => toString n
  | .arrLen id => s!"arr_{id}.len"
  | .select arr idx => s!"{debugArrTerm arr}[{debugArrExpr idx}]"
  | .add a b => s!"({debugArrExpr a} + {debugArrExpr b})"
  | .sub a b => s!"({debugArrExpr a} - {debugArrExpr b})"
  | .mulConst c e => s!"({c} * {debugArrExpr e})"
  | .min a b => s!"min({debugArrExpr a}, {debugArrExpr b})"
  | .max a b => s!"max({debugArrExpr a}, {debugArrExpr b})"
end

private def debugArrProp : ArrProp → String
  | .tt => "true"
  | .ff => "false"
  | .eq a b => s!"{debugArrExpr a} == {debugArrExpr b}"
  | .ne a b => s!"{debugArrExpr a} != {debugArrExpr b}"
  | .le a b => s!"{debugArrExpr a} <= {debugArrExpr b}"
  | .lt a b => s!"{debugArrExpr a} < {debugArrExpr b}"
  | .not p => s!"!({debugArrProp p})"
  | .and p q => s!"({debugArrProp p} && {debugArrProp q})"
  | .or p q => s!"({debugArrProp p} || {debugArrProp q})"
  | .imp p q => s!"({debugArrProp p} => {debugArrProp q})"
  | .forallRange k lo hi body =>
    s!"forall v{k} in {debugArrExpr lo}..{debugArrExpr hi} => {debugArrProp body}"
  | .perm a b => s!"perm(arr_{a}, arr_{b})"

/-! ### Structured Array Flow (`ArrFlow`) and Soundness -/

inductive ArrFlow where
  | ret (value : ArrExpr)
  | cont
  | unreachable
  | bind (id : Nat) (value : ArrExpr) (next : ArrFlow)
  | branch (guard : ArrProp) (yes no : ArrFlow)
  | ifJoin (guard : ArrProp) (yes no next : ArrFlow)
  | whileLoop (guard : ArrProp) (invariants : List ArrProp) (measure : ArrExpr)
      (body : ArrFlow) (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat)) (next : ArrFlow)
  | forRange (idx : Nat) (lo hi : ArrExpr) (invariants : List ArrProp)
      (body : ArrFlow) (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat)) (next : ArrFlow)
  | obligations (goals : List ArrProp) (next : ArrFlow)
  | assert (clauses : List ArrProp) (next : ArrFlow)
  | arrayInit (arrId : Nat) (elems : List ArrExpr) (next : ArrFlow)
  | arrayRead (dstId arrId : Nat) (idx : ArrExpr) (next : ArrFlow)
  | arrayWrite (dstArrId srcArrId : Nat) (idx val : ArrExpr) (next : ArrFlow)
  | arraySwap (dstArrId srcArrId : Nat) (i j : ArrExpr) (next : ArrFlow)
  | arrayCopy (dstArrId srcArrId : Nat) (next : ArrFlow)
  | call (callee : String) (scalarArgs : List (Nat × ArrExpr))
      (arrayArgs : List (Nat × Nat)) (resultId : Nat) (arrayOutputs : List (Nat × Nat))
      (preconditions postconditions : List ArrProp) (body : ArrFlow) (next : ArrFlow)
  deriving DecidableEq

/-- Source-generated return obligations may be wrapped in result binding and
    width-obligation nodes before the actual return. -/
def ArrFlow.isReturnTail : ArrFlow → Bool
  | .ret _ => true
  | .bind _ _ next | .obligations _ next => next.isReturnTail
  | _ => false

def ArrFlow.returnExprs : ArrFlow → List ArrExpr
  | .ret value => [value]
  | .cont | .unreachable => []
  | .bind _ _ next | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next
  | .arrayCopy _ _ next => next.returnExprs
  | .branch _ yes no => yes.returnExprs ++ no.returnExprs
  | .ifJoin _ yes no next => yes.returnExprs ++ no.returnExprs ++ next.returnExprs
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    body.returnExprs ++ next.returnExprs
  | .call _ _ _ _ _ _ _ _ next => next.returnExprs

def ArrFlow.erase : ArrFlow → ArrFlow
  | .ret v => .ret v
  | .cont => .cont
  | .unreachable => .unreachable
  | .bind id v next => .bind id v next.erase
  | .branch g y n => .branch g y.erase n.erase
  | .ifJoin g y n next => .ifJoin g y.erase n.erase next.erase
  | .whileLoop g _ m b u au next => .whileLoop g [] m b.erase u au next.erase
  | .forRange idx lo hi _ b u au next => .forRange idx lo hi [] b.erase u au next.erase
  | .obligations _ next => next.erase
  | .assert _ next => next.erase
  | .arrayInit id elems next => .arrayInit id elems next.erase
  | .arrayRead dst arr idx next => .arrayRead dst arr idx next.erase
  | .arrayWrite dst src idx val next => .arrayWrite dst src idx val next.erase
  | .arraySwap dst src i j next => .arraySwap dst src i j next.erase
  | .arrayCopy dst src next => .arrayCopy dst src next.erase
  | .call callee scalarArgs arrayArgs resultId outputs _ _ body next =>
    .call callee scalarArgs arrayArgs resultId outputs [] [] body.erase next.erase

def updateEnv (env : Env) (id val : Nat) : Env :=
  fun k => if k = id then val else env k

def updateArrEnv (aenv : ArrEnv) (id : Nat) (v : ArrVal) : ArrEnv :=
  fun k => if k = id then v else aenv k

theorem arrayInit_runAux_preserves_wellTyped (widths : ArrWidthCtx) (st : ArrState)
    (arrId bits : Nat) (elems : List ArrExpr)
    (hTyped : WellTypedArrState widths st)
    (hWidth : widths.arrayBits arrId = some bits)
    (hFits : ∀ value ∈ elems.map (·.eval st), fitsWidth bits value) :
    WellTypedArrState widths
      (st.1, updateArrEnv st.2 arrId
        (ArrVal.ofList (elems.map (·.eval st)))) := by
  have hInit := arrayInit_preserves_wellTyped widths st arrId bits elems hTyped hWidth hFits
  change WellTypedArrState widths
    (st.1, fun k => if k = arrId then ArrVal.ofList (elems.map (·.eval st)) else st.2 k)
  exact hInit

def arrCallInputState (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (st : ArrState) : ArrState :=
  (scalarArgs.foldl (fun env (id, value) => updateEnv env id (value.eval st)) st.1,
    arrayArgs.foldl (fun aenv (id, src) => updateArrEnv aenv id (st.2 src)) st.2)

def arrCallOutputState (resultId : Nat) (arrayOutputs : List (Nat × Nat))
    (result : Nat) (_caller callee : ArrState) : ArrState :=
  (updateEnv callee.1 resultId result,
    arrayOutputs.foldl (fun aenv (dst, src) => updateArrEnv aenv dst (callee.2 src)) callee.2)

def applyArrScalarUpdates (updates : List (Nat × ArrExpr)) (st : ArrState) : Env :=
  let vals := updates.map fun (id, e) => (id, e.eval st)
  fun k => match vals.find? (fun p => p.1 == k) with
    | some (_, v) => v
    | none => st.1 k

def applyArrEnvUpdates (arrUpdates : List (Nat × Nat)) (aenv : ArrEnv) : ArrEnv :=
  fun k => match arrUpdates.find? (fun p => p.1 == k) with
    | some (_, src) => aenv src
    | none => aenv k

def runArrWhile (g : ArrProp) (runBody : ArrState → Option (ArrState × Option Nat))
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat)) :
    Nat → ArrState → Option (ArrState × Option Nat)
  | 0, st => some (st, none)
  | fuel + 1, st =>
    if g.evalBool st then
      match runBody st with
      | none => none
      | some (st', some r) => some (st', some r)
      | some (st', none) =>
        runArrWhile g runBody updates arrUpdates fuel
          (applyArrScalarUpdates updates st', applyArrEnvUpdates arrUpdates st'.2)
    else some (st, none)

def runArrFor (idx : Nat) (runBody : ArrState → Option (ArrState × Option Nat))
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat)) :
    Nat → ArrState → Option (ArrState × Option Nat)
  | 0, st => some (st, none)
  | steps + 1, st =>
    match runBody st with
    | none => none
    | some (st', some r) => some (st', some r)
    | some (st', none) =>
      let upd := (idx, ArrExpr.add (.var idx) (.const 1)) :: updates
      runArrFor idx runBody updates arrUpdates steps
        (applyArrScalarUpdates upd st', applyArrEnvUpdates arrUpdates st'.2)

private theorem runArrWhile_noReturn (g : ArrProp)
    (runBody : ArrState → Option (ArrState × Option Nat))
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (fuel : Nat) (st : ArrState)
    (hBody : ∀ st st' r, runBody st = some (st', some r) → False) :
    ∀ st' r, runArrWhile g runBody updates arrUpdates fuel st = some (st', some r) → False := by
  induction fuel generalizing st with
  | zero => intro st' r h; simp [runArrWhile] at h
  | succ fuel ih =>
    intro st' r h
    by_cases hGuard : g.evalBool st = true
    · simp only [runArrWhile, hGuard, ↓reduceIte] at h
      cases hRun : runBody st with
      | none => simp [hRun] at h
      | some result =>
        rcases result with ⟨stBody, bodyResult⟩
        cases bodyResult with
        | some value => exact hBody st stBody value hRun
        | none =>
          have hRec : runArrWhile g runBody updates arrUpdates fuel
              (applyArrScalarUpdates updates stBody, applyArrEnvUpdates arrUpdates stBody.2) =
              some (st', some r) := by simpa [hRun] using h
          exact ih (applyArrScalarUpdates updates stBody, applyArrEnvUpdates arrUpdates stBody.2) st' r hRec
    · simp [runArrWhile, hGuard] at h

private theorem runArrFor_noReturn (idx : Nat)
    (runBody : ArrState → Option (ArrState × Option Nat))
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (steps : Nat) (st : ArrState)
    (hBody : ∀ st st' r, runBody st = some (st', some r) → False) :
    ∀ st' r, runArrFor idx runBody updates arrUpdates steps st = some (st', some r) → False := by
  induction steps generalizing st with
  | zero => intro st' r h; simp [runArrFor] at h
  | succ steps ih =>
    intro st' r h
    simp only [runArrFor] at h
    cases hRun : runBody st with
    | none => simp [hRun] at h
    | some result =>
      rcases result with ⟨stBody, bodyResult⟩
      cases bodyResult with
      | some value => exact hBody st stBody value hRun
      | none =>
        have hRec : runArrFor idx runBody updates arrUpdates steps
            (applyArrScalarUpdates ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2) = some (st', some r) := by simpa [hRun] using h
        exact ih (applyArrScalarUpdates ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
          applyArrEnvUpdates arrUpdates stBody.2) st' r hRec

private theorem runArrWhile_returns_body (g : ArrProp)
    (runBody : ArrState → Option (ArrState × Option Nat))
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (fuel : Nat) (st : ArrState) :
    ∀ st' r, runArrWhile g runBody updates arrUpdates fuel st = some (st', some r) →
      ∃ stB, runBody stB = some (st', some r) := by
  induction fuel generalizing st with
  | zero => intro st' r h; simp [runArrWhile] at h
  | succ fuel ih =>
    intro st' r h
    by_cases hGuard : g.evalBool st = true
    · simp only [runArrWhile, hGuard, ↓reduceIte] at h
      cases hRun : runBody st with
      | none => simp [hRun] at h
      | some result =>
        rcases result with ⟨stBody, bodyResult⟩
        cases bodyResult with
        | some value => exact ⟨st, by simpa [hRun] using h⟩
        | none =>
          have hRec : runArrWhile g runBody updates arrUpdates fuel
              (applyArrScalarUpdates updates stBody, applyArrEnvUpdates arrUpdates stBody.2) =
              some (st', some r) := by simpa [hRun] using h
          exact ih (applyArrScalarUpdates updates stBody, applyArrEnvUpdates arrUpdates stBody.2) st' r hRec
    · simp [runArrWhile, hGuard] at h

private theorem runArrFor_returns_body (idx : Nat)
    (runBody : ArrState → Option (ArrState × Option Nat))
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (steps : Nat) (st : ArrState) :
    ∀ st' r, runArrFor idx runBody updates arrUpdates steps st = some (st', some r) →
      ∃ stB, runBody stB = some (st', some r) := by
  induction steps generalizing st with
  | zero => intro st' r h; simp [runArrFor] at h
  | succ steps ih =>
    intro st' r h
    simp only [runArrFor] at h
    cases hRun : runBody st with
    | none => simp [hRun] at h
    | some result =>
      rcases result with ⟨stBody, bodyResult⟩
      cases bodyResult with
      | some value => exact ⟨st, by simpa [hRun] using h⟩
      | none =>
        have hRec : runArrFor idx runBody updates arrUpdates steps
            (applyArrScalarUpdates ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2) = some (st', some r) := by simpa [hRun] using h
        exact ih (applyArrScalarUpdates ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
          applyArrEnvUpdates arrUpdates stBody.2) st' r hRec

def ArrFlow.runAux (fuel : Nat) (st : ArrState) : ArrFlow → Option (ArrState × Option Nat)
  | .ret v => some (st, some (v.eval st))
  | .cont => some (st, none)
  | .unreachable => none
  | .bind id v next => next.runAux fuel (updateEnv st.1 id (v.eval st), st.2)
  | .branch g yes no =>
    if g.evalBool st then yes.runAux fuel st else no.runAux fuel st
  | .ifJoin g yes no next =>
    if g.evalBool st then
      match yes.runAux fuel st with
      | none => none
      | some (st', some r) => some (st', some r)
      | some (st', none) => next.runAux fuel st'
    else
      match no.runAux fuel st with
      | none => none
      | some (st', some r) => some (st', some r)
      | some (st', none) => next.runAux fuel st'
  | .whileLoop g _ m body updates arrUpdates next =>
    runArrWhile g (body.runAux fuel) updates arrUpdates (m.eval st + 1) st >>= fun (st', r) =>
      match r with
      | some v => some (st', some v)
      | none => next.runAux fuel st'
  | .forRange idx lo hi _ body updates arrUpdates next =>
    let loV := lo.eval st
    let hiV := hi.eval st
    runArrFor idx (body.runAux fuel) updates arrUpdates (hiV - loV) (updateEnv st.1 idx loV, st.2) >>= fun (st', r) =>
      match r with
      | some v => some (st', some v)
      | none => next.runAux fuel st'
  | .obligations _ next | .assert _ next => next.runAux fuel st
  | .arrayInit arrId elems next =>
    let vals := elems.map (·.eval st)
    let av : ArrVal := { len := vals.length, data := fun k => vals[k]?.getD 0 }
    next.runAux fuel (st.1, updateArrEnv st.2 arrId av)
  | .arrayRead dstId arrId idx next =>
    let i := idx.eval st
    let av := st.2 arrId
    if i < av.len then
      next.runAux fuel (updateEnv st.1 dstId (av.data i), st.2)
    else none
  | .arrayWrite dstArrId srcArrId idx val next =>
    let i := idx.eval st
    let av := st.2 srcArrId
    if i < av.len then
      next.runAux fuel (st.1, updateArrEnv st.2 dstArrId (av.write i (val.eval st)))
    else none
  | .arraySwap dstArrId srcArrId i j next =>
    let iv := i.eval st
    let jv := j.eval st
    let av := st.2 srcArrId
    if iv < av.len && jv < av.len then
      next.runAux fuel (st.1, updateArrEnv st.2 dstArrId (av.swap iv jv))
    else none
  | .arrayCopy dstArrId srcArrId next =>
    next.runAux fuel (st.1, updateArrEnv st.2 dstArrId (st.2 srcArrId))
  | .call _ scalarArgs arrayArgs resultId outputs _ _ body next =>
    let callSt := arrCallInputState scalarArgs arrayArgs st
    match body.runAux fuel callSt with
    | none => none
    | some (_, none) => next.runAux fuel st
    | some (calleeSt, some result) =>
      next.runAux fuel (arrCallOutputState resultId outputs result st calleeSt)

/-! ### Independent big-step semantics for collection flows

This relation specifies successful finite executions directly. In particular,
it does not define loop behavior through `runAux` or its evaluator budget.
-/
mutual
  inductive ArrFlow.Evaluates : ArrFlow → ArrState → ArrState → Option Nat → Prop where
    | ret {st value} :
        ArrFlow.Evaluates (.ret value) st st (some (value.eval st))
    | cont {st} :
        ArrFlow.Evaluates .cont st st none
    | bind {id value next st out result} :
        ArrFlow.Evaluates next
          (updateEnv st.1 id (value.eval st), st.2) out result →
        ArrFlow.Evaluates (.bind id value next) st out result
    | branch_true {guard yes no st out result} :
        guard.evalBool st = true →
        ArrFlow.Evaluates yes st out result →
        ArrFlow.Evaluates (.branch guard yes no) st out result
    | branch_false {guard yes no st out result} :
        guard.evalBool st = false →
        ArrFlow.Evaluates no st out result →
        ArrFlow.Evaluates (.branch guard yes no) st out result
    | ifJoin_true_ret {guard yes no next st out value} :
        guard.evalBool st = true →
        ArrFlow.Evaluates yes st out (some value) →
        ArrFlow.Evaluates (.ifJoin guard yes no next) st out (some value)
    | ifJoin_false_ret {guard yes no next st out value} :
        guard.evalBool st = false →
        ArrFlow.Evaluates no st out (some value) →
        ArrFlow.Evaluates (.ifJoin guard yes no next) st out (some value)
    | ifJoin_true_cont {guard yes no next st mid out result} :
        guard.evalBool st = true →
        ArrFlow.Evaluates yes st mid none →
        ArrFlow.Evaluates next mid out result →
        ArrFlow.Evaluates (.ifJoin guard yes no next) st out result
    | ifJoin_false_cont {guard yes no next st mid out result} :
        guard.evalBool st = false →
        ArrFlow.Evaluates no st mid none →
        ArrFlow.Evaluates next mid out result →
        ArrFlow.Evaluates (.ifJoin guard yes no next) st out result
    | whileLoop_false {guard invs measure body updates arrUpdates next st out result} :
        guard.evalBool st = false →
        ArrFlow.Evaluates next st out result →
        ArrFlow.Evaluates
          (.whileLoop guard invs measure body updates arrUpdates next) st out result
    | whileLoop_step_ret {guard invs measure body updates arrUpdates next st mid value} :
        guard.evalBool st = true →
        ArrFlow.Evaluates body st mid (some value) →
        ArrFlow.Evaluates
          (.whileLoop guard invs measure body updates arrUpdates next) st mid (some value)
    | whileLoop_step_cont
        {guard invs measure body updates arrUpdates next st bodyOut out result} :
        guard.evalBool st = true →
        ArrFlow.Evaluates body st bodyOut none →
        ArrFlow.Evaluates
          (.whileLoop guard invs measure body updates arrUpdates next)
          (applyArrScalarUpdates updates bodyOut, applyArrEnvUpdates arrUpdates bodyOut.2)
          out result →
        ArrFlow.Evaluates
          (.whileLoop guard invs measure body updates arrUpdates next) st out result
    | forRange_ret {idx lo hi invs body updates arrUpdates next st out value} :
        ArrFlow.ForEvaluates idx body updates arrUpdates (hi.eval st - lo.eval st)
          (updateEnv st.1 idx (lo.eval st), st.2) out (some value) →
        ArrFlow.Evaluates (.forRange idx lo hi invs body updates arrUpdates next)
          st out (some value)
    | forRange_cont {idx lo hi invs body updates arrUpdates next st mid out result} :
        ArrFlow.ForEvaluates idx body updates arrUpdates (hi.eval st - lo.eval st)
          (updateEnv st.1 idx (lo.eval st), st.2) mid none →
        ArrFlow.Evaluates next mid out result →
        ArrFlow.Evaluates (.forRange idx lo hi invs body updates arrUpdates next)
          st out result
    | obligations {goals next st out result} :
        ArrFlow.Evaluates next st out result →
        ArrFlow.Evaluates (.obligations goals next) st out result
    | assert {clauses next st out result} :
        ArrFlow.Evaluates next st out result →
        ArrFlow.Evaluates (.assert clauses next) st out result
    | arrayInit {arrId elems next st out result} :
        ArrFlow.Evaluates next
          (st.1, updateArrEnv st.2 arrId (ArrVal.ofList (elems.map (·.eval st))))
          out result →
        ArrFlow.Evaluates (.arrayInit arrId elems next) st out result
    | arrayRead {dstId arrId idx next st out result}
        (hBound : idx.eval st < (st.2 arrId).len) :
        ArrFlow.Evaluates next
          (updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)), st.2)
          out result →
        ArrFlow.Evaluates (.arrayRead dstId arrId idx next) st out result
    | arrayWrite {dstArrId srcArrId idx value next st out result}
        (hBound : idx.eval st < (st.2 srcArrId).len) :
        ArrFlow.Evaluates next
          (st.1, updateArrEnv st.2 dstArrId
            ((st.2 srcArrId).write (idx.eval st) (value.eval st)))
          out result →
        ArrFlow.Evaluates (.arrayWrite dstArrId srcArrId idx value next) st out result
    | arraySwap {dstArrId srcArrId i j next st out result}
        (hIBound : i.eval st < (st.2 srcArrId).len)
        (hJBound : j.eval st < (st.2 srcArrId).len) :
        ArrFlow.Evaluates next
          (st.1, updateArrEnv st.2 dstArrId
            ((st.2 srcArrId).swap (i.eval st) (j.eval st)))
          out result →
        ArrFlow.Evaluates (.arraySwap dstArrId srcArrId i j next) st out result
    | arrayCopy {dstArrId srcArrId next st out result} :
        ArrFlow.Evaluates next
          (st.1, updateArrEnv st.2 dstArrId (st.2 srcArrId))
          out result →
        ArrFlow.Evaluates (.arrayCopy dstArrId srcArrId next) st out result
    | call_body_cont
        {callee scalarArgs arrayArgs resultId outputs pres posts body next st calleeOut out result} :
        ArrFlow.Evaluates body (arrCallInputState scalarArgs arrayArgs st) calleeOut none →
        ArrFlow.Evaluates next st out result →
        ArrFlow.Evaluates
          (.call callee scalarArgs arrayArgs resultId outputs pres posts body next) st out result
    | call_body_ret
        {callee scalarArgs arrayArgs resultId outputs pres posts body next st calleeOut value out result} :
        ArrFlow.Evaluates body (arrCallInputState scalarArgs arrayArgs st) calleeOut (some value) →
        ArrFlow.Evaluates next
          (arrCallOutputState resultId outputs value st calleeOut) out result →
        ArrFlow.Evaluates
          (.call callee scalarArgs arrayArgs resultId outputs pres posts body next) st out result

  inductive ArrFlow.ForEvaluates :
      Nat → ArrFlow → List (Nat × ArrExpr) → List (Nat × Nat) →
        Nat → ArrState → ArrState → Option Nat → Prop where
    | zero {idx body updates arrUpdates st} :
        ArrFlow.ForEvaluates idx body updates arrUpdates 0 st st none
    | step_ret {idx body updates arrUpdates steps st bodyOut value} :
        ArrFlow.Evaluates body st bodyOut (some value) →
        ArrFlow.ForEvaluates idx body updates arrUpdates (steps + 1) st bodyOut (some value)
    | step_cont {idx body updates arrUpdates steps st bodyOut out result} :
        ArrFlow.Evaluates body st bodyOut none →
        ArrFlow.ForEvaluates idx body updates arrUpdates steps
          (applyArrScalarUpdates ((idx, .add (.var idx) (.const 1)) :: updates) bodyOut,
            applyArrEnvUpdates arrUpdates bodyOut.2)
          out result →
        ArrFlow.ForEvaluates idx body updates arrUpdates (steps + 1) st out result
end

theorem ArrFlow.Evaluates.deterministic
    {flow : ArrFlow} {input out₁ out₂ : ArrState} {result₁ result₂ : Option Nat}
    (h₁ : ArrFlow.Evaluates flow input out₁ result₁)
    (h₂ : ArrFlow.Evaluates flow input out₂ result₂) :
    out₁ = out₂ ∧ result₁ = result₂ := by
  have hDet : ∀ {flow : ArrFlow} {input out₁ : ArrState} {result₁ : Option Nat},
      ArrFlow.Evaluates flow input out₁ result₁ →
      ∀ out₂ result₂, ArrFlow.Evaluates flow input out₂ result₂ →
        out₁ = out₂ ∧ result₁ = result₂ := by
    intro flow input out₁ result₁ hEval
    exact @ArrFlow.Evaluates.rec
      (motive_1 := fun flow input out₁ result₁ _ =>
        ∀ out₂ result₂, ArrFlow.Evaluates flow input out₂ result₂ →
          out₁ = out₂ ∧ result₁ = result₂)
      (motive_2 := fun idx body updates arrUpdates steps input out₁ result₁ _ =>
        ∀ out₂ result₂, ArrFlow.ForEvaluates idx body updates arrUpdates steps input out₂ result₂ →
          out₁ = out₂ ∧ result₁ = result₂)
      (ret := fun out₂ result₂ h₂ => by
        cases h₂
        exact ⟨rfl, rfl⟩)
      (cont := fun out₂ result₂ h₂ => by
        cases h₂
        exact ⟨rfl, rfl⟩)
      (bind := fun _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | bind h => exact ih out₂ result₂ h)
      (branch_true := fun hGuard _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | branch_true _ h => exact ih out₂ result₂ h
        | branch_false hFalse _ => simp [hGuard] at hFalse)
      (branch_false := fun hGuard _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | branch_true hTrue _ => simp [hGuard] at hTrue
        | branch_false _ h => exact ih out₂ result₂ h)
      (ifJoin_true_ret := fun hGuard _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | ifJoin_true_ret _ h => exact ih out₂ _ h
        | ifJoin_false_ret hFalse _ => simp [hGuard] at hFalse
        | ifJoin_true_cont _ h _ =>
          have hEq := ih _ _ h
          cases hEq.2
        | ifJoin_false_cont hFalse _ _ => simp [hGuard] at hFalse)
      (ifJoin_false_ret := fun hGuard _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | ifJoin_true_ret hTrue _ => simp [hGuard] at hTrue
        | ifJoin_false_ret _ h => exact ih out₂ _ h
        | ifJoin_true_cont hTrue _ _ => simp [hGuard] at hTrue
        | ifJoin_false_cont _ h _ =>
          have hEq := ih _ _ h
          cases hEq.2)
      (ifJoin_true_cont := fun hGuard _ _ ihYes ihNext out₂ result₂ h₂ => by
        cases h₂ with
        | ifJoin_true_ret _ h =>
          have hEq := ihYes _ _ h
          cases hEq.2
        | ifJoin_false_ret hFalse _ => simp [hGuard] at hFalse
        | ifJoin_true_cont _ hYes hNext =>
          have hMid := ihYes _ _ hYes
          cases hMid.1
          exact ihNext out₂ result₂ hNext
        | ifJoin_false_cont hFalse _ _ => simp [hGuard] at hFalse)
      (ifJoin_false_cont := fun hGuard _ _ ihNo ihNext out₂ result₂ h₂ => by
        cases h₂ with
        | ifJoin_true_ret hTrue _ => simp [hGuard] at hTrue
        | ifJoin_false_ret _ h =>
          have hEq := ihNo _ _ h
          cases hEq.2
        | ifJoin_true_cont hTrue _ _ => simp [hGuard] at hTrue
        | ifJoin_false_cont _ hNo hNext =>
          have hMid := ihNo _ _ hNo
          cases hMid.1
          exact ihNext out₂ result₂ hNext)
      (whileLoop_false := fun hGuard _ ihNext out₂ result₂ h₂ => by
        cases h₂ with
        | whileLoop_false _ h => exact ihNext out₂ result₂ h
        | whileLoop_step_ret hTrue _ => simp [hGuard] at hTrue
        | whileLoop_step_cont hTrue _ _ => simp [hGuard] at hTrue)
      (whileLoop_step_ret := fun hGuard _ ihBody out₂ result₂ h₂ => by
        cases h₂ with
        | whileLoop_false hFalse _ => simp [hGuard] at hFalse
        | whileLoop_step_ret _ h => exact ihBody out₂ _ h
        | whileLoop_step_cont _ hBody _ =>
          have hEq := ihBody _ _ hBody
          cases hEq.2)
      (whileLoop_step_cont := fun hGuard _ _ ihBody ihLoop out₂ result₂ h₂ => by
        cases h₂ with
        | whileLoop_false hFalse _ => simp [hGuard] at hFalse
        | whileLoop_step_ret _ hBody =>
          have hEq := ihBody _ _ hBody
          cases hEq.2
        | whileLoop_step_cont _ hBody hLoop =>
          have hBodyEq := ihBody _ _ hBody
          cases hBodyEq.1
          exact ihLoop out₂ result₂ hLoop)
      (forRange_ret := fun _ ihFor out₂ result₂ h₂ => by
        cases h₂ with
        | forRange_ret h => exact ihFor out₂ _ h
        | forRange_cont hFor _ =>
          have hEq := ihFor _ _ hFor
          cases hEq.2)
      (forRange_cont := fun _ _ ihFor ihNext out₂ result₂ h₂ => by
        cases h₂ with
        | forRange_ret hFor =>
          have hEq := ihFor _ _ hFor
          cases hEq.2
        | forRange_cont hFor hNext =>
          have hMid := ihFor _ _ hFor
          cases hMid.1
          exact ihNext out₂ result₂ hNext)
      (obligations := fun _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | obligations h => exact ih out₂ result₂ h)
      (assert := fun _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | assert h => exact ih out₂ result₂ h)
      (arrayInit := fun _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | arrayInit h => exact ih out₂ result₂ h)
      (arrayRead := fun _ _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | arrayRead _ h => exact ih out₂ result₂ h)
      (arrayWrite := fun _ _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | arrayWrite _ h => exact ih out₂ result₂ h)
      (arraySwap := fun _ _ _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | arraySwap _ _ h => exact ih out₂ result₂ h)
      (arrayCopy := fun _ ih out₂ result₂ h₂ => by
        cases h₂ with
        | arrayCopy h => exact ih out₂ result₂ h)
      (call_body_cont := fun _ _ ihBody ihNext out₂ result₂ h₂ => by
        cases h₂ with
        | call_body_cont hBody hNext => exact ihNext out₂ result₂ hNext
        | call_body_ret hBody _ =>
          have hEq := ihBody _ _ hBody
          cases hEq.2)
      (call_body_ret := fun _ _ ihBody ihNext out₂ result₂ h₂ => by
        cases h₂ with
        | call_body_cont hBody _ =>
          have hEq := ihBody _ _ hBody
          cases hEq.2
        | call_body_ret hBody hNext =>
          have hBodyEq := ihBody _ _ hBody
          cases hBodyEq.1
          injection hBodyEq.2 with hValue
          subst hValue
          exact ihNext out₂ result₂ hNext)
      (zero := fun out₂ result₂ h₂ => by
        cases h₂
        exact ⟨rfl, rfl⟩)
      (step_ret := fun _ ihBody out₂ result₂ h₂ => by
        cases h₂ with
        | step_ret h => exact ihBody out₂ _ h
        | step_cont hBody _ =>
          have hEq := ihBody _ _ hBody
          cases hEq.2)
      (step_cont := fun _ _ ihBody ihRest out₂ result₂ h₂ => by
        cases h₂ with
        | step_ret hBody =>
          have hEq := ihBody _ _ hBody
          cases hEq.2
        | step_cont hBody hRest =>
          have hBodyEq := ihBody _ _ hBody
          cases hBodyEq.1
          exact ihRest out₂ result₂ hRest)
      flow input out₁ result₁ hEval
  exact hDet h₁ out₂ result₂ h₂

def ArrFlow.runCallAux (fuel : Nat) (st : ArrState) (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (resultId : Nat) (arrayOutputs : List (Nat × Nat))
    (body : ArrFlow) : Option ArrState :=
  match body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) with
  | none => none
  | some (_, none) => some st
  | some (calleeSt, some result) => some (arrCallOutputState resultId arrayOutputs result st calleeSt)

private def widthObligationCounterexampleWidths : ArrWidthCtx :=
  { scalarBits := fun id => if id == 1 then some 8 else none
    arrayBits := fun _ => none }

private def widthObligationCounterexampleState : ArrState :=
  (fun _ => 255, fun _ => { len := 0, data := fun _ => 0 })

private def widthObligationCounterexampleFlow : ArrFlow :=
  .obligations [.lt (.var 0) (.const 255)]
    (.bind 1 (.add (.var 0) (.const 1)) .cont)

/-- Width propositions are checked by `ArrAccepted`; they are not runtime
    guards in `runAux`. This counterexample rules out preservation from
    `WellTypedArrState` alone and records why admission must carry the
    proposition evidence and its input facts. -/
theorem obligations_are_not_runtime_guards :
    WellTypedArrState widthObligationCounterexampleWidths widthObligationCounterexampleState ∧
      ∃ st', widthObligationCounterexampleFlow.runAux 0 widthObligationCounterexampleState =
          some (st', none) ∧
        ¬ WellTypedArrState widthObligationCounterexampleWidths st' := by
  constructor
  · constructor
    · intro id bits hWidth
      simp only [widthObligationCounterexampleWidths] at hWidth
      split at hWidth
      · cases hWidth
        change 255 < 2 ^ 8
        decide
      · contradiction
    · intro id bits idx hWidth _
      simp only [widthObligationCounterexampleWidths] at hWidth
      simp at hWidth
  · refine ⟨(fun id => if id = 1 then 256 else 255,
      widthObligationCounterexampleState.2), ?_, ?_⟩
    · change some ((updateEnv (fun _ => 255) 1 256,
        widthObligationCounterexampleState.2), none) =
        some ((fun id => if id = 1 then 256 else 255,
          widthObligationCounterexampleState.2), none)
      rfl
    · intro hTyped
      have hFit := hTyped.1 1 8 (by simp [widthObligationCounterexampleWidths])
      change 256 < 2 ^ 8 at hFit
      have hImpossible : ¬ 256 < 2 ^ 8 := by decide
      exact hImpossible hFit

theorem foldl_updateEnv_preserves (args : List (Nat × ArrExpr))
    (env : Env) (st : ArrState) (v : Nat) (hNot : v ∉ args.map Prod.fst) :
    (args.foldl (fun env (id, value) => updateEnv env id (value.eval st)) env) v = env v := by
  induction args generalizing env with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨id, value⟩
    have hNe : v ≠ id := by intro h; exact hNot (by simp [h])
    have hRest : v ∉ rest.map Prod.fst := by
      intro h; exact hNot (by simp [h, hNe])
    simp only [List.foldl_cons]
    rw [ih (updateEnv env id (value.eval st)) hRest]
    simp [updateEnv, hNe]

theorem foldl_updateArrEnv_preserves (args : List (Nat × Nat))
    (value : Nat → ArrVal) (aenv : ArrEnv) (a : Nat) (hNot : a ∉ args.map Prod.fst) :
    (args.foldl (fun aenv (dst, src) => updateArrEnv aenv dst (value src)) aenv) a = aenv a := by
  induction args generalizing aenv with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨dst, src⟩
    have hNe : a ≠ dst := by intro h; exact hNot (by simp [h])
    have hRest : a ∉ rest.map Prod.fst := by
      intro h; exact hNot (by simp [h, hNe])
    simp only [List.foldl_cons]
    rw [ih (updateArrEnv aenv dst (value src)) hRest]
    simp [updateArrEnv, hNe]

theorem foldl_updateEnv_lookup (args : List (Nat × ArrExpr))
    (hNodup : (args.map Prod.fst).Nodup) (env : Env) (st : ArrState) (id : Nat) :
    ∀ actual, (id, actual) ∈ args →
      (args.foldl (fun env (formal, value) => updateEnv env formal (value.eval st)) env) id = actual.eval st := by
  induction args generalizing env id with
  | nil => intro actual hMem; simp at hMem
  | cons pair rest ih =>
    rcases pair with ⟨formal, value⟩
    have hNd := List.nodup_cons.mp hNodup
    intro actual hMem
    simp only [List.mem_cons] at hMem
    rcases hMem with hHead | hTail
    · have hIdEq : id = formal := congrArg Prod.fst hHead
      have hValEq : actual = value := congrArg Prod.snd hHead
      subst id
      subst actual
      have hRestPres := foldl_updateEnv_preserves rest
        (updateEnv env formal (value.eval st)) st formal hNd.1
      simpa [List.foldl_cons, updateEnv] using hRestPres
    · by_cases hEq : id = formal
      · subst id
        have hId : formal ∈ rest.map Prod.fst := by
          apply List.mem_map.mpr
          exact ⟨(formal, actual), hTail, rfl⟩
        exact False.elim (hNd.1 hId)
      · simpa [List.foldl_cons, updateEnv, hEq] using
          ih hNd.2 (updateEnv env formal (value.eval st)) id actual hTail

theorem foldl_updateArrEnv_lookup (args : List (Nat × Nat))
    (hNodup : (args.map Prod.fst).Nodup) (value : Nat → ArrVal) (aenv : ArrEnv) (id : Nat) :
    ∀ src, (id, src) ∈ args →
      (args.foldl (fun aenv (dst, src) => updateArrEnv aenv dst (value src)) aenv) id = value src := by
  induction args generalizing aenv id with
  | nil => intro src hMem; simp at hMem
  | cons pair rest ih =>
    rcases pair with ⟨dst, src⟩
    have hNd := List.nodup_cons.mp hNodup
    intro target hMem
    simp only [List.mem_cons] at hMem
    rcases hMem with hHead | hTail
    · have hIdEq : id = dst := congrArg Prod.fst hHead
      have hValEq : target = src := congrArg Prod.snd hHead
      subst id
      subst target
      have hRestPres := foldl_updateArrEnv_preserves rest value
        (updateArrEnv aenv dst (value src)) dst hNd.1
      simpa [List.foldl_cons, updateArrEnv] using hRestPres
    · by_cases hEq : id = dst
      · subst id
        have hId : dst ∈ rest.map Prod.fst := by
          apply List.mem_map.mpr
          exact ⟨(dst, target), hTail, rfl⟩
        exact False.elim (hNd.1 hId)
      · simpa [List.foldl_cons, updateArrEnv, hEq] using
          ih hNd.2 (updateArrEnv aenv dst (value src)) id target hTail

theorem arrCallInputState_scalar_arg (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (st : ArrState) (formal : Nat) (actual : ArrExpr)
    (hNodup : (scalarArgs.map Prod.fst).Nodup) (hMem : (formal, actual) ∈ scalarArgs) :
    (arrCallInputState scalarArgs arrayArgs st).1 formal = actual.eval st := by
  change (scalarArgs.foldl (fun env (id, value) => updateEnv env id (value.eval st)) st.1) formal = _
  exact foldl_updateEnv_lookup scalarArgs hNodup st.1 st formal actual hMem

theorem arrCallInputState_array_arg (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (st : ArrState) (formal actual : Nat)
    (hNodup : (arrayArgs.map Prod.fst).Nodup) (hMem : (formal, actual) ∈ arrayArgs) :
    (arrCallInputState scalarArgs arrayArgs st).2 formal = st.2 actual := by
  change (arrayArgs.foldl (fun aenv (id, src) => updateArrEnv aenv id (st.2 src)) st.2) formal = _
  exact foldl_updateArrEnv_lookup arrayArgs hNodup st.2 st.2 formal actual hMem

theorem arrCallOutputState_output_eq (resultId : Nat) (outputs : List (Nat × Nat))
    (result : Nat) (caller callee : ArrState) (dst src : Nat)
    (hNodup : (outputs.map Prod.fst).Nodup) (hSrcFresh : src ∉ outputs.map Prod.fst)
    (hMem : (dst, src) ∈ outputs) :
    (arrCallOutputState resultId outputs result caller callee).2 dst =
      (arrCallOutputState resultId outputs result caller callee).2 src := by
  have hDst : (arrCallOutputState resultId outputs result caller callee).2 dst = callee.2 src := by
    change (outputs.foldl (fun aenv (dst, src) => updateArrEnv aenv dst (callee.2 src)) callee.2) dst = _
    exact foldl_updateArrEnv_lookup outputs hNodup callee.2 callee.2 dst src hMem
  have hSrc : (arrCallOutputState resultId outputs result caller callee).2 src = callee.2 src := by
    change (outputs.foldl (fun aenv (dst, src) => updateArrEnv aenv dst (callee.2 src)) callee.2) src = _
    exact foldl_updateArrEnv_preserves outputs callee.2 callee.2 src hSrcFresh
  exact hDst.trans hSrc.symm

theorem arrCallInputState_var (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (st : ArrState) (v : Nat)
    (hNot : v ∉ scalarArgs.map Prod.fst) :
    (arrCallInputState scalarArgs arrayArgs st).1 v = st.1 v := by
  change (scalarArgs.foldl (fun env (id, value) => updateEnv env id (value.eval st)) st.1) v = st.1 v
  exact foldl_updateEnv_preserves scalarArgs st.1 st v hNot

theorem arrCallInputState_arr (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (st : ArrState) (a : Nat)
    (hNot : a ∉ arrayArgs.map Prod.fst) :
    (arrCallInputState scalarArgs arrayArgs st).2 a = st.2 a := by
  change (arrayArgs.foldl (fun aenv (id, src) => updateArrEnv aenv id (st.2 src)) st.2) a = st.2 a
  exact foldl_updateArrEnv_preserves arrayArgs st.2 st.2 a hNot

theorem arrCallOutputState_var (resultId : Nat) (outputs : List (Nat × Nat))
    (result : Nat) (caller callee : ArrState) (v : Nat) (hNe : v ≠ resultId) :
    (arrCallOutputState resultId outputs result caller callee).1 v = callee.1 v := by
  simp [arrCallOutputState, updateEnv, hNe]

theorem arrCallOutputState_arr (resultId : Nat) (outputs : List (Nat × Nat))
    (result : Nat) (caller callee : ArrState) (a : Nat) (hNot : a ∉ outputs.map Prod.fst) :
    (arrCallOutputState resultId outputs result caller callee).2 a = callee.2 a := by
  change (outputs.foldl (fun aenv (dst, src) => updateArrEnv aenv dst (callee.2 src)) callee.2) a = callee.2 a
  exact foldl_updateArrEnv_preserves outputs callee.2 callee.2 a hNot

theorem ArrFlow.runAux_call (fuel : Nat) (st : ArrState) (callee : String)
    (scalarArgs : List (Nat × ArrExpr)) (arrayArgs : List (Nat × Nat)) (resultId : Nat)
    (outputs : List (Nat × Nat)) (preconditions postconditions : List ArrProp)
    (body next : ArrFlow) :
    (ArrFlow.call callee scalarArgs arrayArgs resultId outputs preconditions postconditions body next).runAux fuel st =
      (runCallAux fuel st scalarArgs arrayArgs resultId outputs body).bind (fun callSt => next.runAux fuel callSt) := by
  cases hBody : body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) with
  | none => simp [ArrFlow.runAux, runCallAux, hBody]
  | some res =>
    rcases res with ⟨calleeSt, ret⟩
    cases ret with
    | none => simp [ArrFlow.runAux, runCallAux, hBody]
    | some value => simp [ArrFlow.runAux, runCallAux, hBody]

private theorem ArrFlow.noReturnResult {flow : ArrFlow} (hNo : flow.returnExprs = [])
    (fuel : Nat) (st : ArrState) :
    ∀ st' r, flow.runAux fuel st = some (st', some r) → False := by
  induction flow generalizing fuel st with
  | ret value => simp [ArrFlow.returnExprs] at hNo
  | cont => intro st' r h; simp [ArrFlow.runAux] at h
  | unreachable => intro st' r h; simp [ArrFlow.runAux] at h
  | bind id value next ih =>
    intro st' r h
    simp only [ArrFlow.returnExprs] at hNo
    have hNoNext : next.returnExprs = [] := hNo
    exact ih hNoNext fuel (updateEnv st.1 id (value.eval st), st.2) st' r
      (by simpa [ArrFlow.runAux] using h)
  | branch guard yes no ihY ihN =>
    simp only [ArrFlow.returnExprs, List.append_eq_nil_iff] at hNo
    intro st' r h
    simp only [ArrFlow.runAux] at h
    split at h
    · exact ihY hNo.1 fuel st st' r h
    · exact ihN hNo.2 fuel st st' r h
  | ifJoin guard yes no next ihY ihN ihNext =>
    simp only [ArrFlow.returnExprs, List.append_eq_nil_iff] at hNo
    rcases hNo with ⟨⟨hNoY, hNoN⟩, hNoNext⟩
    intro st' r h
    simp only [ArrFlow.runAux] at h
    split at h
    · cases hRun : yes.runAux fuel st with
      | none => simp [hRun] at h
      | some p => rcases p with ⟨stY, rY⟩; cases rY with
        | some value => exact ihY hNoY fuel st stY value hRun
        | none => exact ihNext hNoNext fuel stY st' r (by simpa [hRun] using h)
    · cases hRun : no.runAux fuel st with
      | none => simp [hRun] at h
      | some p => rcases p with ⟨stN, rN⟩; cases rN with
        | some value => exact ihN hNoN fuel st stN value hRun
        | none => exact ihNext hNoNext fuel stN st' r (by simpa [hRun] using h)
  | whileLoop guard invs measure body updates arrUpdates next ihBody ihNext =>
    simp only [ArrFlow.returnExprs, List.append_eq_nil_iff] at hNo
    rcases hNo with ⟨hNoBody, hNoNext⟩
    intro st' r h
    simp only [ArrFlow.runAux] at h
    cases hLoop : runArrWhile guard (body.runAux fuel) updates arrUpdates (measure.eval st + 1) st with
    | none => simp [hLoop] at h
    | some p => rcases p with ⟨stLoop, rLoop⟩; cases rLoop with
      | some value =>
        exact runArrWhile_noReturn guard (body.runAux fuel) updates arrUpdates
          (measure.eval st + 1) st (ihBody hNoBody fuel) stLoop value hLoop
      | none => exact ihNext hNoNext fuel stLoop st' r (by simpa [hLoop] using h)
  | forRange idx lo hi invs body updates arrUpdates next ihBody ihNext =>
    simp only [ArrFlow.returnExprs, List.append_eq_nil_iff] at hNo
    rcases hNo with ⟨hNoBody, hNoNext⟩
    intro st' r h
    simp only [ArrFlow.runAux] at h
    cases hLoop : runArrFor idx (body.runAux fuel) updates arrUpdates (hi.eval st - lo.eval st)
        (updateEnv st.1 idx (lo.eval st), st.2) with
    | none => simp [hLoop] at h
    | some p => rcases p with ⟨stLoop, rLoop⟩; cases rLoop with
      | some value =>
        exact runArrFor_noReturn idx (body.runAux fuel) updates arrUpdates (hi.eval st - lo.eval st)
          (updateEnv st.1 idx (lo.eval st), st.2) (ihBody hNoBody fuel) stLoop value hLoop
      | none => exact ihNext hNoNext fuel stLoop st' r (by simpa [hLoop] using h)
  | obligations goals next ih | assert goals next ih =>
    simp only [ArrFlow.returnExprs] at hNo
    intro st' r h
    exact ih hNo fuel st st' r (by simpa [ArrFlow.runAux] using h)
  | arrayInit arrId elems next ih =>
    simp only [ArrFlow.returnExprs] at hNo
    intro st' r h
    exact ih hNo fuel (st.1, updateArrEnv st.2 arrId
      { len := (elems.map (·.eval st)).length, data := fun k => (elems.map (·.eval st))[k]?.getD 0 })
      st' r (by simpa [ArrFlow.runAux] using h)
  | arrayRead dstId arrId idx next ih =>
    simp only [ArrFlow.returnExprs] at hNo
    intro st' r h
    simp only [ArrFlow.runAux] at h
    split at h
    · exact ih hNo fuel (updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)), st.2) st' r h
    · simp at h
  | arrayWrite dstArrId srcArrId idx val next ih =>
    simp only [ArrFlow.returnExprs] at hNo
    intro st' r h
    simp only [ArrFlow.runAux] at h
    split at h
    · exact ih hNo fuel (st.1, updateArrEnv st.2 dstArrId ((st.2 srcArrId).write (idx.eval st) (val.eval st)))
        st' r h
    · simp at h
  | arraySwap dstArrId srcArrId i j next ih =>
    simp only [ArrFlow.returnExprs] at hNo
    intro st' r h
    simp only [ArrFlow.runAux] at h
    split at h
    · exact ih hNo fuel (st.1, updateArrEnv st.2 dstArrId ((st.2 srcArrId).swap (i.eval st) (j.eval st)))
        st' r h
    · simp at h
  | arrayCopy dstArrId srcArrId next ih =>
    simp only [ArrFlow.returnExprs] at hNo
    intro st' r h
    exact ih hNo fuel (st.1, updateArrEnv st.2 dstArrId (st.2 srcArrId)) st' r
      (by simpa [ArrFlow.runAux] using h)
  | call callee scalarArgs arrayArgs resultId outputs pres posts body next ihBody ihNext =>
    simp only [ArrFlow.returnExprs] at hNo
    intro st' r h
    rw [ArrFlow.runAux_call] at h
    cases hCall : runCallAux fuel st scalarArgs arrayArgs resultId outputs body with
    | none => simp [hCall] at h
    | some callSt =>
      exact ihNext hNo fuel callSt st' r (by simpa [hCall, Option.bind] using h)

def ArrFlow.returnsThroughVar (id : Nat) (flow : ArrFlow) : Bool :=
  flow.returnExprs.all (fun e => e == .var id)

theorem ArrFlow.runAux_return_through_var {flow : ArrFlow} (id : Nat)
    (hReturns : flow.returnsThroughVar id = true)
    (fuel : Nat) (st st' : ArrState) (result : Nat)
    (hRun : flow.runAux fuel st = some (st', some result)) : st'.1 id = result := by
  induction flow generalizing fuel st st' result with
  | ret value =>
    have hValue : value = .var id := by
      simpa [ArrFlow.returnsThroughVar, ArrFlow.returnExprs] using hReturns
    subst value
    simp only [ArrFlow.runAux] at hRun
    cases hRun
    rfl
  | cont => simp [ArrFlow.runAux] at hRun
  | unreachable => simp [ArrFlow.runAux] at hRun
  | bind var value next ih =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs] at hReturns
    exact ih hReturns fuel (updateEnv st.1 var (value.eval st), st.2) st' result
      (by simpa [ArrFlow.runAux] using hRun)
  | branch guard yes no ihYes ihNo =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs, List.all_append, Bool.and_eq_true] at hReturns
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · exact ihYes hReturns.1 fuel st st' result hRun
    · exact ihNo hReturns.2 fuel st st' result hRun
  | ifJoin guard yes no next ihYes ihNo ihNext =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs, List.all_append, Bool.and_eq_true] at hReturns
    rcases hReturns with ⟨⟨hRY, hRN⟩, hRNext⟩
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · cases hYesRun : yes.runAux fuel st with
      | none => simp [hYesRun] at hRun
      | some p => rcases p with ⟨stY, retY⟩; cases retY with
        | some y =>
          have hEq : (stY, some y) = (st', some result) := by simpa [hYesRun] using hRun
          have hState : stY = st' := congrArg Prod.fst hEq
          have hVal : y = result := Option.some.inj (congrArg Prod.snd hEq)
          subst st'
          subst result
          exact ihYes hRY fuel st stY y hYesRun
        | none => exact ihNext hRNext fuel stY st' result (by simpa [hYesRun] using hRun)
    · cases hNoRun : no.runAux fuel st with
      | none => simp [hNoRun] at hRun
      | some p => rcases p with ⟨stN, retN⟩; cases retN with
        | some y =>
          have hEq : (stN, some y) = (st', some result) := by simpa [hNoRun] using hRun
          have hState : stN = st' := congrArg Prod.fst hEq
          have hVal : y = result := Option.some.inj (congrArg Prod.snd hEq)
          subst st'
          subst result
          exact ihNo hRN fuel st stN y hNoRun
        | none => exact ihNext hRNext fuel stN st' result (by simpa [hNoRun] using hRun)
  | whileLoop guard invs measure body updates arrUpdates next ihBody ihNext =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs, List.all_append, Bool.and_eq_true] at hReturns
    rcases hReturns with ⟨hRBody, hRNext⟩
    simp only [ArrFlow.runAux] at hRun
    cases hLoopRun : runArrWhile guard (body.runAux fuel) updates arrUpdates
        (measure.eval st + 1) st with
    | none => simp [hLoopRun] at hRun
    | some p => rcases p with ⟨stLoop, retLoop⟩; cases retLoop with
      | some v =>
        have hRetBody : ∃ stB, body.runAux fuel stB = some (stLoop, some v) :=
          runArrWhile_returns_body guard (body.runAux fuel) updates arrUpdates
            (measure.eval st + 1) st stLoop v hLoopRun
        rcases hRetBody with ⟨stB, hBodyRun⟩
        have hBodyEq : stLoop.1 id = v := ihBody hRBody fuel stB stLoop v hBodyRun
        have hEq : (stLoop, some v) = (st', some result) := by
          simpa [hLoopRun, Option.bind] using hRun
        have hState : stLoop = st' := congrArg Prod.fst hEq
        have hVal : v = result := Option.some.inj (congrArg Prod.snd hEq)
        subst st'
        subst result
        exact hBodyEq
      | none => exact ihNext hRNext fuel stLoop st' result (by simpa [hLoopRun] using hRun)
  | forRange idx lo hi invs body updates arrUpdates next ihBody ihNext =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs, List.all_append, Bool.and_eq_true] at hReturns
    rcases hReturns with ⟨hRBody, hRNext⟩
    simp only [ArrFlow.runAux] at hRun
    cases hLoopRun : runArrFor idx (body.runAux fuel) updates arrUpdates
        (hi.eval st - lo.eval st) (updateEnv st.1 idx (lo.eval st), st.2) with
    | none => simp [hLoopRun] at hRun
    | some p => rcases p with ⟨stLoop, retLoop⟩; cases retLoop with
      | some v =>
        have hRetBody : ∃ stB, body.runAux fuel stB = some (stLoop, some v) :=
          runArrFor_returns_body idx (body.runAux fuel) updates arrUpdates
            (hi.eval st - lo.eval st) (updateEnv st.1 idx (lo.eval st), st.2) stLoop v hLoopRun
        rcases hRetBody with ⟨stB, hBodyRun⟩
        have hBodyEq : stLoop.1 id = v := ihBody hRBody fuel stB stLoop v hBodyRun
        have hEq : (stLoop, some v) = (st', some result) := by
          simpa [hLoopRun, Option.bind] using hRun
        have hState : stLoop = st' := congrArg Prod.fst hEq
        have hVal : v = result := Option.some.inj (congrArg Prod.snd hEq)
        subst st'
        subst result
        exact hBodyEq
      | none => exact ihNext hRNext fuel stLoop st' result (by simpa [hLoopRun] using hRun)
  | obligations goals next ih | assert goals next ih =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs] at hReturns
    exact ih hReturns fuel st st' result (by simpa [ArrFlow.runAux] using hRun)
  | arrayInit arrId elems next ih =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs] at hReturns
    exact ih hReturns fuel (st.1, updateArrEnv st.2 arrId
      { len := (elems.map (·.eval st)).length, data := fun k => (elems.map (·.eval st))[k]?.getD 0 })
      st' result (by simpa [ArrFlow.runAux] using hRun)
  | arrayRead dstId arrId idx next ih =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs] at hReturns
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · exact ih hReturns fuel (updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)), st.2) st' result hRun
    · simp at hRun
  | arrayWrite dstArrId srcArrId idx val next ih =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs] at hReturns
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · exact ih hReturns fuel (st.1, updateArrEnv st.2 dstArrId ((st.2 srcArrId).write (idx.eval st) (val.eval st)))
        st' result hRun
    · simp at hRun
  | arraySwap dstArrId srcArrId i j next ih =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs] at hReturns
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · exact ih hReturns fuel (st.1, updateArrEnv st.2 dstArrId ((st.2 srcArrId).swap (i.eval st) (j.eval st)))
        st' result hRun
    · simp at hRun
  | arrayCopy dstArrId srcArrId next ih =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs] at hReturns
    exact ih hReturns fuel (st.1, updateArrEnv st.2 dstArrId (st.2 srcArrId)) st' result
      (by simpa [ArrFlow.runAux] using hRun)
  | call callee scalarArgs arrayArgs resultId outputs pres posts body next ihBody ihNext =>
    simp only [ArrFlow.returnsThroughVar, ArrFlow.returnExprs] at hReturns
    rw [ArrFlow.runAux_call] at hRun
    cases hCall : runCallAux fuel st scalarArgs arrayArgs resultId outputs body with
    | none => simp [hCall] at hRun
    | some callSt =>
      exact ihNext hReturns fuel callSt st' result (by simpa [hCall, Option.bind] using hRun)

private theorem runArrWhile_congr (g : ArrProp) (r1 r2 : ArrState → Option (ArrState × Option Nat))
    (hR : ∀ s, r1 s = r2 s) (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (fuel : Nat) (st : ArrState) :
    runArrWhile g r1 updates arrUpdates fuel st = runArrWhile g r2 updates arrUpdates fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ f ih =>
    simp only [runArrWhile]
    split
    · rw [hR st]
      cases r2 st with
      | none => rfl
      | some p => rcases p with ⟨st', r⟩; cases r with | none => exact ih _ | some _ => rfl
    · rfl

private theorem runArrFor_congr (idx : Nat) (r1 r2 : ArrState → Option (ArrState × Option Nat))
    (hR : ∀ s, r1 s = r2 s) (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (steps : Nat) (st : ArrState) :
    runArrFor idx r1 updates arrUpdates steps st = runArrFor idx r2 updates arrUpdates steps st := by
  induction steps generalizing st with
  | zero => rfl
  | succ s ih =>
    simp only [runArrFor, hR st]
    cases r2 st with
    | none => rfl
    | some p => rcases p with ⟨st', r⟩; cases r with | none => exact ih _ | some _ => rfl

theorem ArrFlow.erase_preserves_run (fuel : Nat) (st : ArrState) (flow : ArrFlow) :
    flow.erase.runAux fuel st = flow.runAux fuel st := by
  induction flow generalizing st with
  | ret _ | cont | unreachable => rfl
  | bind _ _ _ ih => exact ih _
  | branch g yes no ihY ihN =>
    simp only [ArrFlow.erase, ArrFlow.runAux]
    split
    · exact ihY st
    · exact ihN st
  | ifJoin g yes no next ihY ihN ihNext =>
    simp only [ArrFlow.erase, ArrFlow.runAux]
    split
    · rw [ihY st]
      cases yes.runAux fuel st with
      | none => rfl
      | some p => rcases p with ⟨st', r⟩; cases r with | none => exact ihNext st' | some _ => rfl
    · rw [ihN st]
      cases no.runAux fuel st with
      | none => rfl
      | some p => rcases p with ⟨st', r⟩; cases r with | none => exact ihNext st' | some _ => rfl
  | whileLoop g _ m b u au next ihB ihN =>
    simp only [ArrFlow.erase, ArrFlow.runAux]
    rw [runArrWhile_congr g _ _ ihB u au (m.eval st + 1) st]
    cases runArrWhile g (b.runAux fuel) u au (m.eval st + 1) st with
    | none => rfl
    | some p => rcases p with ⟨st', r⟩; cases r with | none => exact ihN st' | some _ => rfl
  | forRange idx lo hi _ b u au next ihB ihN =>
    simp only [ArrFlow.erase, ArrFlow.runAux]
    rw [runArrFor_congr idx _ _ ihB u au _ _]
    cases runArrFor idx (b.runAux fuel) u au (hi.eval st - lo.eval st) (updateEnv st.1 idx (lo.eval st), st.2) with
    | none => rfl
    | some p => rcases p with ⟨st', r⟩; cases r with | none => exact ihN st' | some _ => rfl
  | obligations _ _ ih | assert _ _ ih | arrayInit _ _ _ ih | arrayCopy _ _ _ ih => exact ih _
  | arrayRead _ _ _ _ ih | arrayWrite _ _ _ _ _ ih | arraySwap _ _ _ _ _ ih =>
    simp only [ArrFlow.erase, ArrFlow.runAux]
    split <;> first | exact ih _ | rfl
  | call _ scalarArgs arrayArgs resultId outputs _ _ body next ihBody ihNext =>
    simp only [ArrFlow.erase, ArrFlow.runAux]
    rw [ihBody (arrCallInputState scalarArgs arrayArgs st)]
    cases hBody : body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) with
    | none => rfl
    | some result =>
      rcases result with ⟨calleeSt, ret⟩
      cases ret with
      | none => exact ihNext st
      | some value => exact ihNext (arrCallOutputState resultId outputs value st calleeSt)

theorem arrBounds_refines_byteCollection {facts : List ArrProp} {idx : ArrExpr} {arrId : Nat}
    {st : ArrState} (collection : ByteCollection) (column : Fin collection.fields)
    (hLen : (st.2 arrId).len = collection.length)
    (hPrv : proveArrPoint facts (.lt idx (.arrLen arrId)) = true)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    collection.cellOffset (idx.eval st) column <
      (collection.layout.encodeBytes collection.length collection.fields (fun _ _ => 0)).length := by
  have hLt : idx.eval st < (st.2 arrId).len := proveArrPoint_sound facts _ st hPrv hValid
  rw [hLen] at hLt
  rw [CollectionLayout.encodeBytes_length]
  exact collectionSlot_fits collection.valid hLt column.isLt

/-! ### Decidable Guards, Framing, and Proof-Carrying `ArrAccepted` -/

/-! `ArrAccepted` return nodes carry semantic entailment evidence directly. -/
def ArrFactsEntails (facts : List ArrProp) (goal : ArrProp) : Prop :=
  ∀ st, (∀ f ∈ facts, f.Holds st) → goal.Holds st

/-- Optional semantic evidence supplied by an enclosing companion driver. -/
structure ArrSemanticEvidence (facts : List ArrProp) (goal : ArrProp) : Type where
  entails : ArrFactsEntails facts goal

structure ArrSemanticPostEvidence (facts : List ArrProp) (goals : List ArrProp) : Type where
  entails : ∀ g ∈ goals, ArrFactsEntails facts g

abbrev ArrEvidenceProvider :=
  (facts : List ArrProp) → (goal : ArrProp) → Option (ArrSemanticEvidence facts goal)

private def collectArrReturnEvidence (provider : ArrEvidenceProvider)
    (facts : List ArrProp) : (goals : List ArrProp) →
      Option (ArrSemanticPostEvidence facts goals)
  | [] => some ⟨by intro g hg; simp at hg⟩
  | goal :: goals =>
    let head : Option (ArrSemanticEvidence facts goal) :=
      if hAuto : proveArrPoint facts goal = true then
        some ⟨fun st hValid => proveArrPoint_sound facts goal st hAuto hValid⟩
      else provider facts goal
    match head, collectArrReturnEvidence provider facts goals with
    | some hGoal, some hGoals =>
      some ⟨by
        intro g hg
        rcases List.mem_cons.mp hg with hHead | hTail
        · cases hHead
          exact hGoal.entails
        · exact hGoals.entails g hTail⟩
    | _, _ => none

private def collectMappedArrEvidence (provider : ArrEvidenceProvider)
    (facts : List ArrProp) {α : Type} (items : List α) (goal : α → ArrProp) :
    Option (PLift (∀ item ∈ items, ArrFactsEntails facts (goal item))) :=
  match items with
  | [] => some ⟨by intro item hItem; simp at hItem⟩
  | item :: rest =>
      match collectArrReturnEvidence provider facts [goal item],
          collectMappedArrEvidence provider facts rest goal with
      | some head, some tail =>
          some ⟨by
            intro candidate hMem
            rcases List.mem_cons.mp hMem with hHead | hTail
            · cases hHead
              exact head.entails (goal item) (by simp)
            · exact tail.down candidate hTail⟩
      | _, _ => none

def ArrProp.isDecidable : ArrProp → Bool
  | .tt | .ff | .eq _ _ | .ne _ _ | .le _ _ | .lt _ _ => true
  | .not a => a.isDecidable
  | .and a b | .or a b | .imp a b => a.isDecidable && b.isDecidable
  | .forallRange _ _ _ _ | .perm _ _ => false

theorem ArrProp.evalBool_eq_true_iff (p : ArrProp) (st : ArrState) (hDec : p.isDecidable = true) :
    p.evalBool st = true ↔ p.Holds st := by
  induction p with
  | tt => simp [ArrProp.evalBool, ArrProp.Holds]
  | ff => simp [ArrProp.evalBool, ArrProp.Holds]
  | eq a b => simp [ArrProp.evalBool, ArrProp.Holds]
  | ne a b => simp [ArrProp.evalBool, ArrProp.Holds]
  | le a b => simp [ArrProp.evalBool, ArrProp.Holds]
  | lt a b => simp [ArrProp.evalBool, ArrProp.Holds]
  | not a ih =>
    simp only [ArrProp.isDecidable] at hDec
    simp only [ArrProp.evalBool, ArrProp.Holds, Bool.not_eq_true']
    rw [← ih hDec]
    cases a.evalBool st <;> simp
  | and a b iha ihb =>
    simp only [ArrProp.isDecidable, Bool.and_eq_true] at hDec
    simp [ArrProp.evalBool, ArrProp.Holds, iha hDec.1, ihb hDec.2]
  | or a b iha ihb =>
    simp only [ArrProp.isDecidable, Bool.and_eq_true] at hDec
    simp [ArrProp.evalBool, ArrProp.Holds, iha hDec.1, ihb hDec.2]
  | imp a b iha ihb =>
    simp only [ArrProp.isDecidable, Bool.and_eq_true] at hDec
    simp only [ArrProp.evalBool, ArrProp.Holds, Bool.or_eq_true, Bool.not_eq_true']
    rw [← iha hDec.1, ← ihb hDec.2]
    cases a.evalBool st <;> simp
  | forallRange _ _ _ _ | perm _ _ => simp [ArrProp.isDecidable] at hDec

mutual
def ArrTerm.avoidsArr (a : Nat) : ArrTerm → Bool
  | .var id => id != a
  | .store base idx val => base.avoidsArr a && idx.avoidsArr a && val.avoidsArr a
  | .swapTerm base i j => base.avoidsArr a && i.avoidsArr a && j.avoidsArr a

def ArrExpr.avoidsArr (a : Nat) : ArrExpr → Bool
  | .var _ | .const _ => true
  | .arrLen arr => arr != a
  | .select arr idx => arr.avoidsArr a && idx.avoidsArr a
  | .add x y | .sub x y | .min x y | .max x y => x.avoidsArr a && y.avoidsArr a
  | .mulConst _ e => e.avoidsArr a
end

def ArrProp.avoidsArr (a : Nat) : ArrProp → Bool
  | .tt | .ff => true
  | .eq x y | .ne x y | .le x y | .lt x y => x.avoidsArr a && y.avoidsArr a
  | .not x => x.avoidsArr a
  | .and x y | .or x y | .imp x y => x.avoidsArr a && y.avoidsArr a
  | .forallRange _ lo hi body => lo.avoidsArr a && hi.avoidsArr a && body.avoidsArr a
  | .perm x y => x != a && y != a

private theorem ArrTerm.eval_congr_arr {a : Nat} {t : ArrTerm} (hAv : t.avoidsArr a = true)
    {env : Env} {ae1 ae2 : ArrEnv} (hEq : ∀ k, k ≠ a → ae1 k = ae2 k) :
    t.eval (env, ae1) = t.eval (env, ae2) := by
  cases t with
  | var id =>
    simp only [ArrTerm.avoidsArr, bne_iff_ne] at hAv
    exact hEq id hAv
  | store base idx val =>
    simp only [ArrTerm.avoidsArr, Bool.and_eq_true] at hAv
    simp only [ArrTerm.eval]
    rw [ArrTerm.eval_congr_arr hAv.1.1 hEq, eval_congr_arr_expr hAv.1.2 hEq, eval_congr_arr_expr hAv.2 hEq]
  | swapTerm base i j =>
    simp only [ArrTerm.avoidsArr, Bool.and_eq_true] at hAv
    simp only [ArrTerm.eval]
    rw [ArrTerm.eval_congr_arr hAv.1.1 hEq, eval_congr_arr_expr hAv.1.2 hEq, eval_congr_arr_expr hAv.2 hEq]
where
  eval_congr_arr_expr {a : Nat} {e : ArrExpr} (hAv : e.avoidsArr a = true)
      {env : Env} {ae1 ae2 : ArrEnv} (hEq : ∀ k, k ≠ a → ae1 k = ae2 k) :
      e.eval (env, ae1) = e.eval (env, ae2) := by
    cases e with
    | var _ | const _ => rfl
    | arrLen arr =>
      simp only [ArrExpr.avoidsArr, bne_iff_ne] at hAv
      simp only [ArrExpr.eval, hEq arr hAv]
    | select arr idx =>
      simp only [ArrExpr.avoidsArr, Bool.and_eq_true] at hAv
      simp only [ArrExpr.eval]
      rw [ArrTerm.eval_congr_arr hAv.1 hEq, eval_congr_arr_expr hAv.2 hEq]
    | add x y | sub x y | min x y | max x y =>
      simp only [ArrExpr.avoidsArr, Bool.and_eq_true] at hAv
      simp only [ArrExpr.eval]
      rw [eval_congr_arr_expr hAv.1 hEq, eval_congr_arr_expr hAv.2 hEq]
    | mulConst _ e' =>
      simp only [ArrExpr.avoidsArr] at hAv
      simp only [ArrExpr.eval]
      rw [eval_congr_arr_expr hAv hEq]

theorem ArrProp.holds_congr_arr {a : Nat} {p : ArrProp} (hAv : p.avoidsArr a = true)
    {env : Env} {ae1 ae2 : ArrEnv} (hEq : ∀ k, k ≠ a → ae1 k = ae2 k) :
    p.Holds (env, ae1) ↔ p.Holds (env, ae2) := by
  induction p generalizing env with
  | tt | ff => rfl
  | perm x y =>
    simp only [ArrProp.avoidsArr, Bool.and_eq_true, bne_iff_ne] at hAv
    simp only [ArrProp.Holds, hEq x hAv.1, hEq y hAv.2]
  | eq x y | ne x y | le x y | lt x y =>
    simp only [ArrProp.avoidsArr, Bool.and_eq_true] at hAv
    simp only [ArrProp.Holds, ArrTerm.eval_congr_arr.eval_congr_arr_expr hAv.1 hEq,
      ArrTerm.eval_congr_arr.eval_congr_arr_expr hAv.2 hEq]
  | not x ih => exact not_congr (ih hAv)
  | and x y ihx ihy =>
    simp only [ArrProp.avoidsArr, Bool.and_eq_true] at hAv
    exact and_congr (ihx hAv.1) (ihy hAv.2)
  | or x y ihx ihy =>
    simp only [ArrProp.avoidsArr, Bool.and_eq_true] at hAv
    exact or_congr (ihx hAv.1) (ihy hAv.2)
  | imp x y ihx ihy =>
    simp only [ArrProp.avoidsArr, Bool.and_eq_true] at hAv
    exact imp_congr (ihx hAv.1) (ihy hAv.2)
  | forallRange k lo hi body ih =>
    simp only [ArrProp.avoidsArr, Bool.and_eq_true] at hAv
    have hLo := ArrTerm.eval_congr_arr.eval_congr_arr_expr (env := env) hAv.1.1 hEq
    have hHi := ArrTerm.eval_congr_arr.eval_congr_arr_expr (env := env) hAv.1.2 hEq
    constructor
    · intro h idx hL hH
      rw [← hLo] at hL; rw [← hHi] at hH
      exact (ih hAv.2).mp (h idx hL hH)
    · intro h idx hL hH
      rw [hLo] at hL; rw [hHi] at hH
      exact (ih hAv.2).mpr (h idx hL hH)

def ArrFlow.assignedVars : ArrFlow → List Nat
  | .ret _ | .cont | .unreachable => []
  | .bind id _ next | .arrayRead id _ _ next => id :: next.assignedVars
  | .branch _ yes no => yes.assignedVars ++ no.assignedVars
  | .ifJoin _ yes no next => yes.assignedVars ++ no.assignedVars ++ next.assignedVars
  | .whileLoop _ _ _ body updates _ next =>
    body.assignedVars ++ updates.map Prod.fst ++ next.assignedVars
  | .forRange idx _ _ _ body updates _ next =>
    idx :: body.assignedVars ++ updates.map Prod.fst ++ next.assignedVars
  | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next => next.assignedVars
  | .call _ scalarArgs _ resultId _ _ _ body next =>
    resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars ++ next.assignedVars)

def ArrFlow.assignedArrs : ArrFlow → List Nat
  | .ret _ | .cont | .unreachable => []
  | .bind _ _ next | .arrayRead _ _ _ next
  | .obligations _ next | .assert _ next => next.assignedArrs
  | .branch _ yes no => yes.assignedArrs ++ no.assignedArrs
  | .ifJoin _ yes no next => yes.assignedArrs ++ no.assignedArrs ++ next.assignedArrs
  | .whileLoop _ _ _ body _ arrUpdates next =>
    body.assignedArrs ++ arrUpdates.map Prod.fst ++ next.assignedArrs
  | .forRange _ _ _ _ body _ arrUpdates next =>
    body.assignedArrs ++ arrUpdates.map Prod.fst ++ next.assignedArrs
  | .arrayInit arrId _ next | .arrayWrite arrId _ _ _ next | .arraySwap arrId _ _ _ next
  | .arrayCopy arrId _ next =>
    arrId :: next.assignedArrs
  | .call _ _ arrayArgs _ outputs _ _ body next =>
    arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst ++ next.assignedArrs

def filterArrAvoidsVars (vars : List Nat) (facts : List ArrProp) : List ArrProp :=
  facts.filter (fun p => vars.all (fun v => p.avoidsVar v))

def filterArrAvoidsArrs (arrs : List Nat) (facts : List ArrProp) : List ArrProp :=
  facts.filter (fun p => arrs.all (fun a => p.avoidsArr a))

private theorem filterArrAvoidsVars_holds_step {v : Nat} {f : ArrProp} (hAv : f.avoidsVar v = true)
    {env1 env2 : Env} {aenv : ArrEnv} (hEq : ∀ k, k ≠ v → env1 k = env2 k) :
    f.Holds (env1, aenv) → f.Holds (env2, aenv) :=
  (ArrProp.holds_congr_var hAv hEq).mp

private theorem filterArrAvoidsVars_holds {vars : List Nat} {facts : List ArrProp}
    {env1 env2 : Env} {aenv : ArrEnv}
    (hValid : ∀ f ∈ facts, f.Holds (env1, aenv))
    (hEq : ∀ k, k ∉ vars → env1 k = env2 k) :
    ∀ f ∈ filterArrAvoidsVars vars facts, f.Holds (env2, aenv) := by
  intro f hf
  simp only [filterArrAvoidsVars, List.mem_filter, List.all_eq_true] at hf
  have h1 := hValid f hf.1
  have hVars := hf.2
  clear hValid hf
  induction vars generalizing env1 env2 with
  | nil =>
    have hE : env1 = env2 := funext fun k => hEq k (by simp)
    simpa [hE] using h1
  | cons v vs ih =>
    have hAvV : f.avoidsVar v = true := hVars v List.mem_cons_self
    let envMid : Env := fun k => if k = v then env2 k else env1 k
    have h1' : f.Holds (envMid, aenv) :=
      (ArrProp.holds_congr_var hAvV (fun k hk => by simp [envMid, hk])).mp h1
    exact ih (fun k hk => by
        by_cases hkv : k = v
        · subst hkv; simp [envMid]
        · simp [envMid, hkv, hEq k (by simp [List.mem_cons, hkv, hk])])
      h1' (fun x hx => hVars x (List.mem_cons_of_mem _ hx))

private def selectIndicesOf (arrId : Nat) (facts : List ArrProp) : List ArrExpr :=
  ((facts.flatMap propKeys).eraseDups).filterMap fun k =>
    match k with
    | .sel (.var a) j => if a == arrId then some j else none
    | _ => none

def disjointWriteFacts (dstArrId srcArrId : Nat) (idx : ArrExpr) (facts : List ArrProp) : List ArrProp :=
  (selectIndicesOf srcArrId facts).filterMap fun j =>
    if j.avoidsArr dstArrId && proveArrPoint facts (.ne idx j) then
      some (.eq (.select (.var dstArrId) j) (.select (.var srcArrId) j))
    else none

theorem disjointWriteFacts_holds {dstArrId srcArrId : Nat} {idx val : ArrExpr} {facts : List ArrProp}
    {st : ArrState} (hNe : dstArrId ≠ srcArrId) (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ disjointWriteFacts dstArrId srcArrId idx facts,
      f.Holds (st.1, updateArrEnv st.2 dstArrId ((st.2 srcArrId).write (idx.eval st) (val.eval st))) := by
  intro f hf
  simp only [disjointWriteFacts, List.mem_filterMap] at hf
  obtain ⟨j, _, hSome⟩ := hf
  split at hSome
  · next hCond =>
    cases hSome
    simp only [Bool.and_eq_true] at hCond
    have hNeIdx := proveArrPoint_sound facts (.ne idx j) st hCond.2 hValid
    have hJ := ArrTerm.eval_congr_arr.eval_congr_arr_expr (env := st.1)
      (ae1 := updateArrEnv st.2 dstArrId ((st.2 srcArrId).write (idx.eval st) (val.eval st))) (ae2 := st.2)
      hCond.1 (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
    simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateArrEnv, ↓reduceIte, hNe.symm]
    rw [hJ]
    simp [ArrVal.write, Ne.symm hNeIdx]
  · simp at hSome

def disjointSwapFacts (dstArrId srcArrId : Nat) (i j : ArrExpr) (facts : List ArrProp) : List ArrProp :=
  (selectIndicesOf srcArrId facts).filterMap fun k =>
    if k.avoidsArr dstArrId && proveArrPoint facts (.and (.ne k i) (.ne k j)) then
      some (.eq (.select (.var dstArrId) k) (.select (.var srcArrId) k))
    else none

theorem disjointSwapFacts_holds {dstArrId srcArrId : Nat} {i j : ArrExpr} {facts : List ArrProp}
    {st : ArrState} (hNe : dstArrId ≠ srcArrId) (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ disjointSwapFacts dstArrId srcArrId i j facts,
      f.Holds (st.1, updateArrEnv st.2 dstArrId ((st.2 srcArrId).swap (i.eval st) (j.eval st))) := by
  intro f hf
  simp only [disjointSwapFacts, List.mem_filterMap] at hf
  obtain ⟨k, _, hSome⟩ := hf
  split at hSome
  · next hCond =>
    cases hSome
    simp only [Bool.and_eq_true] at hCond
    have hNeIJ := proveArrPoint_sound facts (.and (.ne k i) (.ne k j)) st hCond.2 hValid
    have hK := ArrTerm.eval_congr_arr.eval_congr_arr_expr (env := st.1)
      (ae1 := updateArrEnv st.2 dstArrId ((st.2 srcArrId).swap (i.eval st) (j.eval st))) (ae2 := st.2)
      hCond.1 (fun x hx => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
    simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateArrEnv, ↓reduceIte, hNe.symm]
    rw [hK]
    have h1 : k.eval st ≠ i.eval st := hNeIJ.1
    have h2 : k.eval st ≠ j.eval st := hNeIJ.2
    simp [ArrVal.swap, h1, h2]
  · simp at hSome

private theorem applyArrScalarUpdates_eq_of_not_mem (updates : List (Nat × ArrExpr)) (st : ArrState)
    (v : Nat) (hv : v ∉ updates.map Prod.fst) :
    applyArrScalarUpdates updates st v = st.1 v := by
  unfold applyArrScalarUpdates
  split
  · next p hp =>
    have hMem := List.mem_of_find?_eq_some hp
    obtain ⟨⟨id, e⟩, hIn, hEq⟩ := List.mem_map.mp hMem
    have hId : id = v := by
      have hF := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat => q.1 == v) hp)
      cases hEq; exact hF
    exact False.elim (hv (hId ▸ List.mem_map_of_mem (f := Prod.fst) hIn))
  · rfl

private theorem applyArrEnvUpdates_eq_of_not_mem (arrUpdates : List (Nat × Nat)) (aenv : ArrEnv)
    (a : Nat) (ha : a ∉ arrUpdates.map Prod.fst) :
    applyArrEnvUpdates arrUpdates aenv a = aenv a := by
  unfold applyArrEnvUpdates
  split
  · next p hp =>
    have hEq := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat => q.1 == a) hp)
    have hMem := List.mem_of_find?_eq_some hp
    exact False.elim (ha (hEq ▸ List.mem_map_of_mem (f := Prod.fst) hMem))
  · rfl

private theorem runArrWhile_preserves (g : ArrProp) (runBody : ArrState → Option (ArrState × Option Nat))
    (bVars bArrs : List Nat)
    (hBody : ∀ s s' r, runBody s = some (s', r) →
      (∀ v, v ∉ bVars → s.1 v = s'.1 v) ∧ (∀ a, a ∉ bArrs → s.2 a = s'.2 a))
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (fuel : Nat) (st st' : ArrState) (r : Option Nat)
    (hRun : runArrWhile g runBody updates arrUpdates fuel st = some (st', r)) :
    (∀ v, v ∉ bVars ++ updates.map Prod.fst → st.1 v = st'.1 v) ∧
    (∀ a, a ∉ bArrs ++ arrUpdates.map Prod.fst → st.2 a = st'.2 a) := by
  induction fuel generalizing st with
  | zero => simp [runArrWhile] at hRun; obtain ⟨rfl, _⟩ := hRun; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ f ihF =>
    simp only [runArrWhile] at hRun
    split at hRun
    · cases hB : runBody st with
      | none => simp [hB] at hRun
      | some q =>
        rcases q with ⟨stB, rB⟩
        obtain ⟨hBV, hBA⟩ := hBody st stB rB hB
        cases rB with
        | some vB =>
          simp [hB] at hRun; obtain ⟨rfl, _⟩ := hRun
          exact ⟨fun v hv => hBV v (fun h => hv (List.mem_append_left _ h)),
                 fun a ha => hBA a (fun h => ha (List.mem_append_left _ h))⟩
        | none =>
          simp [hB] at hRun
          obtain ⟨hFV, hFA⟩ := ihF _ hRun
          exact ⟨fun v hv =>
            (hBV v (fun h => hv (List.mem_append_left _ h))).trans
              ((applyArrScalarUpdates_eq_of_not_mem updates stB v
                (fun h => hv (List.mem_append_right _ h))).symm.trans (hFV v hv)),
            fun a ha =>
            (hBA a (fun h => ha (List.mem_append_left _ h))).trans
              ((applyArrEnvUpdates_eq_of_not_mem arrUpdates stB.2 a
                (fun h => ha (List.mem_append_right _ h))).symm.trans (hFA a ha))⟩
    · obtain ⟨rfl, _⟩ := hRun; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem runArrFor_preserves (idx : Nat) (runBody : ArrState → Option (ArrState × Option Nat))
    (bVars bArrs : List Nat)
    (hBody : ∀ s s' r, runBody s = some (s', r) →
      (∀ v, v ∉ bVars → s.1 v = s'.1 v) ∧ (∀ a, a ∉ bArrs → s.2 a = s'.2 a))
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (steps : Nat) (st st' : ArrState) (r : Option Nat)
    (hRun : runArrFor idx runBody updates arrUpdates steps st = some (st', r)) :
    (∀ v, v ∉ idx :: (bVars ++ updates.map Prod.fst) → st.1 v = st'.1 v) ∧
    (∀ a, a ∉ bArrs ++ arrUpdates.map Prod.fst → st.2 a = st'.2 a) := by
  induction steps generalizing st with
  | zero => simp [runArrFor] at hRun; obtain ⟨rfl, _⟩ := hRun; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ s ihS =>
    simp only [runArrFor] at hRun
    cases hB : runBody st with
    | none => simp [hB] at hRun
    | some q =>
      rcases q with ⟨stB, rB⟩
      obtain ⟨hBV, hBA⟩ := hBody st stB rB hB
      cases rB with
      | some vB =>
        simp [hB] at hRun; obtain ⟨rfl, _⟩ := hRun
        exact ⟨fun v hv => hBV v (fun h => hv (List.mem_cons_of_mem _ (List.mem_append_left _ h))),
               fun a ha => hBA a (fun h => ha (List.mem_append_left _ h))⟩
      | none =>
        simp [hB] at hRun
        obtain ⟨hFV, hFA⟩ := ihS _ hRun
        let upd := (idx, ArrExpr.add (.var idx) (.const 1)) :: updates
        exact ⟨fun v hv =>
          have hNe : v ≠ idx := fun h => hv (by simp [h])
          have hNotUpd : v ∉ upd.map Prod.fst := by
            simp only [upd, List.map_cons, List.mem_cons, not_or]
            exact ⟨hNe, fun h => hv (by simp [h])⟩
          (hBV v (fun h => hv (List.mem_cons_of_mem _ (List.mem_append_left _ h)))).trans
            ((applyArrScalarUpdates_eq_of_not_mem upd stB v hNotUpd).symm.trans (hFV v hv)),
          fun a ha =>
            (hBA a (fun h => ha (List.mem_append_left _ h))).trans
              ((applyArrEnvUpdates_eq_of_not_mem arrUpdates stB.2 a
                (fun h => ha (List.mem_append_right _ h))).symm.trans (hFA a ha))⟩

private theorem ArrFlow.runAux_preserves_unassigned (fuel : Nat) (st st' : ArrState)
    (r : Option Nat) (flow : ArrFlow) (hRun : flow.runAux fuel st = some (st', r)) :
    (∀ v, v ∉ flow.assignedVars → st.1 v = st'.1 v) ∧
    (∀ a, a ∉ flow.assignedArrs → st.2 a = st'.2 a) := by
  induction flow generalizing fuel st st' r with
  | ret _ | cont => cases hRun; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | unreachable => simp [ArrFlow.runAux] at hRun
  | bind id value next ih =>
    obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
    exact ⟨fun v hv => by
      have hNe : v ≠ id := fun h => hv (by simp [ArrFlow.assignedVars, h])
      exact (by simp [updateEnv, hNe] : st.1 v = (updateEnv st.1 id (value.eval st)) v).trans
        (hV v (fun h => hv (by simp [ArrFlow.assignedVars, h]))),
      fun a ha => hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))⟩
  | branch g yes no ihY ihN =>
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · obtain ⟨hV, hA⟩ := ihY fuel st st' r hRun
      exact ⟨fun v hv => hV v (fun h => hv (by simp [ArrFlow.assignedVars, h])),
             fun a ha => hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))⟩
    · obtain ⟨hV, hA⟩ := ihN fuel st st' r hRun
      exact ⟨fun v hv => hV v (fun h => hv (by simp [ArrFlow.assignedVars, h])),
             fun a ha => hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))⟩
  | ifJoin g yes no next ihY ihN ihNext =>
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · cases hY : yes.runAux fuel st with
      | none => simp [hY] at hRun
      | some p =>
        rcases p with ⟨st1, r1⟩
        cases r1 with
        | some v1 =>
          simp [hY] at hRun; obtain ⟨rfl, _⟩ := hRun
          obtain ⟨hV, hA⟩ := ihY fuel st st1 (some v1) hY
          exact ⟨fun v hv => hV v (fun h => hv (by simp [ArrFlow.assignedVars, h])),
                 fun a ha => hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))⟩
        | none =>
          simp [hY] at hRun
          obtain ⟨hVY, hAY⟩ := ihY fuel st st1 none hY
          obtain ⟨hVN, hAN⟩ := ihNext fuel st1 st' r hRun
          exact ⟨fun v hv => (hVY v (fun h => hv (by simp [ArrFlow.assignedVars, h]))).trans
                             (hVN v (fun h => hv (by simp [ArrFlow.assignedVars, h]))),
                 fun a ha => (hAY a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))).trans
                             (hAN a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
    · cases hN : no.runAux fuel st with
      | none => simp [hN] at hRun
      | some p =>
        rcases p with ⟨st1, r1⟩
        cases r1 with
        | some v1 =>
          simp [hN] at hRun; obtain ⟨rfl, _⟩ := hRun
          obtain ⟨hV, hA⟩ := ihN fuel st st1 (some v1) hN
          exact ⟨fun v hv => hV v (fun h => hv (by simp [ArrFlow.assignedVars, h])),
                 fun a ha => hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))⟩
        | none =>
          simp [hN] at hRun
          obtain ⟨hVN, hAN⟩ := ihN fuel st st1 none hN
          obtain ⟨hVX, hAX⟩ := ihNext fuel st1 st' r hRun
          exact ⟨fun v hv => (hVN v (fun h => hv (by simp [ArrFlow.assignedVars, h]))).trans
                             (hVX v (fun h => hv (by simp [ArrFlow.assignedVars, h]))),
                 fun a ha => (hAN a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))).trans
                             (hAX a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
  | obligations _ _ ih | assert _ _ ih => exact ih fuel st st' r hRun
  | arrayInit arrId elems next ih =>
    obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
    exact ⟨hV, fun a ha => by
      have hNe : a ≠ arrId := fun h => ha (by simp [ArrFlow.assignedArrs, h])
      exact (by simp [updateArrEnv, hNe] : st.2 a = (updateArrEnv st.2 arrId _) a).trans
        (hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
  | arrayRead dstId arrId idx next ih =>
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
      exact ⟨fun v hv => by
        have hNe : v ≠ dstId := fun h => hv (by simp [ArrFlow.assignedVars, h])
        exact (by simp [updateEnv, hNe] : st.1 v = (updateEnv st.1 dstId _) v).trans
          (hV v (fun h => hv (by simp [ArrFlow.assignedVars, h]))),
        hA⟩
    · simp at hRun
  | arrayWrite dstArrId srcArrId idx val next ih =>
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
      exact ⟨hV, fun a ha => by
        have hNe : a ≠ dstArrId := fun h => ha (by simp [ArrFlow.assignedArrs, h])
        exact (by simp [updateArrEnv, hNe] : st.2 a = (updateArrEnv st.2 dstArrId _) a).trans
          (hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
    · simp at hRun
  | arraySwap dstArrId srcArrId i j next ih =>
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
      exact ⟨hV, fun a ha => by
        have hNe : a ≠ dstArrId := fun h => ha (by simp [ArrFlow.assignedArrs, h])
        exact (by simp [updateArrEnv, hNe] : st.2 a = (updateArrEnv st.2 dstArrId _) a).trans
          (hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
    · simp at hRun
  | arrayCopy dstArrId srcArrId next ih =>
    obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
    exact ⟨hV, fun a ha => by
      have hNe : a ≠ dstArrId := fun h => ha (by simp [ArrFlow.assignedArrs, h])
      exact (by simp [updateArrEnv, hNe] : st.2 a = (updateArrEnv st.2 dstArrId _) a).trans
        (hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
  | whileLoop g _ m body updates arrUpdates next ihB ihN =>
    simp only [ArrFlow.runAux] at hRun
    obtain ⟨⟨st1, r1⟩, hW, hCont⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨hWV, hWA⟩ := runArrWhile_preserves g (body.runAux fuel) body.assignedVars body.assignedArrs
      (ihB fuel) updates arrUpdates (m.eval st + 1) st st1 r1 hW
    cases r1 with
    | some v1 =>
      obtain ⟨rfl, _⟩ := hCont
      exact ⟨fun v hv => hWV v (fun h => hv (by
        simp only [ArrFlow.assignedVars, List.mem_append] at h ⊢; left; exact h)),
             fun a ha => hWA a (fun h => ha (by
        simp only [ArrFlow.assignedArrs, List.mem_append] at h ⊢; left; exact h))⟩
    | none =>
      obtain ⟨hNV, hNA⟩ := ihN fuel st1 st' r hCont
      exact ⟨fun v hv => (hWV v (fun h => hv (by
        simp only [ArrFlow.assignedVars, List.mem_append] at h ⊢; left; exact h))).trans
                         (hNV v (fun h => hv (by
        simp only [ArrFlow.assignedVars, List.mem_append] at h ⊢; right; exact h))),
             fun a ha => (hWA a (fun h => ha (by
        simp only [ArrFlow.assignedArrs, List.mem_append] at h ⊢; left; exact h))).trans
                         (hNA a (fun h => ha (by
        simp only [ArrFlow.assignedArrs, List.mem_append] at h ⊢; right; exact h)))⟩
  | forRange idx lo hi _ body updates arrUpdates next ihB ihN =>
    simp only [ArrFlow.runAux] at hRun
    obtain ⟨⟨st1, r1⟩, hF, hCont⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨hFV, hFA⟩ := runArrFor_preserves idx (body.runAux fuel) body.assignedVars body.assignedArrs
      (ihB fuel) updates arrUpdates (hi.eval st - lo.eval st) (updateEnv st.1 idx (lo.eval st), st.2) st1 r1 hF
    have h0V : ∀ v, v ∉ idx :: (body.assignedVars ++ updates.map Prod.fst) → st.1 v = st1.1 v := by
      intro v hv
      have hNe : v ≠ idx := fun h => hv (by simp [h])
      exact (by simp [updateEnv, hNe] : st.1 v = (updateEnv st.1 idx (lo.eval st)) v).trans (hFV v hv)
    cases r1 with
    | some v1 =>
      cases hCont
      exact ⟨fun v hv => h0V v (fun h => hv (by
        simp only [ArrFlow.assignedVars, List.mem_append, List.mem_cons] at h ⊢
        rcases h with rfl | h1 | h2
        · left; left; left; rfl
        · left; left; right; exact h1
        · left; right; exact h2)),
             fun a ha => hFA a (fun h => ha (by
        simp only [ArrFlow.assignedArrs, List.mem_append] at h ⊢; left; exact h))⟩
    | none =>
      obtain ⟨hNV, hNA⟩ := ihN fuel st1 st' r hCont
      exact ⟨fun v hv => (h0V v (fun h => hv (by
        simp only [ArrFlow.assignedVars, List.mem_append, List.mem_cons] at h ⊢
        rcases h with rfl | h1 | h2
        · left; left; left; rfl
        · left; left; right; exact h1
        · left; right; exact h2))).trans
                         (hNV v (fun h => hv (by simp [ArrFlow.assignedVars, h]))),
             fun a ha => (hFA a (fun h => ha (by
        simp only [ArrFlow.assignedArrs, List.mem_append] at h ⊢; left; exact h))).trans
                         (hNA a (fun h => ha (by
        simp only [ArrFlow.assignedArrs, List.mem_append] at h ⊢; right; exact h)))⟩
  | call callee scalarArgs arrayArgs resultId outputs pres posts body next ihBody ihNext =>
    rw [ArrFlow.runAux_call fuel st callee scalarArgs arrayArgs resultId outputs pres posts body next] at hRun
    cases hCall : ArrFlow.runCallAux fuel st scalarArgs arrayArgs resultId outputs body with
    | none => simp [hCall, Option.bind] at hRun
    | some callSt =>
      have hNextRun : next.runAux fuel callSt = some (st', r) := by
        simpa [hCall, Option.bind] using hRun
      obtain ⟨hNV, hNA⟩ := ihNext fuel callSt st' r hNextRun
      have hCallerV : ∀ v, v ∉ resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars) →
          st.1 v = callSt.1 v := by
        intro v hv
        unfold ArrFlow.runCallAux at hCall
        cases hBodyRun : body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) with
        | none => simp [hBodyRun] at hCall
        | some res =>
          rcases res with ⟨calleeSt, retVal⟩
          cases retVal with
          | none =>
            simp [hBodyRun] at hCall
            cases hCall
            rfl
          | some value =>
            simp [hBodyRun] at hCall
            cases hCall
            have hvParts : v ≠ resultId ∧ v ∉ scalarArgs.map Prod.fst ∧ v ∉ body.assignedVars := by
              simpa [List.mem_cons, List.mem_append] using hv
            have hInput := arrCallInputState_var scalarArgs arrayArgs st v hvParts.2.1
            have ⟨hBodyV, _⟩ := ihBody fuel (arrCallInputState scalarArgs arrayArgs st) calleeSt
              (some value) hBodyRun
            have hOutput := arrCallOutputState_var resultId outputs value st calleeSt v hvParts.1
            exact hInput.symm.trans ((hBodyV v hvParts.2.2).trans hOutput.symm)
      have hCallerA : ∀ a, a ∉ (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst) →
          st.2 a = callSt.2 a := by
        intro a ha
        unfold ArrFlow.runCallAux at hCall
        cases hBodyRun : body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) with
        | none => simp [hBodyRun] at hCall
        | some res =>
          rcases res with ⟨calleeSt, retVal⟩
          cases retVal with
          | none =>
            simp [hBodyRun] at hCall
            cases hCall
            rfl
          | some value =>
            simp [hBodyRun] at hCall
            cases hCall
            have haParts : a ∉ arrayArgs.map Prod.fst ∧ a ∉ body.assignedArrs ∧
                a ∉ outputs.map Prod.fst := by
              simpa [List.mem_append] using ha
            have hInput := arrCallInputState_arr scalarArgs arrayArgs st a haParts.1
            have ⟨_, hBodyA⟩ := ihBody fuel (arrCallInputState scalarArgs arrayArgs st) calleeSt
              (some value) hBodyRun
            have hOutput := arrCallOutputState_arr resultId outputs value st calleeSt a haParts.2.2
            exact hInput.symm.trans ((hBodyA a haParts.2.1).trans hOutput.symm)
      exact ⟨fun v hv => by
        have hNotNext : v ∉ next.assignedVars := by
          intro h; exact hv (by simp [ArrFlow.assignedVars, h])
        have hNotCall : v ∉ resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars) := by
          have hv' : v ∉ resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars ++ next.assignedVars) := by
            simpa [ArrFlow.assignedVars] using hv
          intro h
          have hIncl : v ∈ resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars ++ next.assignedVars) := by
            rcases List.mem_cons.mp h with hEq | hRest
            · exact List.mem_cons.mpr (Or.inl hEq)
            · exact List.mem_cons.mpr (Or.inr (List.mem_append_left _ hRest))
          exact hv' hIncl
        exact (hCallerV v hNotCall).trans (hNV v hNotNext),
        fun a ha => by
          have hNotCall : a ∉ arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst := by
            have ha' : a ∉ arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst ++
                next.assignedArrs := by
              simpa [ArrFlow.assignedArrs, List.append_assoc] using ha
            intro h
            exact ha' (List.mem_append_left _ h)
          have hNotNext : a ∉ next.assignedArrs := by
            intro h; exact ha (by simp [ArrFlow.assignedArrs, h])
          exact (hCallerA a hNotCall).trans (hNA a hNotNext)⟩

/-! ### Array-ID Substitution, Branch Joining, Quantifier Write Preservation, and Loop Substitution -/

mutual
def substArrTermId (src dst : Nat) : ArrTerm → ArrTerm
  | .var id => .var (if id == src then dst else id)
  | .store base idx val =>
    .store (substArrTermId src dst base) (substArrExprId src dst idx) (substArrExprId src dst val)
  | .swapTerm base i j =>
    .swapTerm (substArrTermId src dst base) (substArrExprId src dst i) (substArrExprId src dst j)

def substArrExprId (src dst : Nat) : ArrExpr → ArrExpr
  | .var id => .var id
  | .const n => .const n
  | .arrLen arr => .arrLen (if arr == src then dst else arr)
  | .select arr idx => .select (substArrTermId src dst arr) (substArrExprId src dst idx)
  | .add a b => .add (substArrExprId src dst a) (substArrExprId src dst b)
  | .sub a b => .sub (substArrExprId src dst a) (substArrExprId src dst b)
  | .mulConst c e => .mulConst c (substArrExprId src dst e)
  | .min a b => .min (substArrExprId src dst a) (substArrExprId src dst b)
  | .max a b => .max (substArrExprId src dst a) (substArrExprId src dst b)
end

def substArrId (src dst : Nat) : ArrProp → ArrProp
  | .tt => .tt
  | .ff => .ff
  | .eq a b => .eq (substArrExprId src dst a) (substArrExprId src dst b)
  | .ne a b => .ne (substArrExprId src dst a) (substArrExprId src dst b)
  | .le a b => .le (substArrExprId src dst a) (substArrExprId src dst b)
  | .lt a b => .lt (substArrExprId src dst a) (substArrExprId src dst b)
  | .not a => .not (substArrId src dst a)
  | .and a b => .and (substArrId src dst a) (substArrId src dst b)
  | .or a b => .or (substArrId src dst a) (substArrId src dst b)
  | .imp a b => .imp (substArrId src dst a) (substArrId src dst b)
  | .forallRange k lo hi body =>
    .forallRange k (substArrExprId src dst lo) (substArrExprId src dst hi) (substArrId src dst body)
  | .perm a b => .perm (if a == src then dst else a) (if b == src then dst else b)

private theorem substArrTermId_eval (src dst : Nat) (t : ArrTerm) (st : ArrState)
    (hEq : st.2 dst = st.2 src) :
    (substArrTermId src dst t).eval st = t.eval st := by
  cases t with
  | var id =>
    simp only [substArrTermId, ArrTerm.eval]
    by_cases h : id = src
    · subst h; simp [hEq]
    · simp [beq_false_of_ne h]
  | store base idx val =>
    simp only [substArrTermId, ArrTerm.eval]
    rw [substArrTermId_eval src dst base st hEq, substArrExprId_eval src dst idx st hEq,
      substArrExprId_eval src dst val st hEq]
  | swapTerm base i j =>
    simp only [substArrTermId, ArrTerm.eval]
    rw [substArrTermId_eval src dst base st hEq, substArrExprId_eval src dst i st hEq,
      substArrExprId_eval src dst j st hEq]
where
  substArrExprId_eval (src dst : Nat) (e : ArrExpr) (st : ArrState)
      (hEq : st.2 dst = st.2 src) :
      (substArrExprId src dst e).eval st = e.eval st := by
    cases e with
    | var _ | const _ => rfl
    | arrLen arr =>
      simp only [substArrExprId, ArrExpr.eval]
      by_cases h : arr = src
      · subst h; simp [hEq]
      · simp [beq_false_of_ne h]
    | select arr idx =>
      simp only [substArrExprId, ArrExpr.eval]
      rw [substArrTermId_eval src dst arr st hEq, substArrExprId_eval src dst idx st hEq]
    | add a b =>
      simp only [substArrExprId, ArrExpr.eval]
      rw [substArrExprId_eval src dst a st hEq, substArrExprId_eval src dst b st hEq]
    | sub a b =>
      simp only [substArrExprId, ArrExpr.eval]
      rw [substArrExprId_eval src dst a st hEq, substArrExprId_eval src dst b st hEq]
    | mulConst c e' =>
      simp only [substArrExprId, ArrExpr.eval]
      rw [substArrExprId_eval src dst e' st hEq]
    | min a b =>
      simp only [substArrExprId, ArrExpr.eval]
      rw [substArrExprId_eval src dst a st hEq, substArrExprId_eval src dst b st hEq]
    | max a b =>
      simp only [substArrExprId, ArrExpr.eval]
      rw [substArrExprId_eval src dst a st hEq, substArrExprId_eval src dst b st hEq]

theorem substArrId_holds (src dst : Nat) (p : ArrProp) (st : ArrState)
    (hEq : st.2 dst = st.2 src) :
    (substArrId src dst p).Holds st ↔ p.Holds st := by
  rcases st with ⟨env, aenv⟩
  induction p generalizing env with
  | tt | ff => rfl
  | eq a b | ne a b | le a b | lt a b =>
    simp only [substArrId, ArrProp.Holds,
      substArrTermId_eval.substArrExprId_eval src dst _ (env, aenv) hEq]
  | not a ih => exact not_congr (ih env hEq)
  | and a b iha ihb => exact and_congr (iha env hEq) (ihb env hEq)
  | or a b iha ihb => exact or_congr (iha env hEq) (ihb env hEq)
  | imp a b iha ihb => exact imp_congr (iha env hEq) (ihb env hEq)
  | forallRange k lo hi body ih =>
    simp only [substArrId, ArrProp.Holds,
      substArrTermId_eval.substArrExprId_eval src dst _ (env, aenv) hEq]
    constructor
    · intro h idx hL hH; exact (ih (fun id => if id = k then idx else env id) hEq).mp (h idx hL hH)
    · intro h idx hL hH; exact (ih (fun id => if id = k then idx else env id) hEq).mpr (h idx hL hH)
  | perm a b =>
    simp only [substArrId, ArrProp.Holds]
    have hA : aenv (if a == src then dst else a) = aenv a := by
      by_cases h : a = src
      · subst h; simpa using hEq
      · simp [beq_false_of_ne h]
    have hB : aenv (if b == src then dst else b) = aenv b := by
      by_cases h : b = src
      · subst h; simpa using hEq
      · simp [beq_false_of_ne h]
    rw [hA, hB]

def exprOnlySelectsSrcAtVar (src k : Nat) : ArrExpr → Bool
  | .var _ | .const _ | .arrLen _ => true
  | .select (.var a) idx => (a != src || idx == .var k) && exprOnlySelectsSrcAtVar src k idx
  | .select _ _ => false
  | .add a b | .sub a b | .min a b | .max a b =>
    exprOnlySelectsSrcAtVar src k a && exprOnlySelectsSrcAtVar src k b
  | .mulConst _ e => exprOnlySelectsSrcAtVar src k e

def onlySelectsSrcAtVar (src k : Nat) : ArrProp → Bool
  | .tt | .ff => true
  | .eq a b | .ne a b | .le a b | .lt a b =>
    exprOnlySelectsSrcAtVar src k a && exprOnlySelectsSrcAtVar src k b
  | .not a => onlySelectsSrcAtVar src k a
  | .and a b | .or a b | .imp a b => onlySelectsSrcAtVar src k a && onlySelectsSrcAtVar src k b
  | .forallRange _ _ _ _ => false
  | .perm a b => a != src && b != src

private theorem substArrExprId_onlySelectsSrcAtVar_eval
    {dst src k v idxVal writeVal : Nat} {e : ArrExpr} {env : Env} {aenv aenv' : ArrEnv}
    (hNe : dst ≠ src) (hAv : e.avoidsArr dst = true)
    (hSel : exprOnlySelectsSrcAtVar src k e = true)
    (hEnvK : env k = v) (hVNe : v ≠ idxVal)
    (hOther : ∀ a, a ≠ dst → aenv' a = aenv a)
    (hDst : aenv' dst = (aenv src).write idxVal writeVal) :
    (substArrExprId src dst e).eval (env, aenv') = e.eval (env, aenv) := by
  cases e with
  | var _ | const _ => rfl
  | arrLen a =>
    simp only [ArrExpr.avoidsArr, bne_iff_ne] at hAv
    simp only [substArrExprId, ArrExpr.eval]
    by_cases hS : a = src
    · subst hS; simp [hDst, ArrVal.write]
    · simp [beq_false_of_ne hS, hOther a hAv]
  | select t idx =>
    cases t with
    | var a =>
      simp only [ArrExpr.avoidsArr, ArrTerm.avoidsArr, Bool.and_eq_true, bne_iff_ne] at hAv
      simp only [exprOnlySelectsSrcAtVar, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hSel
      have hIdx := substArrExprId_onlySelectsSrcAtVar_eval hNe hAv.2 hSel.2 hEnvK hVNe hOther hDst
      simp only [substArrExprId, substArrTermId, ArrExpr.eval, ArrTerm.eval]
      rw [hIdx]
      by_cases hS : a = src
      · subst hS
        have hIdxVar : idx = .var k := by
          rcases hSel.1 with h | h
          · contradiction
          · exact h
        subst hIdxVar
        simp [hDst, ArrVal.write, ArrExpr.eval, hEnvK, hVNe]
      · simp [beq_false_of_ne hS, hOther a hAv.1]
    | store _ _ _ | swapTerm _ _ _ => simp [exprOnlySelectsSrcAtVar] at hSel
  | add a b =>
    simp only [ArrExpr.avoidsArr, Bool.and_eq_true] at hAv
    simp only [exprOnlySelectsSrcAtVar, Bool.and_eq_true] at hSel
    simp only [substArrExprId, ArrExpr.eval,
      substArrExprId_onlySelectsSrcAtVar_eval hNe hAv.1 hSel.1 hEnvK hVNe hOther hDst,
      substArrExprId_onlySelectsSrcAtVar_eval hNe hAv.2 hSel.2 hEnvK hVNe hOther hDst]
  | sub a b =>
    simp only [ArrExpr.avoidsArr, Bool.and_eq_true] at hAv
    simp only [exprOnlySelectsSrcAtVar, Bool.and_eq_true] at hSel
    simp only [substArrExprId, ArrExpr.eval,
      substArrExprId_onlySelectsSrcAtVar_eval hNe hAv.1 hSel.1 hEnvK hVNe hOther hDst,
      substArrExprId_onlySelectsSrcAtVar_eval hNe hAv.2 hSel.2 hEnvK hVNe hOther hDst]
  | mulConst c e' =>
    simp only [ArrExpr.avoidsArr] at hAv
    simp only [exprOnlySelectsSrcAtVar] at hSel
    simp only [substArrExprId, ArrExpr.eval,
      substArrExprId_onlySelectsSrcAtVar_eval hNe hAv hSel hEnvK hVNe hOther hDst]
  | min a b =>
    simp only [ArrExpr.avoidsArr, Bool.and_eq_true] at hAv
    simp only [exprOnlySelectsSrcAtVar, Bool.and_eq_true] at hSel
    simp only [substArrExprId, ArrExpr.eval,
      substArrExprId_onlySelectsSrcAtVar_eval hNe hAv.1 hSel.1 hEnvK hVNe hOther hDst,
      substArrExprId_onlySelectsSrcAtVar_eval hNe hAv.2 hSel.2 hEnvK hVNe hOther hDst]
  | max a b =>
    simp only [ArrExpr.avoidsArr, Bool.and_eq_true] at hAv
    simp only [exprOnlySelectsSrcAtVar, Bool.and_eq_true] at hSel
    simp only [substArrExprId, ArrExpr.eval,
      substArrExprId_onlySelectsSrcAtVar_eval hNe hAv.1 hSel.1 hEnvK hVNe hOther hDst,
      substArrExprId_onlySelectsSrcAtVar_eval hNe hAv.2 hSel.2 hEnvK hVNe hOther hDst]

private theorem substArrId_onlySelectsSrcAtVar_holds
    {dst src k v idxVal writeVal : Nat} {p : ArrProp} {env : Env} {aenv aenv' : ArrEnv}
    (hNe : dst ≠ src) (hAv : p.avoidsArr dst = true)
    (hSel : onlySelectsSrcAtVar src k p = true)
    (hEnvK : env k = v) (hVNe : v ≠ idxVal)
    (hOther : ∀ a, a ≠ dst → aenv' a = aenv a)
    (hDst : aenv' dst = (aenv src).write idxVal writeVal) :
    (substArrId src dst p).Holds (env, aenv') ↔ p.Holds (env, aenv) := by
  induction p with
  | tt | ff => rfl
  | eq a b | ne a b | le a b | lt a b =>
    simp only [ArrProp.avoidsArr, Bool.and_eq_true] at hAv
    simp only [onlySelectsSrcAtVar, Bool.and_eq_true] at hSel
    simp only [substArrId, ArrProp.Holds,
      substArrExprId_onlySelectsSrcAtVar_eval hNe hAv.1 hSel.1 hEnvK hVNe hOther hDst,
      substArrExprId_onlySelectsSrcAtVar_eval hNe hAv.2 hSel.2 hEnvK hVNe hOther hDst]
  | not a ih => exact not_congr (ih hAv hSel)
  | and a b iha ihb =>
    simp only [ArrProp.avoidsArr, Bool.and_eq_true] at hAv
    simp only [onlySelectsSrcAtVar, Bool.and_eq_true] at hSel
    exact and_congr (iha hAv.1 hSel.1) (ihb hAv.2 hSel.2)
  | or a b iha ihb =>
    simp only [ArrProp.avoidsArr, Bool.and_eq_true] at hAv
    simp only [onlySelectsSrcAtVar, Bool.and_eq_true] at hSel
    exact or_congr (iha hAv.1 hSel.1) (ihb hAv.2 hSel.2)
  | imp a b iha ihb =>
    simp only [ArrProp.avoidsArr, Bool.and_eq_true] at hAv
    simp only [onlySelectsSrcAtVar, Bool.and_eq_true] at hSel
    exact imp_congr (iha hAv.1 hSel.1) (ihb hAv.2 hSel.2)
  | forallRange _ _ _ _ => simp [onlySelectsSrcAtVar] at hSel
  | perm a b =>
    simp only [ArrProp.avoidsArr, Bool.and_eq_true, bne_iff_ne] at hAv
    simp only [onlySelectsSrcAtVar, Bool.and_eq_true, bne_iff_ne] at hSel
    simp only [substArrId, ArrProp.Holds, beq_false_of_ne hSel.1, beq_false_of_ne hSel.2,
      Bool.false_eq_true, ↓reduceIte, hOther a hAv.1, hOther b hAv.2]

def writePreservesForall (dst src : Nat) (idx : ArrExpr) (facts : List ArrProp) : List ArrProp :=
  facts.filterMap fun f =>
    match f with
    | .forallRange k lo hi body =>
      if (dst != src) && idx.avoidsVar k && lo.avoidsVar k && hi.avoidsVar k &&
          lo.avoidsArr dst && hi.avoidsArr dst && body.avoidsArr dst &&
          onlySelectsSrcAtVar src k body &&
          proveArrScalar (.le lo (.var k) :: .lt (.var k) hi :: filterArrAvoidsVars [k] facts) (.ne (.var k) idx) then
        some (.forallRange k lo hi (substArrId src dst body))
      else none
    | _ => none

theorem writePreservesForall_holds {dst src : Nat} {idx val : ArrExpr} {facts : List ArrProp}
    {st : ArrState} (hNe : dst ≠ src) (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ writePreservesForall dst src idx facts,
      f.Holds (st.1, updateArrEnv st.2 dst ((st.2 src).write (idx.eval st) (val.eval st))) := by
  intro f hf
  simp only [writePreservesForall, List.mem_filterMap] at hf
  obtain ⟨orig, hOrig, hSome⟩ := hf
  cases orig with
  | forallRange k lo hi body =>
    dsimp only at hSome
    split at hSome
    · next hCond =>
      cases hSome
      simp only [Bool.and_eq_true, bne_iff_ne] at hCond
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hIdxV⟩, hLoV⟩, hHiV⟩, hLoA⟩, hHiA⟩, hBodyA⟩, hSel⟩, hPrv⟩ := hCond
      let aenv' := updateArrEnv st.2 dst ((st.2 src).write (idx.eval st) (val.eval st))
      have hOther : ∀ a, a ≠ dst → aenv' a = st.2 a := fun a ha => by simp [aenv', updateArrEnv, ha]
      have hDst : aenv' dst = (st.2 src).write (idx.eval st) (val.eval st) := by
        simp [aenv', updateArrEnv]
      have hLoEq : lo.eval (st.1, aenv') = lo.eval st :=
        ArrTerm.eval_congr_arr.eval_congr_arr_expr hLoA hOther
      have hHiEq : hi.eval (st.1, aenv') = hi.eval st :=
        ArrTerm.eval_congr_arr.eval_congr_arr_expr hHiA hOther
      intro v hL hH
      rw [hLoEq] at hL; rw [hHiEq] at hH
      let env' : Env := fun id => if id = k then v else st.1 id
      have hLoV' : lo.eval (env', st.2) = lo.eval st :=
        ArrTerm.eval_congr_var.eval_congr_var_expr hLoV (fun id hId => by simp [env', hId])
      have hHiV' : hi.eval (env', st.2) = hi.eval st :=
        ArrTerm.eval_congr_var.eval_congr_var_expr hHiV (fun id hId => by simp [env', hId])
      have hIdxV' : idx.eval (env', st.2) = idx.eval st :=
        ArrTerm.eval_congr_var.eval_congr_var_expr hIdxV (fun id hId => by simp [env', hId])
      have hFactsK : ∀ g ∈ (.le lo (.var k) :: .lt (.var k) hi :: filterArrAvoidsVars [k] facts),
          g.Holds (env', st.2) := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg1
        · simp only [ArrProp.Holds, ArrExpr.eval, env', ↓reduceIte, hLoV']; exact hL
        · rcases List.mem_cons.mp hg1 with rfl | hg2
          · simp only [ArrProp.Holds, ArrExpr.eval, env', ↓reduceIte, hHiV']; exact hH
          · exact filterArrAvoidsVars_holds (vars := [k]) (env1 := st.1) (env2 := env') (aenv := st.2)
              hValid (fun id hId => by have hNeK : id ≠ k := fun h => hId (by simp [h]); simp [env', hNeK]) g hg2
      have hNeIdx : v ≠ idx.eval st := by
        have hS := proveArrScalar_sound _ _ (env', st.2) hPrv hFactsK
        simp only [ArrProp.Holds, ArrExpr.eval, env', ↓reduceIte, hIdxV'] at hS
        exact hS
      have hBodyOrig : body.Holds (env', st.2) := hValid _ hOrig v hL hH
      exact (substArrId_onlySelectsSrcAtVar_holds hNe hBodyA hSel (v := v)
        (by simp) hNeIdx hOther hDst).mpr hBodyOrig
    · contradiction
  | _ => simp at hSome

def conjArrList : List ArrProp → ArrProp
  | [] => .tt
  | [p] => p
  | p :: ps => .and p (conjArrList ps)

theorem conjArrList_holds (ps : List ArrProp) (st : ArrState)
    (hAll : ∀ p ∈ ps, p.Holds st) :
    (conjArrList ps).Holds st := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    cases ps with
    | nil => exact hAll p (by simp)
    | cons q qs =>
      exact ⟨hAll p (by simp), ih (fun r hr => hAll r (by simp [hr]))⟩

private def arrPropScalarAbstractable : ArrProp → Bool
  | .tt | .ff | .eq _ _ | .ne _ _ | .le _ _ | .lt _ _ => true
  | .not p => arrPropScalarAbstractable p
  | .and p q | .or p q | .imp p q =>
    arrPropScalarAbstractable p && arrPropScalarAbstractable q
  | .forallRange _ _ _ _ | .perm _ _ => false

private theorem mem_take_subset {α : Type} (n : Nat) (xs : List α) {x : α} (hx : x ∈ xs.take n) :
    x ∈ xs := by
  induction n generalizing xs with
  | zero => simp at hx
  | succ n ih =>
    cases xs with
    | nil => simp at hx
    | cons y ys =>
      simp only [List.take_succ_cons, List.mem_cons] at hx
      rcases hx with rfl | hT
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih ys hT)

def joinArrFacts (facts : List ArrProp) (yes no : ArrFlow)
    (outY outN : Option (List ArrProp)) : List ArrProp :=
  match outY, outN with
  | some fy, none => fy
  | none, some fn_ => fn_
  | some fy, some fn_ =>
    let sharedY := fy.filter (fun p => fn_.contains p || proveArrPoint fn_ p)
    let sharedN := fn_.filter (fun p => !fy.contains p && proveArrPoint fy p)
    let branchOr := ArrProp.or
      (conjArrList ((fy.filter (fun p => p.quantifierFree && arrPropScalarAbstractable p)).take 8))
      (conjArrList ((fn_.filter (fun p => p.quantifierFree && arrPropScalarAbstractable p)).take 8))
    let framed := filterArrAvoidsArrs (yes.assignedArrs ++ no.assignedArrs)
                    (filterArrAvoidsVars (yes.assignedVars ++ no.assignedVars) facts)
    branchOr :: (sharedY ++ sharedN ++ framed)
  | _, _ => filterArrAvoidsArrs (yes.assignedArrs ++ no.assignedArrs)
              (filterArrAvoidsVars (yes.assignedVars ++ no.assignedVars) facts)

private def lookupVarUpd (updates : List (Nat × ArrExpr)) (id : Nat) : ArrExpr :=
  match updates.find? (fun p => p.1 == id) with
  | some (_, e) => e
  | none => .var id

private def lookupArrUpd (arrUpdates : List (Nat × Nat)) (a : Nat) : Nat :=
  match arrUpdates.find? (fun p => p.1 == a) with
  | some (_, src) => src
  | none => a

private theorem applyArrScalarUpdates_eq_find (updates : List (Nat × ArrExpr)) (st : ArrState) (id : Nat) :
    applyArrScalarUpdates updates st id = (lookupVarUpd updates id).eval st := by
  unfold applyArrScalarUpdates lookupVarUpd
  induction updates with
  | nil => simp [ArrExpr.eval]
  | cons p rest ih =>
    rcases p with ⟨k, e⟩
    simp only [List.map_cons, List.find?_cons]
    by_cases hk : k = id
    · subst hk; simp
    · have hBeq : (k == id) = false := beq_false_of_ne hk
      simp only [hBeq]
      exact ih

private theorem applyArrEnvUpdates_eq_find (arrUpdates : List (Nat × Nat)) (aenv : ArrEnv) (a : Nat) :
    applyArrEnvUpdates arrUpdates aenv a = aenv (lookupArrUpd arrUpdates a) := by
  unfold applyArrEnvUpdates lookupArrUpd
  cases List.find? (fun p => p.1 == a) arrUpdates <;> rfl

mutual
def substLoopTerm (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat)) : ArrTerm → ArrTerm
  | .var id => .var (lookupArrUpd arrUpdates id)
  | .store base idx val =>
    .store (substLoopTerm updates arrUpdates base)
      (substLoopExpr updates arrUpdates idx) (substLoopExpr updates arrUpdates val)
  | .swapTerm base i j =>
    .swapTerm (substLoopTerm updates arrUpdates base)
      (substLoopExpr updates arrUpdates i) (substLoopExpr updates arrUpdates j)

def substLoopExpr (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat)) : ArrExpr → ArrExpr
  | .var id => lookupVarUpd updates id
  | .const n => .const n
  | .arrLen a => .arrLen (lookupArrUpd arrUpdates a)
  | .select arr idx => .select (substLoopTerm updates arrUpdates arr) (substLoopExpr updates arrUpdates idx)
  | .add a b => .add (substLoopExpr updates arrUpdates a) (substLoopExpr updates arrUpdates b)
  | .sub a b => .sub (substLoopExpr updates arrUpdates a) (substLoopExpr updates arrUpdates b)
  | .mulConst c e => .mulConst c (substLoopExpr updates arrUpdates e)
  | .min a b => .min (substLoopExpr updates arrUpdates a) (substLoopExpr updates arrUpdates b)
  | .max a b => .max (substLoopExpr updates arrUpdates a) (substLoopExpr updates arrUpdates b)
end

def substLoopProp (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat)) : ArrProp → ArrProp
  | .tt => .tt
  | .ff => .ff
  | .eq a b => .eq (substLoopExpr updates arrUpdates a) (substLoopExpr updates arrUpdates b)
  | .ne a b => .ne (substLoopExpr updates arrUpdates a) (substLoopExpr updates arrUpdates b)
  | .le a b => .le (substLoopExpr updates arrUpdates a) (substLoopExpr updates arrUpdates b)
  | .lt a b => .lt (substLoopExpr updates arrUpdates a) (substLoopExpr updates arrUpdates b)
  | .not a => .not (substLoopProp updates arrUpdates a)
  | .and a b => .and (substLoopProp updates arrUpdates a) (substLoopProp updates arrUpdates b)
  | .or a b => .or (substLoopProp updates arrUpdates a) (substLoopProp updates arrUpdates b)
  | .imp a b => .imp (substLoopProp updates arrUpdates a) (substLoopProp updates arrUpdates b)
  | .forallRange k lo hi body =>
    .forallRange k (substLoopExpr updates arrUpdates lo) (substLoopExpr updates arrUpdates hi)
      (substLoopProp updates arrUpdates body)
  | .perm a b => .perm (lookupArrUpd arrUpdates a) (lookupArrUpd arrUpdates b)

def safeLoopSubst (updates : List (Nat × ArrExpr)) : ArrProp → Bool
  | .tt | .ff | .eq _ _ | .ne _ _ | .le _ _ | .lt _ _ | .perm _ _ => true
  | .not a => safeLoopSubst updates a
  | .and a b | .or a b | .imp a b => safeLoopSubst updates a && safeLoopSubst updates b
  | .forallRange k _ _ body =>
    !(updates.any fun (id, rep) => id == k || !rep.avoidsVar k) && safeLoopSubst updates body

private theorem substLoopTerm_eval (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (t : ArrTerm) (st : ArrState) :
    (substLoopTerm updates arrUpdates t).eval st =
      t.eval (applyArrScalarUpdates updates st, applyArrEnvUpdates arrUpdates st.2) := by
  cases t with
  | var id =>
    simp only [substLoopTerm, ArrTerm.eval, applyArrEnvUpdates_eq_find]
  | store base idx val =>
    simp only [substLoopTerm, ArrTerm.eval]
    rw [substLoopTerm_eval updates arrUpdates base st,
      substLoopExpr_eval updates arrUpdates idx st,
      substLoopExpr_eval updates arrUpdates val st]
  | swapTerm base i j =>
    simp only [substLoopTerm, ArrTerm.eval]
    rw [substLoopTerm_eval updates arrUpdates base st,
      substLoopExpr_eval updates arrUpdates i st,
      substLoopExpr_eval updates arrUpdates j st]
where
  substLoopExpr_eval (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
      (e : ArrExpr) (st : ArrState) :
      (substLoopExpr updates arrUpdates e).eval st =
        e.eval (applyArrScalarUpdates updates st, applyArrEnvUpdates arrUpdates st.2) := by
    cases e with
    | var id =>
      simp only [substLoopExpr, ArrExpr.eval, applyArrScalarUpdates_eq_find]
    | const _ => rfl
    | arrLen a =>
      simp only [substLoopExpr, ArrExpr.eval, applyArrEnvUpdates_eq_find]
    | select arr idx =>
      simp only [substLoopExpr, ArrExpr.eval]
      rw [substLoopTerm_eval updates arrUpdates arr st, substLoopExpr_eval updates arrUpdates idx st]
    | add a b =>
      simp only [substLoopExpr, ArrExpr.eval]
      rw [substLoopExpr_eval updates arrUpdates a st, substLoopExpr_eval updates arrUpdates b st]
    | sub a b =>
      simp only [substLoopExpr, ArrExpr.eval]
      rw [substLoopExpr_eval updates arrUpdates a st, substLoopExpr_eval updates arrUpdates b st]
    | mulConst c e' =>
      simp only [substLoopExpr, ArrExpr.eval]
      rw [substLoopExpr_eval updates arrUpdates e' st]
    | min a b =>
      simp only [substLoopExpr, ArrExpr.eval]
      rw [substLoopExpr_eval updates arrUpdates a st, substLoopExpr_eval updates arrUpdates b st]
    | max a b =>
      simp only [substLoopExpr, ArrExpr.eval]
      rw [substLoopExpr_eval updates arrUpdates a st, substLoopExpr_eval updates arrUpdates b st]

theorem substLoopProp_holds (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (p : ArrProp) (st : ArrState) (hSafe : safeLoopSubst updates p = true) :
    (substLoopProp updates arrUpdates p).Holds st ↔
      p.Holds (applyArrScalarUpdates updates st, applyArrEnvUpdates arrUpdates st.2) := by
  rcases st with ⟨env, aenv⟩
  induction p generalizing env with
  | tt | ff => rfl
  | eq a b | ne a b | le a b | lt a b =>
    simp only [substLoopProp, ArrProp.Holds,
      substLoopTerm_eval.substLoopExpr_eval updates arrUpdates _ (env, aenv)]
  | not a ih =>
    simp only [safeLoopSubst] at hSafe
    simp only [substLoopProp, ArrProp.Holds, ih hSafe env]
  | and a b iha ihb =>
    simp only [safeLoopSubst, Bool.and_eq_true] at hSafe
    simp only [substLoopProp, ArrProp.Holds, iha hSafe.1 env, ihb hSafe.2 env]
  | or a b iha ihb =>
    simp only [safeLoopSubst, Bool.and_eq_true] at hSafe
    simp only [substLoopProp, ArrProp.Holds, iha hSafe.1 env, ihb hSafe.2 env]
  | imp a b iha ihb =>
    simp only [safeLoopSubst, Bool.and_eq_true] at hSafe
    simp only [substLoopProp, ArrProp.Holds, iha hSafe.1 env, ihb hSafe.2 env]
  | perm a b =>
    simp only [substLoopProp, ArrProp.Holds, applyArrEnvUpdates_eq_find]
  | forallRange k lo hi body ihB =>
    simp only [safeLoopSubst, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      Bool.or_eq_true, Bool.not_eq_true', not_or] at hSafe
    obtain ⟨hNoCap, hBodySafe⟩ := hSafe
    have hKNotIn : k ∉ updates.map Prod.fst := by
      intro hMem
      obtain ⟨⟨id, rep⟩, hIn, hEq⟩ := List.mem_map.mp hMem
      exact (hNoCap (id, rep) hIn).1 (beq_iff_eq.mpr hEq)
    have hRepAv : ∀ id rep, (id, rep) ∈ updates → rep.avoidsVar k = true := by
      intro id rep hIn
      have hNotFalse : ¬ (rep.avoidsVar k = false) := (hNoCap (id, rep) hIn).2
      cases hAv : rep.avoidsVar k
      · exact False.elim (hNotFalse hAv)
      · rfl
    have hUpdComm : ∀ idx,
        applyArrScalarUpdates updates (fun id => if id = k then idx else env id, aenv) =
        fun id => if id = k then idx else applyArrScalarUpdates updates (env, aenv) id := by
      intro idx
      funext id
      rw [applyArrScalarUpdates_eq_find, applyArrScalarUpdates_eq_find]
      by_cases hId : id = k
      · subst hId
        have hLook : lookupVarUpd updates id = .var id := by
          unfold lookupVarUpd
          cases hF : updates.find? (fun p => p.1 == id) with
          | none => rfl
          | some p =>
            exfalso
            have hMem := List.mem_of_find?_eq_some hF
            have hEq := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × ArrExpr => q.1 == id) hF)
            exact hKNotIn (hEq ▸ List.mem_map_of_mem (f := Prod.fst) hMem)
        simp [hLook, ArrExpr.eval]
      · simp only [hId, ↓reduceIte]
        unfold lookupVarUpd
        cases hF : updates.find? (fun p => p.1 == id) with
        | none => simp [ArrExpr.eval, hId]
        | some p =>
          have hMem := List.mem_of_find?_eq_some hF
          exact ArrTerm.eval_congr_var.eval_congr_var_expr (hRepAv p.1 p.2 hMem)
            (fun v hv => by simp [hv])
    simp only [substLoopProp, ArrProp.Holds,
      substLoopTerm_eval.substLoopExpr_eval updates arrUpdates _ (env, aenv)]
    constructor
    · intro h idx hL hH
      have h1 := (ihB hBodySafe (fun id => if id = k then idx else env id)).mp (h idx hL hH)
      simpa [hUpdComm idx] using h1
    · intro h idx hL hH
      have h1 : body.Holds (applyArrScalarUpdates updates (fun id => if id = k then idx else env id, aenv),
          applyArrEnvUpdates arrUpdates aenv) := by
        simpa [hUpdComm idx] using h idx hL hH
      exact (ihB hBodySafe (fun id => if id = k then idx else env id)).mpr h1

def substLoopUpdates (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat)) : ArrProp → ArrProp :=
  substLoopProp updates arrUpdates

theorem substLoopUpdates_holds (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (p : ArrProp) (st : ArrState) (hSafe : safeLoopSubst updates p = true) :
    (substLoopUpdates updates arrUpdates p).Holds st ↔
      p.Holds (applyArrScalarUpdates updates st, applyArrEnvUpdates arrUpdates st.2) := by
  simpa [substLoopUpdates] using substLoopProp_holds updates arrUpdates p st hSafe

def ArrProp.safeSubst (k : Nat) (rep : ArrExpr) : ArrProp → Bool
  | .tt | .ff | .eq _ _ | .ne _ _ | .le _ _ | .lt _ _ | .perm _ _ => true
  | .not a => a.safeSubst k rep
  | .and a b | .or a b | .imp a b => a.safeSubst k rep && b.safeSubst k rep
  | .forallRange k' _ _ body => (k' == k) || (rep.avoidsVar k' && body.safeSubst k rep)

theorem substArrPropVar_holds_safe (k : Nat) (rep : ArrExpr) (p : ArrProp) (env : Env) (aenv : ArrEnv)
    (hSafe : p.safeSubst k rep = true) :
    (substArrPropVar k rep p).Holds (env, aenv) ↔
      p.Holds (fun id => if id = k then rep.eval (env, aenv) else env id, aenv) := by
  induction p generalizing env with
  | tt | ff | perm _ _ => rfl
  | eq a b | ne a b | le a b | lt a b =>
    simp only [substArrPropVar, ArrProp.Holds, substArrTermVar_eval.substArrExprVar_eval]
  | not a ih =>
    simp only [ArrProp.safeSubst] at hSafe
    simp only [substArrPropVar, ArrProp.Holds, ih env hSafe]
  | and a b iha ihb =>
    simp only [ArrProp.safeSubst, Bool.and_eq_true] at hSafe
    simp only [substArrPropVar, ArrProp.Holds, iha env hSafe.1, ihb env hSafe.2]
  | or a b iha ihb =>
    simp only [ArrProp.safeSubst, Bool.and_eq_true] at hSafe
    simp only [substArrPropVar, ArrProp.Holds, iha env hSafe.1, ihb env hSafe.2]
  | imp a b iha ihb =>
    simp only [ArrProp.safeSubst, Bool.and_eq_true] at hSafe
    simp only [substArrPropVar, ArrProp.Holds, iha env hSafe.1, ihb env hSafe.2]
  | forallRange k' lo hi body ihB =>
    simp only [ArrProp.safeSubst, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hSafe
    by_cases hEq : k' = k
    · subst hEq
      simp only [substArrPropVar, beq_self_eq_true, ↓reduceIte, ArrProp.Holds,
        substArrTermVar_eval.substArrExprVar_eval]
      constructor
      · intro h idx hLo hHi
        have h' := h idx hLo hHi
        have hEnv : (fun id => if id = k' then idx else env id) =
            (fun id => if id = k' then idx else if id = k' then rep.eval (env, aenv) else env id) := by
          funext id; by_cases h1 : id = k' <;> simp [h1]
        rwa [← hEnv]
      · intro h idx hLo hHi
        have h' := h idx hLo hHi
        have hEnv : (fun id => if id = k' then idx else env id) =
            (fun id => if id = k' then idx else if id = k' then rep.eval (env, aenv) else env id) := by
          funext id; by_cases h1 : id = k' <;> simp [h1]
        rwa [hEnv]
    · have hAv : rep.avoidsVar k' = true ∧ body.safeSubst k rep = true := by
        rcases hSafe with h | h
        · contradiction
        · exact h
      have hBeq : (k' == k) = false := beq_false_of_ne hEq
      simp only [substArrPropVar, hBeq, Bool.false_eq_true, ↓reduceIte, ArrProp.Holds,
        substArrTermVar_eval.substArrExprVar_eval]
      constructor
      · intro h idx hLo hHi
        have h' := (ihB (fun id => if id = k' then idx else env id) hAv.2).mp (h idx hLo hHi)
        have hRep : rep.eval ((fun id => if id = k' then idx else env id), aenv) = rep.eval (env, aenv) :=
          ArrTerm.eval_congr_var.eval_congr_var_expr hAv.1 (fun v hv => by simp [hv])
        have hEnv : (fun id => if id = k then rep.eval ((fun id => if id = k' then idx else env id), aenv) else if id = k' then idx else env id) =
            (fun id => if id = k' then idx else if id = k then rep.eval (env, aenv) else env id) := by
          funext id; rw [hRep]
          by_cases h1 : id = k <;> by_cases h2 : id = k' <;> simp_all
        rw [← hEnv]; exact h'
      · intro h idx hLo hHi
        have hRep : rep.eval ((fun id => if id = k' then idx else env id), aenv) = rep.eval (env, aenv) :=
          ArrTerm.eval_congr_var.eval_congr_var_expr hAv.1 (fun v hv => by simp [hv])
        have hEnv : (fun id => if id = k then rep.eval ((fun id => if id = k' then idx else env id), aenv) else if id = k' then idx else env id) =
            (fun id => if id = k' then idx else if id = k then rep.eval (env, aenv) else env id) := by
          funext id; rw [hRep]
          by_cases h1 : id = k <;> by_cases h2 : id = k' <;> simp_all
        have hB : body.Holds (fun id => if id = k then rep.eval ((fun id => if id = k' then idx else env id), aenv) else if id = k' then idx else env id, aenv) := by
          rw [hEnv]; exact h idx hLo hHi
        exact (ihB (fun id => if id = k' then idx else env id) hAv.2).mpr hB

inductive ArrAccepted (retEnsures : ArrExpr → List ArrProp) :
    List ArrProp → ArrFlow → Option (List ArrProp) → Prop where
  | ret {facts : List ArrProp} {value : ArrExpr}
      (hRet : ∀ g ∈ retEnsures value, ArrFactsEntails facts g) :
      ArrAccepted retEnsures facts (.ret value) none
  | cont {facts : List ArrProp} :
      ArrAccepted retEnsures facts .cont (some facts)
  | unreachable {facts : List ArrProp}
      (hRef : refuteArrFacts facts = true) :
      ArrAccepted retEnsures facts .unreachable none
  | bind {facts : List ArrProp} {id : Nat} {value : ArrExpr} {next : ArrFlow} {out : Option (List ArrProp)}
      (hNext : ArrAccepted retEnsures
        ((if value.avoidsVar id then [.eq (.var id) value] else []) ++ filterArrAvoidsVars [id] facts)
        next out) :
      ArrAccepted retEnsures facts (.bind id value next) out
  | branch {facts : List ArrProp} {guard : ArrProp} {yes no : ArrFlow}
      (hDec : guard.isDecidable = true)
      (hYes : ArrAccepted retEnsures (guard :: facts) yes none)
      (hNo : ArrAccepted retEnsures (.not guard :: facts) no none) :
      ArrAccepted retEnsures facts (.branch guard yes no) none
  | ifJoin {facts : List ArrProp} {guard : ArrProp} {yes no next : ArrFlow}
      {outY outN out : Option (List ArrProp)}
      (hDec : guard.isDecidable = true)
      (hYes : ArrAccepted retEnsures (guard :: facts) yes outY)
      (hNo : ArrAccepted retEnsures (.not guard :: facts) no outN)
      (hNext : ArrAccepted retEnsures (joinArrFacts facts yes no outY outN) next out) :
      ArrAccepted retEnsures facts (.ifJoin guard yes no next) out
  | obligations {facts : List ArrProp} {goals : List ArrProp} {next : ArrFlow} {out : Option (List ArrProp)}
      (hGoals : ∀ g ∈ goals, ArrFactsEntails facts g)
      (hNext : ArrAccepted retEnsures (goals ++ facts) next out) :
      ArrAccepted retEnsures facts (.obligations goals next) out
  | assert {facts : List ArrProp} {clauses : List ArrProp} {next : ArrFlow} {out : Option (List ArrProp)}
      (hClauses : ∀ c ∈ clauses, proveArrPoint facts c = true)
      (hNext : ArrAccepted retEnsures (clauses ++ facts) next out) :
      ArrAccepted retEnsures facts (.assert clauses next) out
  | arrayInit {facts : List ArrProp} {arrId : Nat} {elems : List ArrExpr} {next : ArrFlow}
      {out : Option (List ArrProp)}
      (hAv : ∀ e ∈ elems, e.avoidsArr arrId = true)
      (hNext : ArrAccepted retEnsures
        (.eq (.arrLen arrId) (.const elems.length) ::
          (elems.zipIdx.map fun (e, i) => ArrProp.eq (.select (.var arrId) (.const i)) e) ++
          filterArrAvoidsArrs [arrId] facts)
        next out) :
      ArrAccepted retEnsures facts (.arrayInit arrId elems next) out
  | arrayRead {facts : List ArrProp} {dstId arrId : Nat} {idx : ArrExpr} {next : ArrFlow}
      {out : Option (List ArrProp)}
      (hBound : proveArrPoint facts (.lt idx (.arrLen arrId)) = true)
      (hNext : ArrAccepted retEnsures
        ((if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
          filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts))
        next out) :
      ArrAccepted retEnsures facts (.arrayRead dstId arrId idx next) out
  | arrayWrite {facts : List ArrProp} {dstArrId srcArrId : Nat} {idx val : ArrExpr} {next : ArrFlow}
      {out : Option (List ArrProp)}
      (hNe : dstArrId ≠ srcArrId)
      (hAvIdx : idx.avoidsArr dstArrId = true)
      (hAvVal : val.avoidsArr dstArrId = true)
      (hBound : proveArrPoint facts (.lt idx (.arrLen srcArrId)) = true)
      (hNext : ArrAccepted retEnsures
        (.eq (.arrLen dstArrId) (.arrLen srcArrId) ::
         .eq (.select (.var dstArrId) idx) val ::
         disjointWriteFacts dstArrId srcArrId idx facts ++
         writePreservesForall dstArrId srcArrId idx facts ++
         filterArrAvoidsArrs [dstArrId] (.lt idx (.arrLen srcArrId) :: facts))
        next out) :
      ArrAccepted retEnsures facts (.arrayWrite dstArrId srcArrId idx val next) out
  | arraySwap {facts : List ArrProp} {dstArrId srcArrId : Nat} {i j : ArrExpr} {next : ArrFlow}
      {out : Option (List ArrProp)}
      (hNe : dstArrId ≠ srcArrId)
      (hAvI : i.avoidsArr dstArrId = true)
      (hAvJ : j.avoidsArr dstArrId = true)
      (hBoundI : proveArrPoint facts (.lt i (.arrLen srcArrId)) = true)
      (hBoundJ : proveArrPoint facts (.lt j (.arrLen srcArrId)) = true)
      (hNext : ArrAccepted retEnsures
        (.perm dstArrId srcArrId ::
         .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
         .eq (.select (.var dstArrId) i) (.select (.var srcArrId) j) ::
         .eq (.select (.var dstArrId) j) (.select (.var srcArrId) i) ::
         disjointSwapFacts dstArrId srcArrId i j facts ++
         filterArrAvoidsArrs [dstArrId] (.lt i (.arrLen srcArrId) :: .lt j (.arrLen srcArrId) :: facts))
        next out) :
      ArrAccepted retEnsures facts (.arraySwap dstArrId srcArrId i j next) out
  | arrayCopy {facts : List ArrProp} {dstArrId srcArrId : Nat} {next : ArrFlow}
      {out : Option (List ArrProp)}
      (hNe : dstArrId ≠ srcArrId)
      (hNext : ArrAccepted retEnsures
        (.perm dstArrId srcArrId ::
         .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
         ((filterArrAvoidsArrs [dstArrId] facts).map (substArrId srcArrId dstArrId)) ++
         filterArrAvoidsArrs [dstArrId] facts)
        next out) :
      ArrAccepted retEnsures facts (.arrayCopy dstArrId srcArrId next) out
  | call {facts : List ArrProp} {callee : String} {scalarArgs : List (Nat × ArrExpr)}
      {arrayArgs : List (Nat × Nat)} {resultId : Nat} {outputs : List (Nat × Nat)}
      {preconditions postconditions : List ArrProp} {body next : ArrFlow}
      {out : Option (List ArrProp)}
      (hCall : ∀ fuel st, (∀ f ∈ facts, f.Holds st) →
        ∃ callSt, ArrFlow.runCallAux fuel st scalarArgs arrayArgs resultId outputs body = some callSt ∧
          (∀ p ∈ postconditions, p.Holds callSt) ∧
          (∀ f ∈ filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
              (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts),
            f.Holds callSt))
      (hNext : ArrAccepted retEnsures
        (postconditions ++ filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
          (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts)) next out) :
      ArrAccepted retEnsures facts
        (.call callee scalarArgs arrayArgs resultId outputs preconditions postconditions body next) out
  | whileLoop {facts : List ArrProp} {guard : ArrProp} {invs : List ArrProp} {measure : ArrExpr}
      {body : ArrFlow} {updates : List (Nat × ArrExpr)} {arrUpdates : List (Nat × Nat)}
      {next : ArrFlow} {outBody out : Option (List ArrProp)}
      (hDec : guard.isDecidable = true)
      (hMeasV : ∀ v ∈ body.assignedVars, measure.avoidsVar v = true)
      (hMeasA : ∀ a ∈ body.assignedArrs, measure.avoidsArr a = true)
      (hSafe : ∀ inv ∈ invs, safeLoopSubst updates inv = true)
      (hInit : ∀ inv ∈ invs, ArrFactsEntails facts inv)
      (hBody : ArrAccepted retEnsures
        (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts))
        body outBody)
      (hPres : ∀ outB, outBody = some outB →
        (∀ inv ∈ invs, ArrFactsEntails outB (substLoopProp updates arrUpdates inv)) ∧
        ArrFactsEntails outB (.lt (substLoopExpr updates arrUpdates measure) measure))
      (hNext : ArrAccepted retEnsures
        (.not guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts))
        next out) :
      ArrAccepted retEnsures facts (.whileLoop guard invs measure body updates arrUpdates next) out
  | forRange {facts : List ArrProp} {idx : Nat} {lo hi : ArrExpr} {invs : List ArrProp}
      {body : ArrFlow} {updates : List (Nat × ArrExpr)} {arrUpdates : List (Nat × Nat)}
      {next : ArrFlow} {outBody out : Option (List ArrProp)}
      (hIdxNotInBody : idx ∉ body.assignedVars)
      (hIdxNotInUpd : idx ∉ updates.map Prod.fst)
      (hLoAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), lo.avoidsVar v = true)
      (hHiAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), hi.avoidsVar v = true)
      (hLoAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, lo.avoidsArr a = true)
      (hHiAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, hi.avoidsArr a = true)
      (hSafeInvs : ∀ inv ∈ invs, safeLoopSubst ((idx, .add (.var idx) (.const 1)) :: updates) inv = true)
      (hEntry : ArrFactsEntails facts (.le lo hi))
      (hInit : ∀ inv ∈ invs, ArrFactsEntails
        (.eq (.var idx) lo :: filterArrAvoidsVars [idx] facts) inv)
      (hBody : ArrAccepted retEnsures
        (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        body outBody)
      (hPres : ∀ outB, outBody = some outB →
        ∀ inv ∈ invs, ArrFactsEntails outB
          (substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv))
      (hNext : ArrAccepted retEnsures
        (.eq (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        next out) :
      ArrAccepted retEnsures facts (.forRange idx lo hi invs body updates arrUpdates next) out

/-- A premise supplied by the later loop/call preservation development.
    It is intentionally not discharged by the straight-line theorem below. -/
def ArrFlow.WidthPreservationBoundary (widths : ArrWidthCtx) (facts : List ArrProp)
    (flow : ArrFlow) : Prop :=
  ∀ fuel st st' result, (∀ f ∈ facts, f.Holds st) →
    WellTypedArrState widths st →
    flow.runAux fuel st = some (st', result) →
    WellTypedArrState widths st'

/-- The proof-bearing local obligations include exact output contexts for
    joins. Width fits are state-indexed, while array transfers demand identical
    source and destination widths. Loop/call cases remain an explicit boundary. -/
inductive ArrAccepted.LocalWidthContracts (widths : ArrWidthCtx) :
    {retEnsures : ArrExpr → List ArrProp} → {facts : List ArrProp} →
    {flow : ArrFlow} → {out : Option (List ArrProp)} →
    ArrAccepted retEnsures facts flow out → Prop where
  | ret {retEnsures facts value}
      (hRet : ∀ g ∈ retEnsures value, ArrFactsEntails facts g) :
      LocalWidthContracts widths (@ArrAccepted.ret retEnsures facts value hRet)
  | cont {retEnsures facts} :
      LocalWidthContracts widths (@ArrAccepted.cont retEnsures facts)
  | unreachable {retEnsures facts} (hRef : refuteArrFacts facts = true) :
      LocalWidthContracts widths (@ArrAccepted.unreachable retEnsures facts hRef)
  | bind {retEnsures facts id value next out}
      {hAccepted : ArrAccepted retEnsures
        ((if value.avoidsVar id then [.eq (.var id) value] else []) ++
          filterArrAvoidsVars [id] facts) next out}
      (hFit : ∀ st, (∀ f ∈ facts, f.Holds st) →
        ∃ bits, widths.scalarBits id = some bits ∧ value.fitsOn widths st bits)
      (hNext : LocalWidthContracts widths hAccepted) :
      LocalWidthContracts widths
        (@ArrAccepted.bind retEnsures facts id value next out hAccepted)
  | branch {retEnsures facts guard yes no}
      {hDec : guard.isDecidable = true}
      {hYes : ArrAccepted retEnsures (guard :: facts) yes none}
      {hNo : ArrAccepted retEnsures (.not guard :: facts) no none}
      (hYesWidth : LocalWidthContracts widths hYes)
      (hNoWidth : LocalWidthContracts widths hNo) :
      LocalWidthContracts widths
        (@ArrAccepted.branch retEnsures facts guard yes no hDec hYes hNo)
  | ifJoin {retEnsures facts guard yes no next outY outN out}
      {hDec : guard.isDecidable = true}
      {hYes : ArrAccepted retEnsures (guard :: facts) yes outY}
      {hNo : ArrAccepted retEnsures (.not guard :: facts) no outN}
      {hNext : ArrAccepted retEnsures (joinArrFacts facts yes no outY outN) next out}
      (hYesWidth : LocalWidthContracts widths hYes)
      (hNoWidth : LocalWidthContracts widths hNo)
      (hNextWidth : LocalWidthContracts widths hNext) :
      LocalWidthContracts widths
        (@ArrAccepted.ifJoin retEnsures facts guard yes no next outY outN out
          hDec hYes hNo hNext)
  | obligations {retEnsures facts goals next out}
      {hGoals : ∀ g ∈ goals, ArrFactsEntails facts g}
      {hNext : ArrAccepted retEnsures (goals ++ facts) next out}
      (hNextWidth : LocalWidthContracts widths hNext) :
      LocalWidthContracts widths
        (@ArrAccepted.obligations retEnsures facts goals next out hGoals hNext)
  | assert {retEnsures facts goals next out}
      {hGoals : ∀ g ∈ goals, proveArrPoint facts g = true}
      {hNext : ArrAccepted retEnsures (goals ++ facts) next out}
      (hNextWidth : LocalWidthContracts widths hNext) :
      LocalWidthContracts widths
        (@ArrAccepted.assert retEnsures facts goals next out hGoals hNext)
  | arrayInit {retEnsures facts arrId elems next out}
      {hAv : ∀ e ∈ elems, e.avoidsArr arrId = true}
      {hNext : ArrAccepted retEnsures
        (.eq (.arrLen arrId) (.const elems.length) ::
          (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
          filterArrAvoidsArrs [arrId] facts) next out}
      (hFits : ∀ st, (∀ f ∈ facts, f.Holds st) →
        ∃ bits, widths.arrayBits arrId = some bits ∧
          ∀ e ∈ elems, e.fitsOn widths st bits)
      (hNextWidth : LocalWidthContracts widths hNext) :
      LocalWidthContracts widths
        (@ArrAccepted.arrayInit retEnsures facts arrId elems next out hAv hNext)
  | arrayRead {retEnsures facts dstId arrId idx next out}
      {hBound : proveArrPoint facts (.lt idx (.arrLen arrId)) = true}
      {hNext : ArrAccepted retEnsures
        ((if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
          filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)) next out}
      (hWidths : ∃ bits, widths.scalarBits dstId = some bits ∧
        widths.arrayBits arrId = some bits)
      (hNextWidth : LocalWidthContracts widths hNext) :
      LocalWidthContracts widths
        (@ArrAccepted.arrayRead retEnsures facts dstId arrId idx next out hBound hNext)
  | arrayWrite {retEnsures facts dst src idx value next out}
      {hNe : dst ≠ src} {hAvIdx : idx.avoidsArr dst = true}
      {hAvVal : value.avoidsArr dst = true}
      {hBound : proveArrPoint facts (.lt idx (.arrLen src)) = true}
      {hNext : ArrAccepted retEnsures
        (.eq (.arrLen dst) (.arrLen src) ::
          .eq (.select (.var dst) idx) value ::
          disjointWriteFacts dst src idx facts ++
          writePreservesForall dst src idx facts ++
          filterArrAvoidsArrs [dst] (.lt idx (.arrLen src) :: facts)) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hFit : ∀ st, (∀ f ∈ facts, f.Holds st) →
        ∃ bits, widths.arrayBits dst = some bits ∧ value.fitsOn widths st bits)
      (hNextWidth : LocalWidthContracts widths hNext) :
      LocalWidthContracts widths
        (@ArrAccepted.arrayWrite retEnsures facts dst src idx value next out
          hNe hAvIdx hAvVal hBound hNext)
  | arraySwap {retEnsures facts dst src i j next out}
      {hNe : dst ≠ src} {hAvI : i.avoidsArr dst = true} {hAvJ : j.avoidsArr dst = true}
      {hBoundI : proveArrPoint facts (.lt i (.arrLen src)) = true}
      {hBoundJ : proveArrPoint facts (.lt j (.arrLen src)) = true}
      {hNext : ArrAccepted retEnsures
        (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
          .eq (.select (.var dst) i) (.select (.var src) j) ::
          .eq (.select (.var dst) j) (.select (.var src) i) ::
          disjointSwapFacts dst src i j facts ++
          filterArrAvoidsArrs [dst] (.lt i (.arrLen src) :: .lt j (.arrLen src) :: facts)) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hNextWidth : LocalWidthContracts widths hNext) :
      LocalWidthContracts widths
        (@ArrAccepted.arraySwap retEnsures facts dst src i j next out
          hNe hAvI hAvJ hBoundI hBoundJ hNext)
  | arrayCopy {retEnsures facts dst src next out}
      {hNe : dst ≠ src}
      {hNext : ArrAccepted retEnsures
        (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
          ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
          filterArrAvoidsArrs [dst] facts) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hNextWidth : LocalWidthContracts widths hNext) :
      LocalWidthContracts widths
        (@ArrAccepted.arrayCopy retEnsures facts dst src next out hNe hNext)
  | whileLoop {retEnsures facts guard invs measure body updates arrUpdates next outBody out}
      {hDec : guard.isDecidable = true}
      {hMeasV : ∀ v ∈ body.assignedVars, measure.avoidsVar v = true}
      {hMeasA : ∀ a ∈ body.assignedArrs, measure.avoidsArr a = true}
      {hSafe : ∀ inv ∈ invs, safeLoopSubst updates inv = true}
      {hInit : ∀ inv ∈ invs, ArrFactsEntails facts inv}
      {hBody : ArrAccepted retEnsures
        (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) body outBody}
      {hPres : ∀ outB, outBody = some outB →
        (∀ inv ∈ invs, ArrFactsEntails outB (substLoopProp updates arrUpdates inv)) ∧
        ArrFactsEntails outB (.lt (substLoopExpr updates arrUpdates measure) measure)}
      {hNext : ArrAccepted retEnsures
        (.not guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) next out}
      (hBoundary : ArrFlow.WidthPreservationBoundary widths facts
        (.whileLoop guard invs measure body updates arrUpdates next))
      (hBodyWidth : LocalWidthContracts widths hBody)
      (hNextWidth : LocalWidthContracts widths hNext) :
      LocalWidthContracts widths
        (@ArrAccepted.whileLoop retEnsures facts guard invs measure body updates arrUpdates
          next outBody out hDec hMeasV hMeasA hSafe hInit hBody hPres hNext)
  | forRange {retEnsures facts idx lo hi invs body updates arrUpdates next outBody out}
      {hIdxNotInBody : idx ∉ body.assignedVars}
      {hIdxNotInUpd : idx ∉ updates.map Prod.fst}
      {hLoAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), lo.avoidsVar v = true}
      {hHiAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), hi.avoidsVar v = true}
      {hLoAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, lo.avoidsArr a = true}
      {hHiAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, hi.avoidsArr a = true}
      {hSafeInvs : ∀ inv ∈ invs,
        safeLoopSubst ((idx, .add (.var idx) (.const 1)) :: updates) inv = true}
      {hEntry : ArrFactsEntails facts (.le lo hi)}
      {hInit : ∀ inv ∈ invs,
        ArrFactsEntails (.eq (.var idx) lo :: filterArrAvoidsVars [idx] facts) inv}
      {hBody : ArrAccepted retEnsures
        (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        body outBody}
      {hPres : ∀ outB, outBody = some outB →
        ∀ inv ∈ invs, ArrFactsEntails outB
          (substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv)}
      {hNext : ArrAccepted retEnsures
        (.eq (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        next out}
      (hBoundary : ArrFlow.WidthPreservationBoundary widths facts
        (.forRange idx lo hi invs body updates arrUpdates next))
      (hBodyWidth : LocalWidthContracts widths hBody)
      (hNextWidth : LocalWidthContracts widths hNext) :
      LocalWidthContracts widths
        (@ArrAccepted.forRange retEnsures facts idx lo hi invs body updates arrUpdates
          next outBody out hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs
          hHiAvArrs hSafeInvs hEntry hInit hBody hPres hNext)
  | call {retEnsures facts callee scalarArgs arrayArgs resultId outputs pres posts body next out}
      {hCall : ∀ fuel st, (∀ f ∈ facts, f.Holds st) →
        ∃ callSt, ArrFlow.runCallAux fuel st scalarArgs arrayArgs resultId outputs body = some callSt ∧
          (∀ p ∈ posts, p.Holds callSt) ∧
          (∀ f ∈ filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
            (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts),
            f.Holds callSt)}
      {hNext : ArrAccepted retEnsures
        (posts ++ filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
          (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts))
        next out}
      (hBoundary : ArrFlow.WidthPreservationBoundary widths facts
        (.call callee scalarArgs arrayArgs resultId outputs pres posts body next))
      (hNextWidth : LocalWidthContracts widths hNext) :
      LocalWidthContracts widths
        (@ArrAccepted.call retEnsures facts callee scalarArgs arrayArgs resultId outputs
          pres posts body next out hCall hNext)

/-- Local width contracts are given for every accepted output context. This
    lets a proof use the exact facts selected by `ArrAccepted` at if-joins. -/
def ArrFlow.LocalWidthContracts (widths : ArrWidthCtx) (facts : List ArrProp)
    (flow : ArrFlow) : Prop :=
  ∀ {retEnsures out} (hAccepted : ArrAccepted retEnsures facts flow out),
    ArrAccepted.LocalWidthContracts widths hAccepted

/-- The proved preservation theorem deliberately excludes loops and calls.
    Their separate preservation obligations are represented by
    `WidthPreservationBoundary` and are for Task 3. -/
inductive ArrFlow.WidthSafetyFlow : ArrFlow → Prop where
  | ret (e) : WidthSafetyFlow (.ret e)
  | cont : WidthSafetyFlow .cont
  | unreachable : WidthSafetyFlow .unreachable
  | bind {id value next} : WidthSafetyFlow next → WidthSafetyFlow (.bind id value next)
  | branch {guard yes no} : WidthSafetyFlow yes → WidthSafetyFlow no →
      WidthSafetyFlow (.branch guard yes no)
  | ifJoin {guard yes no next} : WidthSafetyFlow yes → WidthSafetyFlow no →
      WidthSafetyFlow next → WidthSafetyFlow (.ifJoin guard yes no next)
  | obligations {goals next} : WidthSafetyFlow next → WidthSafetyFlow (.obligations goals next)
  | assert {goals next} : WidthSafetyFlow next → WidthSafetyFlow (.assert goals next)
  | arrayInit {id elems next} : WidthSafetyFlow next →
      WidthSafetyFlow (.arrayInit id elems next)
  | arrayRead {dst src idx next} : WidthSafetyFlow next →
      WidthSafetyFlow (.arrayRead dst src idx next)
  | arrayWrite {dst src idx value next} : WidthSafetyFlow next →
      WidthSafetyFlow (.arrayWrite dst src idx value next)
  | arraySwap {dst src i j next} : WidthSafetyFlow next →
      WidthSafetyFlow (.arraySwap dst src i j next)
  | arrayCopy {dst src next} : WidthSafetyFlow next →
      WidthSafetyFlow (.arrayCopy dst src next)

inductive ArrAccepted.WidthMetadata (widths : ArrWidthCtx) :
    {retEnsures : ArrExpr → List ArrProp} → {facts : List ArrProp} →
    {flow : ArrFlow} → {out : Option (List ArrProp)} →
    ArrAccepted retEnsures facts flow out → Prop where
  | ret {retEnsures facts value}
      (hRet : ∀ g ∈ retEnsures value, ArrFactsEntails facts g) :
      WidthMetadata widths (@ArrAccepted.ret retEnsures facts value hRet)
  | cont {retEnsures facts} :
      WidthMetadata widths (@ArrAccepted.cont retEnsures facts)
  | unreachable {retEnsures facts} (hRef : refuteArrFacts facts = true) :
      WidthMetadata widths (@ArrAccepted.unreachable retEnsures facts hRef)
  | bind {retEnsures facts id value next out}
      {hAccepted : ArrAccepted retEnsures
        ((if value.avoidsVar id then [.eq (.var id) value] else []) ++
          filterArrAvoidsVars [id] facts) next out}
      (hMeta : ∃ bits, widths.scalarBits id = some bits ∧
        (ArrProp.lt value (.const (2 ^ bits)) ∈ facts ∨
          ∃ src, value = .var src ∧ widths.scalarBits src = some bits))
      (hNext : WidthMetadata widths hAccepted) :
      WidthMetadata widths
        (@ArrAccepted.bind retEnsures facts id value next out hAccepted)
  | branch {retEnsures facts guard yes no}
      {hDec : guard.isDecidable = true}
      {hYes : ArrAccepted retEnsures (guard :: facts) yes none}
      {hNo : ArrAccepted retEnsures (.not guard :: facts) no none}
      (hYesMeta : WidthMetadata widths hYes)
      (hNoMeta : WidthMetadata widths hNo) :
      WidthMetadata widths
        (@ArrAccepted.branch retEnsures facts guard yes no hDec hYes hNo)
  | ifJoin {retEnsures facts guard yes no next outY outN out}
      {hDec : guard.isDecidable = true}
      {hYes : ArrAccepted retEnsures (guard :: facts) yes outY}
      {hNo : ArrAccepted retEnsures (.not guard :: facts) no outN}
      {hNext : ArrAccepted retEnsures (joinArrFacts facts yes no outY outN) next out}
      (hYesMeta : WidthMetadata widths hYes)
      (hNoMeta : WidthMetadata widths hNo)
      (hNextMeta : WidthMetadata widths hNext) :
      WidthMetadata widths
        (@ArrAccepted.ifJoin retEnsures facts guard yes no next outY outN out
          hDec hYes hNo hNext)
  | obligations {retEnsures facts goals next out}
      {hGoals : ∀ g ∈ goals, ArrFactsEntails facts g}
      {hNext : ArrAccepted retEnsures (goals ++ facts) next out}
      (hNextMeta : WidthMetadata widths hNext) :
      WidthMetadata widths
        (@ArrAccepted.obligations retEnsures facts goals next out hGoals hNext)
  | assert {retEnsures facts goals next out}
      {hGoals : ∀ g ∈ goals, proveArrPoint facts g = true}
      {hNext : ArrAccepted retEnsures (goals ++ facts) next out}
      (hNextMeta : WidthMetadata widths hNext) :
      WidthMetadata widths
        (@ArrAccepted.assert retEnsures facts goals next out hGoals hNext)
  | arrayInit {retEnsures facts arrId elems next out}
      {hAv : ∀ e ∈ elems, e.avoidsArr arrId = true}
      {hNext : ArrAccepted retEnsures
        (.eq (.arrLen arrId) (.const elems.length) ::
          (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
          filterArrAvoidsArrs [arrId] facts) next out}
      (hMeta : ∃ bits, widths.arrayBits arrId = some bits ∧ ∀ e ∈ elems,
        (ArrProp.lt e (.const (2 ^ bits)) ∈ facts ∨
          ∃ src, e = .var src ∧ widths.scalarBits src = some bits))
      (hNextMeta : WidthMetadata widths hNext) :
      WidthMetadata widths
        (@ArrAccepted.arrayInit retEnsures facts arrId elems next out hAv hNext)
  | arrayRead {retEnsures facts dstId arrId idx next out}
      {hBound : proveArrPoint facts (.lt idx (.arrLen arrId)) = true}
      {hNext : ArrAccepted retEnsures
        ((if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
          filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)) next out}
      (hWidths : ∃ bits, widths.scalarBits dstId = some bits ∧
        widths.arrayBits arrId = some bits)
      (hNextMeta : WidthMetadata widths hNext) :
      WidthMetadata widths
        (@ArrAccepted.arrayRead retEnsures facts dstId arrId idx next out hBound hNext)
  | arrayWrite {retEnsures facts dst src idx value next out}
      {hNe : dst ≠ src} {hAvIdx : idx.avoidsArr dst = true}
      {hAvVal : value.avoidsArr dst = true}
      {hBound : proveArrPoint facts (.lt idx (.arrLen src)) = true}
      {hNext : ArrAccepted retEnsures
        (.eq (.arrLen dst) (.arrLen src) ::
          .eq (.select (.var dst) idx) value ::
          disjointWriteFacts dst src idx facts ++
          writePreservesForall dst src idx facts ++
          filterArrAvoidsArrs [dst] (.lt idx (.arrLen src) :: facts)) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hMeta : ∃ bits, widths.arrayBits dst = some bits ∧
        (ArrProp.lt value (.const (2 ^ bits)) ∈ facts ∨
          ∃ srcId, value = .var srcId ∧ widths.scalarBits srcId = some bits))
      (hNextMeta : WidthMetadata widths hNext) :
      WidthMetadata widths
        (@ArrAccepted.arrayWrite retEnsures facts dst src idx value next out
          hNe hAvIdx hAvVal hBound hNext)
  | arraySwap {retEnsures facts dst src i j next out}
      {hNe : dst ≠ src} {hAvI : i.avoidsArr dst = true} {hAvJ : j.avoidsArr dst = true}
      {hBoundI : proveArrPoint facts (.lt i (.arrLen src)) = true}
      {hBoundJ : proveArrPoint facts (.lt j (.arrLen src)) = true}
      {hNext : ArrAccepted retEnsures
        (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
          .eq (.select (.var dst) i) (.select (.var src) j) ::
          .eq (.select (.var dst) j) (.select (.var src) i) ::
          disjointSwapFacts dst src i j facts ++
          filterArrAvoidsArrs [dst] (.lt i (.arrLen src) :: .lt j (.arrLen src) :: facts)) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hNextMeta : WidthMetadata widths hNext) :
      WidthMetadata widths
        (@ArrAccepted.arraySwap retEnsures facts dst src i j next out
          hNe hAvI hAvJ hBoundI hBoundJ hNext)
  | arrayCopy {retEnsures facts dst src next out}
      {hNe : dst ≠ src}
      {hNext : ArrAccepted retEnsures
        (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
          ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
          filterArrAvoidsArrs [dst] facts) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hNextMeta : WidthMetadata widths hNext) :
      WidthMetadata widths
        (@ArrAccepted.arrayCopy retEnsures facts dst src next out hNe hNext)
  | whileLoop {retEnsures facts guard invs measure body updates arrUpdates next outBody out}
      {hDec : guard.isDecidable = true}
      {hMeasV : ∀ v ∈ body.assignedVars, measure.avoidsVar v = true}
      {hMeasA : ∀ a ∈ body.assignedArrs, measure.avoidsArr a = true}
      {hSafe : ∀ inv ∈ invs, safeLoopSubst updates inv = true}
      {hInit : ∀ inv ∈ invs, ArrFactsEntails facts inv}
      {hBody : ArrAccepted retEnsures
        (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) body outBody}
      {hPres : ∀ outB, outBody = some outB →
        (∀ inv ∈ invs, ArrFactsEntails outB (substLoopProp updates arrUpdates inv)) ∧
        ArrFactsEntails outB (.lt (substLoopExpr updates arrUpdates measure) measure)}
      {hNext : ArrAccepted retEnsures
        (.not guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) next out}
      (hScalarMeta : ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ updates → ∀ bits,
        widths.scalarBits id = some bits →
        (∃ src, e = .var src ∧ widths.scalarBits src = some bits) ∨
        (∀ outB, outBody = some outB → ArrProp.lt e (.const (2 ^ bits)) ∈ outB))
      (hArrEq : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates → ∀ bits,
        widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
      (hBodyMeta : WidthMetadata widths hBody)
      (hNextMeta : WidthMetadata widths hNext) :
      WidthMetadata widths
        (@ArrAccepted.whileLoop retEnsures facts guard invs measure body updates arrUpdates
          next outBody out hDec hMeasV hMeasA hSafe hInit hBody hPres hNext)
  | forRange {retEnsures facts idx lo hi invs body updates arrUpdates next outBody out}
      {hIdxNotInBody : idx ∉ body.assignedVars}
      {hIdxNotInUpd : idx ∉ updates.map Prod.fst}
      {hLoAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), lo.avoidsVar v = true}
      {hHiAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), hi.avoidsVar v = true}
      {hLoAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, lo.avoidsArr a = true}
      {hHiAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, hi.avoidsArr a = true}
      {hSafeInvs : ∀ inv ∈ invs,
        safeLoopSubst ((idx, .add (.var idx) (.const 1)) :: updates) inv = true}
      {hEntry : ArrFactsEntails facts (.le lo hi)}
      {hInit : ∀ inv ∈ invs,
        ArrFactsEntails (.eq (.var idx) lo :: filterArrAvoidsVars [idx] facts) inv}
      {hBody : ArrAccepted retEnsures
        (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        body outBody}
      {hPres : ∀ outB, outBody = some outB →
        ∀ inv ∈ invs, ArrFactsEntails outB
          (substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv)}
      {hNext : ArrAccepted retEnsures
        (.eq (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        next out}
      (hIdxMeta : ∀ bits, widths.scalarBits idx = some bits →
        (ArrProp.lt lo (.const (2 ^ bits)) ∈ facts ∨
          ∃ src, lo = .var src ∧ widths.scalarBits src = some bits))
      (hScalarMeta : ∀ (id : Nat) (e : ArrExpr),
        (id, e) ∈ ((idx, .add (.var idx) (.const 1)) :: updates) → ∀ bits,
        widths.scalarBits id = some bits →
        (∃ src, e = .var src ∧ widths.scalarBits src = some bits) ∨
        (∀ outB, outBody = some outB → ArrProp.lt e (.const (2 ^ bits)) ∈ outB))
      (hArrEq : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates → ∀ bits,
        widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
      (hBodyMeta : WidthMetadata widths hBody)
      (hNextMeta : WidthMetadata widths hNext) :
      WidthMetadata widths
        (@ArrAccepted.forRange retEnsures facts idx lo hi invs body updates arrUpdates
          next outBody out hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs
          hHiAvArrs hSafeInvs hEntry hInit hBody hPres hNext)
  | call {retEnsures facts callee scalarArgs arrayArgs resultId outputs pres posts body next out}
      {hCall : ∀ fuel st, (∀ f ∈ facts, f.Holds st) →
        ∃ callSt, ArrFlow.runCallAux fuel st scalarArgs arrayArgs resultId outputs body = some callSt ∧
          (∀ p ∈ posts, p.Holds callSt) ∧
          (∀ f ∈ filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
            (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts),
            f.Holds callSt)}
      {hNext : ArrAccepted retEnsures
        (posts ++ filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
          (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts))
        next out}
      (hScalarMeta : ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ scalarArgs → ∀ bits,
        widths.scalarBits id = some bits →
        (ArrProp.lt e (.const (2 ^ bits)) ∈ facts ∨
          ∃ src, e = .var src ∧ widths.scalarBits src = some bits))
      (hArrayEq : ∀ (id src : Nat), (id, src) ∈ arrayArgs → ∀ bits,
        widths.arrayBits id = some bits → widths.arrayBits src = some bits)
      (hOutputsEq : ∀ (dst src : Nat), (dst, src) ∈ outputs → ∀ bits,
        widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
      (hBodyPres : ∀ (fuel : Nat) (st st' : ArrState) (result : Option Nat),
        (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) =
          some (st', result) → WellTypedArrState widths st')
      (hResultFit : ∀ (fuel : Nat) (st st' : ArrState) (result : Nat),
        (∀ f ∈ facts, f.Holds st) →
        body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) = some (st', some result) →
        ∀ bits, widths.scalarBits resultId = some bits → fitsWidth bits result)
      (hNextMeta : WidthMetadata widths hNext) :
      WidthMetadata widths
        (@ArrAccepted.call retEnsures facts callee scalarArgs arrayArgs resultId outputs
          pres posts body next out hCall hNext)

structure ArrFunctionCertificate where
  name : String
  scalarParams : List Nat
  arrayParams : List Nat
  arrayParamResults : List (Nat × Nat)
  resultId : Nat
  preconditions : List ArrProp
  postconditions : List ArrProp
  facts : List ArrProp
  flow : ArrFlow
  out : Option (List ArrProp)
  widths : ArrWidthArtifact
  scalarWidthEntries : List (Nat × Nat)
  arrayWidthEntries : List (Nat × Nat)
  widthEntryEvidence :
    ArrFunctionWidthEvidence widths scalarWidthEntries arrayWidthEntries
  scalarCopies : List (Nat × Nat)
  arrayCopies : List (Nat × Nat)
  accepted : ArrAccepted (fun _ => postconditions) facts flow out
  runSafe : ∀ fuel st, (∀ f ∈ facts, f.Holds st) →
    flow.runAux fuel st ≠ none ∧
      (∀ st', flow.runAux fuel st = some (st', none) →
        ∃ outFacts, out = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st')
  returnPosts : ∀ fuel st st' result, (∀ f ∈ facts, f.Holds st) →
    flow.runAux fuel st = some (st', some result) → ∀ p ∈ postconditions, p.Holds st'
  widthMetadata : ArrAccepted.WidthMetadata widths.toCtx accepted

def instantiateArrCallArrayArgs (args : List (Nat × Nat)) (p : ArrProp) : ArrProp :=
  args.foldr (fun (formal, actual) p => substArrId formal actual p) p

def instantiateArrCallScalarArgs (args : List (Nat × ArrExpr)) (p : ArrProp) : ArrProp :=
  args.foldr (fun (formal, actual) p => substArrPropVar formal actual p) p

def instantiateArrCallProp (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (p : ArrProp) : ArrProp :=
  instantiateArrCallScalarArgs scalarArgs (instantiateArrCallArrayArgs arrayArgs p)

def instantiateArrCallFacts (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (facts : List ArrProp) : List ArrProp :=
  facts.map (instantiateArrCallProp scalarArgs arrayArgs)

def arrCallScalarSubstSafe : List (Nat × ArrExpr) → ArrProp → Bool
  | [], _ => true
  | (formal, actual) :: rest, p =>
    (instantiateArrCallScalarArgs rest p).safeSubst formal actual && arrCallScalarSubstSafe rest p

def instantiateArrCallPost (resultParam resultId : Nat) (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs outputs : List (Nat × Nat)) (p : ArrProp) : ArrProp :=
  let withResult := if p.avoidsVar resultParam then p else substArrPropVar resultParam (.var resultId) p
  let outputSubsts := outputs.map fun (dst, src) => (src, dst)
  instantiateArrCallProp scalarArgs arrayArgs
    (instantiateArrCallArrayArgs outputSubsts withResult)

def instantiateArrCallPosts (resultParam resultId : Nat)
    (scalarArgs : List (Nat × ArrExpr)) (arrayArgs outputs : List (Nat × Nat))
    (posts : List ArrProp) : List ArrProp :=
  posts.map (instantiateArrCallPost resultParam resultId scalarArgs arrayArgs outputs)

private theorem instantiateArrCallArrayArgs_holds (args : List (Nat × Nat))
    (p : ArrProp) (st : ArrState)
    (hEq : ∀ formal actual, (formal, actual) ∈ args → st.2 actual = st.2 formal) :
    (instantiateArrCallArrayArgs args p).Holds st ↔ p.Holds st := by
  induction args generalizing p st with
  | nil => simp [instantiateArrCallArrayArgs]
  | cons pair rest ih =>
    rcases pair with ⟨formal, actual⟩
    have hTail : ∀ f a, (f, a) ∈ rest → st.2 a = st.2 f := by
      intro f a hMem
      exact hEq f a (List.mem_cons_of_mem _ hMem)
    have hOne := substArrId_holds formal actual
      (instantiateArrCallArrayArgs rest p) st (hEq formal actual (by simp))
    simpa [instantiateArrCallArrayArgs] using
      hOne.trans (ih p st hTail)

private theorem instantiateArrCallScalarArgs_holds (args : List (Nat × ArrExpr))
    (p : ArrProp) (st : ArrState)
    (hSafe : arrCallScalarSubstSafe args p = true)
    (hEq : ∀ formal actual, (formal, actual) ∈ args → st.1 formal = actual.eval st) :
    (instantiateArrCallScalarArgs args p).Holds st ↔ p.Holds st := by
  induction args generalizing p st with
  | nil => simp [instantiateArrCallScalarArgs]
  | cons pair rest ih =>
    rcases pair with ⟨formal, actual⟩
    simp only [arrCallScalarSubstSafe, Bool.and_eq_true] at hSafe
    have hTail : ∀ f a, (f, a) ∈ rest → st.1 f = a.eval st := by
      intro f a hMem
      exact hEq f a (List.mem_cons_of_mem _ hMem)
    have hRest := ih p st hSafe.2 hTail
    have hOne : (substArrPropVar formal actual (instantiateArrCallScalarArgs rest p)).Holds st ↔
        (instantiateArrCallScalarArgs rest p).Holds st := by
      rw [substArrPropVar_holds_safe formal actual _ st.1 st.2 hSafe.1]
      have hEnv : (fun id => if id = formal then actual.eval st else st.1 id) = st.1 := by
        funext id
        by_cases h : id = formal
        · subst id
          simp [hEq formal actual (by simp)]
        · simp [h]
      simp [hEnv]
    simpa [instantiateArrCallScalarArgs] using hOne.trans hRest

private theorem filterArrAvoidsArrs_holds {arrs : List Nat} {facts : List ArrProp}
    {env : Env} {ae1 ae2 : ArrEnv}
    (hValid : ∀ f ∈ facts, f.Holds (env, ae1))
    (hEq : ∀ k, k ∉ arrs → ae1 k = ae2 k) :
    ∀ f ∈ filterArrAvoidsArrs arrs facts, f.Holds (env, ae2) := by
  intro f hf
  simp only [filterArrAvoidsArrs, List.mem_filter, List.all_eq_true] at hf
  have h1 := hValid f hf.1
  have hArrs := hf.2
  clear hValid hf
  induction arrs generalizing ae1 ae2 with
  | nil =>
    have hE : ae1 = ae2 := funext fun k => hEq k (by simp)
    simpa [hE] using h1
  | cons a as ih =>
    have hAvA : f.avoidsArr a = true := hArrs a List.mem_cons_self
    let aeMid : ArrEnv := fun k => if k = a then ae2 k else ae1 k
    have h1' : f.Holds (env, aeMid) :=
      (ArrProp.holds_congr_arr hAvA (fun k hk => by simp [aeMid, hk])).mp h1
    exact ih (fun k hk => by
        by_cases hka : k = a
        · subst hka; simp [aeMid]
        · simp [aeMid, hka, hEq k (by simp [List.mem_cons, hka, hk])])
      h1' (fun x hx => hArrs x (List.mem_cons_of_mem _ hx))

private theorem arrProp_holds_frame {vars arrs : List Nat} {p : ArrProp}
    {st st' : ArrState}
    (hVarAv : ∀ v ∈ vars, p.avoidsVar v = true)
    (hArrAv : ∀ a ∈ arrs, p.avoidsArr a = true)
    (hVarEq : ∀ v, v ∉ vars → st.1 v = st'.1 v)
    (hArrEq : ∀ a, a ∉ arrs → st.2 a = st'.2 a)
    (hValid : p.Holds st) : p.Holds st' := by
  have hArr := filterArrAvoidsArrs_holds (facts := [p]) (arrs := arrs)
    (env := st.1) (ae1 := st.2) (ae2 := st'.2)
    (by
      intro f hf
      simp only [List.mem_singleton] at hf
      subst f
      exact hValid) hArrEq p (by
      simp only [filterArrAvoidsArrs, List.mem_filter, List.mem_singleton]
      exact ⟨trivial, List.all_eq_true.mpr hArrAv⟩)
  exact filterArrAvoidsVars_holds (facts := [p]) (vars := vars)
    (env1 := st.1) (env2 := st'.1) (aenv := st'.2)
    (by
      intro f hf
      simp only [List.mem_singleton] at hf
      subst f
      exact hArr) hVarEq p (by
      simp only [filterArrAvoidsVars, List.mem_filter, List.mem_singleton]
      exact ⟨trivial, List.all_eq_true.mpr hVarAv⟩)

theorem arrCallInputState_preserves_prop (p : ArrProp) (st : ArrState)
    (scalarArgs : List (Nat × ArrExpr)) (arrayArgs : List (Nat × Nat))
    (hVar : ∀ id ∈ scalarArgs.map Prod.fst, p.avoidsVar id = true)
    (hArr : ∀ id ∈ arrayArgs.map Prod.fst, p.avoidsArr id = true)
    (hValid : p.Holds st) :
    p.Holds (arrCallInputState scalarArgs arrayArgs st) := by
  let input := arrCallInputState scalarArgs arrayArgs st
  have hArrInput : p.Holds (st.1, input.2) := by
    exact filterArrAvoidsArrs_holds (facts := [p]) (arrs := arrayArgs.map Prod.fst)
      (env := st.1) (ae1 := st.2) (ae2 := input.2)
      (by
        intro f hf
        simp only [List.mem_singleton] at hf
        subst f
        exact hValid)
      (fun a ha => (arrCallInputState_arr scalarArgs arrayArgs st a ha).symm)
      p (by
        simp only [filterArrAvoidsArrs, List.mem_filter, List.mem_singleton]
        exact ⟨trivial, List.all_eq_true.mpr hArr⟩)
  have hInputVar : p.Holds (input.1, input.2) := by
    exact filterArrAvoidsVars_holds (facts := [p]) (vars := scalarArgs.map Prod.fst)
      (env1 := st.1) (env2 := input.1) (aenv := input.2)
      (by
        intro f hf
        simp only [List.mem_singleton] at hf
        subst f
        exact hArrInput)
      (fun id hid => (arrCallInputState_var scalarArgs arrayArgs st id hid).symm)
      p (by
        simp only [filterArrAvoidsVars, List.mem_filter, List.mem_singleton]
        exact ⟨trivial, List.all_eq_true.mpr hVar⟩)
  simpa [input] using hInputVar

theorem eval_expr_congr_list {e : ArrExpr} {vars arrs : List Nat} {stA stB : ArrState}
    (hV : ∀ v ∈ vars, e.avoidsVar v = true) (hA : ∀ a ∈ arrs, e.avoidsArr a = true)
    (hEqV : ∀ v, v ∉ vars → stA.1 v = stB.1 v) (hEqA : ∀ a, a ∉ arrs → stA.2 a = stB.2 a) :
    e.eval stB = e.eval stA := by
  let p : ArrProp := .eq e (.const (e.eval stA))
  have hp0 : p.Holds (stA.1, stA.2) := rfl
  have hp1 : p.Holds (stA.1, stB.2) :=
    filterArrAvoidsArrs_holds (facts := [p]) (arrs := arrs)
      (env := stA.1) (ae1 := stA.2) (ae2 := stB.2)
      (by intro g hg; simp only [List.mem_singleton] at hg; subst g; exact hp0) hEqA p
      (by simp only [filterArrAvoidsArrs, List.mem_filter, List.mem_singleton, true_and,
          List.all_eq_true]
          intro a ha; simp [p, ArrProp.avoidsArr, ArrExpr.avoidsArr, hA a ha])
  exact filterArrAvoidsVars_holds (facts := [p]) (vars := vars)
    (env1 := stA.1) (env2 := stB.1) (aenv := stB.2)
    (by intro g hg; simp only [List.mem_singleton] at hg; subst g; exact hp1) hEqV p
    (by simp only [filterArrAvoidsVars, List.mem_filter, List.mem_singleton, true_and,
        List.all_eq_true]
        intro v hv; simp [p, ArrProp.avoidsVar, ArrExpr.avoidsVar, hV v hv])

def arrCallPreFrameSafe (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (pres : List ArrProp) : Bool :=
  pres.all fun p =>
    (scalarArgs.map Prod.fst).all p.avoidsVar &&
    (arrayArgs.map Prod.fst).all p.avoidsArr

def arrCallPreSubstSafe (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (facts : List ArrProp) : Bool :=
  facts.all fun p =>
    arrCallScalarSubstSafe scalarArgs (instantiateArrCallArrayArgs arrayArgs p)

def arrCallActualsSafe (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) : Bool :=
  scalarArgs.all (fun (_, e) =>
    (scalarArgs.map Prod.fst).all e.avoidsVar &&
    (arrayArgs.map Prod.fst).all e.avoidsArr) &&
  arrayArgs.all (fun (formal, actual) =>
    decide (actual = formal ∨ actual ∉ arrayArgs.map Prod.fst))

def arrCallArgsSafe (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) : Bool :=
  decide ((scalarArgs.map Prod.fst).Nodup ∧ (arrayArgs.map Prod.fst).Nodup) &&
    arrCallActualsSafe scalarArgs arrayArgs

def arrCallArgsStable (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (resultId : Nat) (outputs : List (Nat × Nat))
    (body : ArrFlow) : Bool :=
  scalarArgs.all (fun (_, e) =>
    (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)).all e.avoidsVar &&
    (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst).all e.avoidsArr) &&
  arrayArgs.all (fun (_, actual) =>
    !(body.assignedArrs ++ outputs.map Prod.fst).contains actual)

def arrCallScalarParamsSafe (scalarArgs : List (Nat × ArrExpr))
    (resultId : Nat) (body : ArrFlow) : Bool :=
  scalarArgs.all (fun (formal, _) => formal != resultId && !(body.assignedVars.contains formal))

def arrCallArrayParamsSafe (arrayArgs outputs : List (Nat × Nat))
    (body : ArrFlow) : Bool :=
  arrayArgs.all (fun (formal, _) =>
    !(body.assignedArrs.contains formal) && !(outputs.map Prod.fst).contains formal)

def arrCallOutputTargetsSafe (outputs : List (Nat × Nat)) (body : ArrFlow) : Bool :=
  outputs.all (fun (dst, _) => !(body.assignedArrs.contains dst))

def arrCallOutputAliasesSafe (outputs : List (Nat × Nat)) : Bool :=
  decide (outputs.map Prod.fst).Nodup &&
  outputs.all (fun (_, src) => !(outputs.map Prod.fst).contains src)

def arrCallPostSafe (resultParam resultId : Nat)
    (scalarArgs : List (Nat × ArrExpr)) (arrayArgs outputs : List (Nat × Nat))
    (posts : List ArrProp) : Bool :=
  posts.all fun p =>
    let withResult := if p.avoidsVar resultParam then p else substArrPropVar resultParam (.var resultId) p
    p.safeSubst resultParam (.var resultId) &&
      arrCallScalarSubstSafe scalarArgs
        (instantiateArrCallArrayArgs arrayArgs
          (instantiateArrCallArrayArgs (outputs.map fun (dst, src) => (src, dst)) withResult))

def arrCallPostFrameSafe (resultId : Nat) (outputs : List (Nat × Nat))
    (posts : List ArrProp) : Bool :=
  posts.all fun p =>
    p.avoidsVar resultId && (outputs.map Prod.fst).all p.avoidsArr

theorem instantiateArrCallProp_holds (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (p : ArrProp) (st : ArrState)
    (hSafe : arrCallScalarSubstSafe scalarArgs (instantiateArrCallArrayArgs arrayArgs p) = true)
    (hScalarEq : ∀ formal actual, (formal, actual) ∈ scalarArgs → st.1 formal = actual.eval st)
    (hArrayEq : ∀ formal actual, (formal, actual) ∈ arrayArgs → st.2 actual = st.2 formal) :
    (instantiateArrCallProp scalarArgs arrayArgs p).Holds st ↔ p.Holds st := by
  unfold instantiateArrCallProp
  exact (instantiateArrCallScalarArgs_holds scalarArgs _ st hSafe hScalarEq).trans
    (instantiateArrCallArrayArgs_holds arrayArgs p st hArrayEq)

private theorem instantiateArrCallPost_holds (resultParam resultId : Nat)
    (scalarArgs : List (Nat × ArrExpr)) (arrayArgs outputs : List (Nat × Nat))
    (p : ArrProp) (caller callee : ArrState) (result : Nat)
    (hPost : p.Holds callee)
    (hVarFresh : p.avoidsVar resultId = true)
    (hArrFresh : ∀ a ∈ outputs.map Prod.fst, p.avoidsArr a = true)
    (hResultSafe : p.safeSubst resultParam (.var resultId) = true)
    (hResultParam : caller.1 resultParam = result)
    (hCallerResult : caller.1 resultId = result)
    (hCallerVarEq : ∀ v, v ≠ resultId → callee.1 v = caller.1 v)
    (hCallerArrEq : ∀ a, a ∉ outputs.map Prod.fst → callee.2 a = caller.2 a)
    (hOutputEq : ∀ src dst, (src, dst) ∈ outputs.map (fun (dst, src) => (src, dst)) →
      caller.2 dst = caller.2 src)
    (hSafeScalar : arrCallScalarSubstSafe scalarArgs
      (instantiateArrCallArrayArgs arrayArgs
        (instantiateArrCallArrayArgs (outputs.map fun (dst, src) => (src, dst))
          (if p.avoidsVar resultParam then p else substArrPropVar resultParam (.var resultId) p))) = true)
    (hScalarEq : ∀ formal actual, (formal, actual) ∈ scalarArgs → caller.1 formal = actual.eval caller)
    (hArrayEq : ∀ formal actual, (formal, actual) ∈ arrayArgs → caller.2 actual = caller.2 formal) :
    (instantiateArrCallPost resultParam resultId scalarArgs arrayArgs outputs p).Holds caller := by
  let outputIds := outputs.map Prod.fst
  have hBase : p.Holds caller := arrProp_holds_frame
    (vars := [resultId]) (arrs := outputIds)
    (by intro v hv; simp only [List.mem_singleton] at hv; subst v; exact hVarFresh)
    hArrFresh
    (fun v hv => hCallerVarEq v (by simpa using hv))
    (by intro a ha; exact hCallerArrEq a ha) hPost
  let pResult := if p.avoidsVar resultParam then p else substArrPropVar resultParam (.var resultId) p
  have hPResult : pResult.Holds caller := by
    by_cases hAvoids : p.avoidsVar resultParam = true
    · simp [pResult, hAvoids, hBase]
    · have hEnv : (fun id => if id = resultParam then (ArrExpr.var resultId).eval caller else caller.1 id) = caller.1 := by
        funext id
        by_cases hId : id = resultParam
        · subst id
          simp [ArrExpr.eval, hResultParam, hCallerResult]
        · simp [hId]
      have hOriginal : p.Holds (fun id => if id = resultParam then (ArrExpr.var resultId).eval caller else caller.1 id, caller.2) := by
        rw [hEnv]
        exact hBase
      have hSubst := (substArrPropVar_holds_safe resultParam (.var resultId) p caller.1 caller.2
        hResultSafe).mpr hOriginal
      simpa [pResult, hAvoids] using hSubst
  let outputSubsts := outputs.map fun (dst, src) => (src, dst)
  have hAfterOutputs : (instantiateArrCallArrayArgs outputSubsts pResult).Holds caller :=
    (instantiateArrCallArrayArgs_holds outputSubsts pResult caller hOutputEq).mpr hPResult
  have hAfterArrays :
      (instantiateArrCallArrayArgs arrayArgs (instantiateArrCallArrayArgs outputSubsts pResult)).Holds caller :=
    (instantiateArrCallArrayArgs_holds arrayArgs (instantiateArrCallArrayArgs outputSubsts pResult)
      caller hArrayEq).mpr hAfterOutputs
  have hAfterScalars :
      (instantiateArrCallScalarArgs scalarArgs
        (instantiateArrCallArrayArgs arrayArgs (instantiateArrCallArrayArgs outputSubsts pResult))).Holds caller :=
    (instantiateArrCallScalarArgs_holds scalarArgs
      (instantiateArrCallArrayArgs arrayArgs (instantiateArrCallArrayArgs outputSubsts pResult))
      caller hSafeScalar hScalarEq).mpr hAfterArrays
  simpa [instantiateArrCallPost, instantiateArrCallProp, outputSubsts, pResult, outputIds] using hAfterScalars

def ArrFlow.checkBlockWithEvidence (certs : List ArrFunctionCertificate)
    (paramNames : List String) (paramWidths : List Nat)
    (retEnsures : ArrExpr → List ArrProp) (retEvidence : ArrEvidenceProvider)
    (facts : List ArrProp) :
    (flow : ArrFlow) → Except String { out : Option (List ArrProp) // ArrAccepted retEnsures facts flow out }
  | .ret value =>
    match hRet : collectArrReturnEvidence retEvidence facts (retEnsures value) with
    | some evidence => return ⟨none, .ret evidence.entails⟩
    | none =>
      let failed := (retEnsures value).find? (fun g =>
        !(proveArrPoint facts g || (retEvidence facts g).isSome)) |>.getD .tt
      throw ("unproved return postcondition" ++ findArrCounterexample paramNames paramWidths facts failed)
  | .cont => return ⟨some facts, .cont⟩
  | .unreachable =>
    if hRef : refuteArrFacts facts = true then
      return ⟨none, .unreachable hRef⟩
    else
      throw ("unreachable branch may be reachable" ++ findArrCounterexample paramNames paramWidths facts .ff)
  | .bind id value next => do
    let facts' := (if value.avoidsVar id then [.eq (.var id) value] else []) ++ filterArrAvoidsVars [id] facts
    let ⟨out, ev⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence facts'
    return ⟨out, .bind ev⟩
  | .branch guard yes no =>
    if hDec : guard.isDecidable = true then do
      let ⟨outY, evY⟩ ← yes.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence (guard :: facts)
      let ⟨outN, evN⟩ ← no.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence (.not guard :: facts)
      match hOY : outY, hON : outN with
      | none, none => return ⟨none, .branch hDec (hOY ▸ evY) (hON ▸ evN)⟩
      | _, _ => throw "branch requires both arms to return"
    else throw "branch guard must be quantifier-free"
  | .ifJoin guard yes no next =>
    if hDec : guard.isDecidable = true then do
      let ⟨outY, evY⟩ ← yes.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence (guard :: facts)
      let ⟨outN, evN⟩ ← no.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence (.not guard :: facts)
      let joined := joinArrFacts facts yes no outY outN
      let ⟨out, evNext⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence joined
      return ⟨out, .ifJoin hDec evY evN evNext⟩
    else throw "if guard must be quantifier-free"
  | .whileLoop guard invs measure body updates arrUpdates next =>
    if hDec : guard.isDecidable = true then
      if hMeasV : body.assignedVars.all (fun v => measure.avoidsVar v) = true then
        if hMeasA : body.assignedArrs.all (fun a => measure.avoidsArr a) = true then
          if hSafe : invs.all (safeLoopSubst updates) = true then
            let initEvidence := collectMappedArrEvidence retEvidence facts invs id
            if hInitEvidence : initEvidence.isSome then do
              let hInit := (initEvidence.get hInitEvidence).down
              let modVars := body.assignedVars ++ updates.map Prod.fst
              let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
              let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
              let loopFacts := guard :: invs ++ frameFacts
              let ⟨outBody, evBody⟩ ← body.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence loopFacts
              let checkPres : Except String (PLift (∀ outB, outBody = some outB →
                  (∀ inv ∈ invs, ArrFactsEntails outB (substLoopProp updates arrUpdates inv)) ∧
                  ArrFactsEntails outB (.lt (substLoopExpr updates arrUpdates measure) measure))) :=
                match hOB : outBody with
                | none => pure ⟨fun _ h => by simp at h⟩
                | some outB =>
                  match collectMappedArrEvidence retEvidence outB invs
                      (substLoopProp updates arrUpdates) with
                  | none =>
                    let failed := invs.find? (fun inv =>
                      (collectArrReturnEvidence retEvidence outB [substLoopProp updates arrUpdates inv]).isNone) |>.getD .tt
                    throw ("unproved while loop invariant preservation" ++
                      findArrCounterexample paramNames paramWidths outB (substLoopProp updates arrUpdates failed))
                  | some hInvs =>
                    match collectArrReturnEvidence retEvidence outB
                        [.lt (substLoopExpr updates arrUpdates measure) measure] with
                    | none =>
                      throw ("unproved while loop measure decrease" ++
                        findArrCounterexample paramNames paramWidths outB
                          (.lt (substLoopExpr updates arrUpdates measure) measure))
                    | some hMeasure =>
                      pure ⟨fun _ hEq => by
                        cases hEq
                        exact ⟨hInvs.down, hMeasure.entails _ (by simp)⟩⟩
              let ⟨hPres⟩ ← checkPres
              let postFacts := .not guard :: invs ++ frameFacts
              let ⟨out, evNext⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence postFacts
              return ⟨out, .whileLoop hDec
                (fun v hv => List.all_eq_true.mp hMeasV v hv)
                (fun a ha => List.all_eq_true.mp hMeasA a ha)
                (fun inv hInv => List.all_eq_true.mp hSafe inv hInv)
                (fun inv hInv => hInit inv hInv)
                evBody hPres evNext⟩
            else
              let failed := invs.find? (fun inv =>
                (collectArrReturnEvidence retEvidence facts [inv]).isNone) |>.getD .tt
              throw ("unproved while loop invariant entry" ++ findArrCounterexample paramNames paramWidths facts failed)
          else throw "while loop invariant uses unsupported quantifier variable capture"
        else throw "while loop measure modified by body"
      else throw "while loop measure modified by body"
    else throw "while guard must be quantifier-free"
  | .forRange idx lo hi invs body updates arrUpdates next =>
    let upd := (idx, ArrExpr.add (.var idx) (.const 1)) :: updates
    let modVars := idx :: (body.assignedVars ++ updates.map Prod.fst)
    let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
    if hIdxNotIn : !(idx ∈ body.assignedVars) then
      have hIdxNotIn' : idx ∉ body.assignedVars := by simpa using hIdxNotIn
      if hIdxNotUpd : !(idx ∈ updates.map Prod.fst) then
        have hIdxNotUpd' : idx ∉ updates.map Prod.fst := by simpa using hIdxNotUpd
        if hLoV : modVars.all (fun v => lo.avoidsVar v) = true then
          if hHiV : modVars.all (fun v => hi.avoidsVar v) = true then
            if hLoA : modArrs.all (fun a => lo.avoidsArr a) = true then
              if hHiA : modArrs.all (fun a => hi.avoidsArr a) = true then
                if hSafe : invs.all (safeLoopSubst upd) = true then
                  let entryEvidence := collectArrReturnEvidence retEvidence facts [.le lo hi]
                  if hEntryEvidence : entryEvidence.isSome then
                    let hEntry := (entryEvidence.get hEntryEvidence).entails _ (by simp)
                    let initFacts := .eq (.var idx) lo :: filterArrAvoidsVars [idx] facts
                    let initEvidence := collectMappedArrEvidence retEvidence initFacts invs id
                    if hInitEvidence : initEvidence.isSome then do
                      let hInit := (initEvidence.get hInitEvidence).down
                      let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
                      let loopFacts := .le lo (.var idx) :: .lt (.var idx) hi :: invs ++ frameFacts
                      let ⟨outBody, evBody⟩ ← body.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence loopFacts
                      let checkPres : Except String (PLift (∀ outB, outBody = some outB →
                          ∀ inv ∈ invs, ArrFactsEntails outB (substLoopProp upd arrUpdates inv))) :=
                        match hOB : outBody with
                        | none => pure ⟨fun _ h => by simp at h⟩
                        | some outB =>
                          match collectMappedArrEvidence retEvidence outB invs
                              (substLoopProp upd arrUpdates) with
                          | some hInvs =>
                            pure ⟨fun _ hEq inv hInv => by cases hEq; exact hInvs.down inv hInv⟩
                          | none =>
                            let failed := invs.find? (fun inv =>
                              (collectArrReturnEvidence retEvidence outB [substLoopProp upd arrUpdates inv]).isNone) |>.getD .tt
                            throw ("unproved for loop invariant preservation" ++
                              findArrCounterexample paramNames paramWidths outB (substLoopProp upd arrUpdates failed))
                      let ⟨hPres⟩ ← checkPres
                      let postFacts := .eq (.var idx) hi :: invs ++ frameFacts
                      let ⟨out, evNext⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence postFacts
                      return ⟨out, .forRange hIdxNotIn' hIdxNotUpd'
                        (fun v hv => List.all_eq_true.mp hLoV v hv)
                        (fun v hv => List.all_eq_true.mp hHiV v hv)
                        (fun a ha => List.all_eq_true.mp hLoA a ha)
                        (fun a ha => List.all_eq_true.mp hHiA a ha)
                        (fun inv hInv => List.all_eq_true.mp hSafe inv hInv)
                        hEntry
                        (fun inv hInv => hInit inv hInv)
                        evBody hPres evNext⟩
                    else
                      let failed := invs.find? (fun inv =>
                        (collectArrReturnEvidence retEvidence initFacts [inv]).isNone) |>.getD .tt
                      throw ("unproved for loop invariant entry" ++ findArrCounterexample paramNames paramWidths initFacts failed)
                  else
                    throw ("unproved for loop range" ++ findArrCounterexample paramNames paramWidths facts (.le lo hi))
                else throw "for loop invariant uses unsupported quantifier variable capture"
              else throw "for loop upper bound modified by body"
            else throw "for loop lower bound modified by body"
          else throw "for loop upper bound modified by body"
        else throw "for loop lower bound modified by body"
      else throw "for loop index cannot be in updates"
    else throw "for loop index cannot be reassigned in body"
  | .obligations goals next =>
    let provider := if next.isReturnTail then retEvidence else fun _ _ => none
    match hGoals : collectArrReturnEvidence provider facts goals with
    | some evidence => do
      let ⟨out, evNext⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence (goals ++ facts)
      return ⟨out, .obligations evidence.entails evNext⟩
    | none =>
      let failed := goals.find? (fun g =>
        !(proveArrPoint facts g || (next.isReturnTail && (retEvidence facts g).isSome))) |>.getD .tt
      throw (s!"unproved obligation: {debugArrProp failed}" ++
                findArrCounterexample paramNames paramWidths facts failed)
  | .assert clauses next =>
    if hClauses : clauses.all (proveArrPoint facts) = true then do
      let ⟨out, evNext⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence (clauses ++ facts)
      return ⟨out, .assert (fun c hc => List.all_eq_true.mp hClauses c hc) evNext⟩
    else
      let failed := clauses.find? (fun c => !proveArrPoint facts c) |>.getD .tt
      throw ("unproved assertion" ++ findArrCounterexample paramNames paramWidths facts failed)
  | .arrayInit arrId elems next =>
    if hAv : elems.all (·.avoidsArr arrId) = true then do
      let facts' := .eq (.arrLen arrId) (.const elems.length) ::
        (elems.zipIdx.map fun (e, i) => ArrProp.eq (.select (.var arrId) (.const i)) e) ++
        filterArrAvoidsArrs [arrId] facts
      let ⟨out, evNext⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence facts'
      return ⟨out, .arrayInit (fun e he => List.all_eq_true.mp hAv e he) evNext⟩
    else throw "array initializer cannot reference itself"
  | .arrayRead dstId arrId idx next =>
    if hBound : proveArrPoint facts (.lt idx (.arrLen arrId)) = true then do
      let facts' := (if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
        filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)
      let ⟨out, evNext⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence facts'
      return ⟨out, .arrayRead hBound evNext⟩
    else throw ("unproved array read bounds" ++ findArrCounterexample paramNames paramWidths facts (.lt idx (.arrLen arrId)))
  | .arrayWrite dstArrId srcArrId idx val next =>
    if hNe : dstArrId ≠ srcArrId then
      if hAvIdx : idx.avoidsArr dstArrId = true then
        if hAvVal : val.avoidsArr dstArrId = true then
          if hBound : proveArrPoint facts (.lt idx (.arrLen srcArrId)) = true then do
            let facts' := .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
              .eq (.select (.var dstArrId) idx) val ::
              disjointWriteFacts dstArrId srcArrId idx facts ++
              writePreservesForall dstArrId srcArrId idx facts ++
              filterArrAvoidsArrs [dstArrId] (.lt idx (.arrLen srcArrId) :: facts)
            let ⟨out, evNext⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence facts'
            return ⟨out, .arrayWrite hNe hAvIdx hAvVal hBound evNext⟩
          else throw ("unproved array write bounds" ++ findArrCounterexample paramNames paramWidths facts (.lt idx (.arrLen srcArrId)))
        else throw "array write value cannot reference destination array version"
      else throw "array write index cannot reference destination array version"
    else throw "array write destination must be a fresh array version"
  | .arraySwap dstArrId srcArrId i j next =>
    if hNe : dstArrId ≠ srcArrId then
      if hAvI : i.avoidsArr dstArrId = true then
        if hAvJ : j.avoidsArr dstArrId = true then
          if hBoundI : proveArrPoint facts (.lt i (.arrLen srcArrId)) = true then
            if hBoundJ : proveArrPoint facts (.lt j (.arrLen srcArrId)) = true then do
              let facts' := .perm dstArrId srcArrId ::
                .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
                .eq (.select (.var dstArrId) i) (.select (.var srcArrId) j) ::
                .eq (.select (.var dstArrId) j) (.select (.var srcArrId) i) ::
                disjointSwapFacts dstArrId srcArrId i j facts ++
                filterArrAvoidsArrs [dstArrId] (.lt i (.arrLen srcArrId) :: .lt j (.arrLen srcArrId) :: facts)
              let ⟨out, evNext⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence facts'
              return ⟨out, .arraySwap hNe hAvI hAvJ hBoundI hBoundJ evNext⟩
            else throw ("unproved array swap second index bounds" ++ findArrCounterexample paramNames paramWidths facts (.lt j (.arrLen srcArrId)))
          else throw ("unproved array swap first index bounds" ++ findArrCounterexample paramNames paramWidths facts (.lt i (.arrLen srcArrId)))
        else throw "array swap second index cannot reference destination array version"
      else throw "array swap first index cannot reference destination array version"
    else throw "array swap destination must be a fresh array version"
  | .arrayCopy dstArrId srcArrId next =>
    if hNe : dstArrId ≠ srcArrId then do
      let fr := filterArrAvoidsArrs [dstArrId] facts
      let facts' := .perm dstArrId srcArrId :: .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
        (fr.map (substArrId srcArrId dstArrId)) ++ fr
      let ⟨out, evNext⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths retEnsures retEvidence facts'
      return ⟨out, .arrayCopy hNe evNext⟩
    else throw "array copy destination must be a fresh array version"
  | .call callee scalarArgs arrayArgs resultId outputs preconditions postconditions body next =>
    match certs.find? (fun cert => cert.name == callee) with
    | none => throw s!"no verified function contract for '{callee}'"
    | some cert =>
      if hBodyEqB : cert.flow == body then
        if hOutB : cert.out == none then
          if hRetB : cert.flow.returnsThroughVar cert.resultId = true then
            if hPreShapeB : preconditions == instantiateArrCallFacts scalarArgs arrayArgs cert.facts then
              if hPostShapeB : postconditions == instantiateArrCallPosts cert.resultId resultId
                  scalarArgs arrayArgs outputs cert.postconditions then
                if hPreSafe : arrCallPreSubstSafe scalarArgs arrayArgs cert.facts = true then
                  if hPreFrame : arrCallPreFrameSafe scalarArgs arrayArgs preconditions = true then
                    if hArgsSafe : arrCallArgsSafe scalarArgs arrayArgs = true then
                      if hArgsStable : arrCallArgsStable scalarArgs arrayArgs resultId outputs body = true then
                        if hParamsScalar : arrCallScalarParamsSafe scalarArgs resultId body = true then
                          if hParamsArray : arrCallArrayParamsSafe arrayArgs outputs body = true then
                            if hTargets : arrCallOutputTargetsSafe outputs body = true then
                              if hAliases : arrCallOutputAliasesSafe outputs = true then
                                if hPostFrame : arrCallPostFrameSafe resultId outputs cert.postconditions = true then
                                  if hPostSafe : arrCallPostSafe cert.resultId resultId scalarArgs
                                      arrayArgs outputs cert.postconditions = true then
                                    if hPre : preconditions.all (proveArrPoint facts) = true then do
                                      let frameVars := resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)
                                      let frameArrs := arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst
                                      let frameFacts := filterArrAvoidsArrs frameArrs
                                        (filterArrAvoidsVars frameVars facts)
                                      have hParamsScalarAll : ∀ formal actual, (formal, actual) ∈ scalarArgs →
                                          ((formal != resultId) = true) ∧
                                            (!(body.assignedVars.contains formal) = true) := by
                                        intro formal actual hMem
                                        have h := List.all_eq_true.mp hParamsScalar (formal, actual) hMem
                                        simpa [arrCallScalarParamsSafe, Bool.and_eq_true] using h
                                      have hParamsArrayAll : ∀ formal actual, (formal, actual) ∈ arrayArgs →
                                          (!(body.assignedArrs.contains formal) = true) ∧
                                            (!(outputs.map Prod.fst).contains formal = true) := by
                                        intro formal actual hMem
                                        have h := List.all_eq_true.mp hParamsArray (formal, actual) hMem
                                        simpa [arrCallArrayParamsSafe, Bool.and_eq_true] using h
                                      have hTargetsAll : ∀ dst src, (dst, src) ∈ outputs →
                                          !(body.assignedArrs.contains dst) = true := by
                                        intro dst src hMem
                                        have h := List.all_eq_true.mp hTargets (dst, src) hMem
                                        simpa [arrCallOutputTargetsSafe] using h
                                      have hAliasParts :
                                          decide (outputs.map Prod.fst).Nodup = true ∧
                                            outputs.all (fun (_, src) => !(outputs.map Prod.fst).contains src) = true := by
                                        simpa [arrCallOutputAliasesSafe, Bool.and_eq_true] using hAliases
                                      have hOutputsNodup : (outputs.map Prod.fst).Nodup :=
                                        of_decide_eq_true hAliasParts.1
                                      have hArgsStableParts :
                                          (scalarArgs.all (fun (_, e) =>
                                            (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)).all e.avoidsVar &&
                                            (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst).all e.avoidsArr) = true) ∧
                                          (arrayArgs.all (fun (_, actual) =>
                                            !(body.assignedArrs ++ outputs.map Prod.fst).contains actual) = true) := by
                                        simpa [arrCallArgsStable, Bool.and_eq_true] using hArgsStable
                                      have hPreFrameAll : ∀ p ∈ preconditions,
                                          (scalarArgs.map Prod.fst).all p.avoidsVar = true ∧
                                            (arrayArgs.map Prod.fst).all p.avoidsArr = true := by
                                        intro p hp
                                        have h := List.all_eq_true.mp hPreFrame p hp
                                        simpa [arrCallPreFrameSafe, Bool.and_eq_true] using h
                                      have hPreSafeAll : ∀ f ∈ cert.facts,
                                          arrCallScalarSubstSafe scalarArgs
                                            (instantiateArrCallArrayArgs arrayArgs f) = true := by
                                        intro f hf
                                        have h := List.all_eq_true.mp hPreSafe f hf
                                        simpa [arrCallPreSubstSafe] using h
                                      have hPostFrameAll : ∀ p ∈ cert.postconditions,
                                          p.avoidsVar resultId = true ∧
                                            (outputs.map Prod.fst).all p.avoidsArr = true := by
                                        intro p hp
                                        have h := List.all_eq_true.mp hPostFrame p hp
                                        simpa [arrCallPostFrameSafe, Bool.and_eq_true] using h
                                      have hPostSafeAll : ∀ p ∈ cert.postconditions,
                                          p.safeSubst cert.resultId (.var resultId) = true ∧
                                            arrCallScalarSubstSafe scalarArgs
                                              (instantiateArrCallArrayArgs arrayArgs
                                                (instantiateArrCallArrayArgs
                                                  (outputs.map fun (dst, src) => (src, dst))
                                                  (if p.avoidsVar cert.resultId then p else
                                                    substArrPropVar cert.resultId (.var resultId) p))) = true := by
                                        intro p hp
                                        have h := List.all_eq_true.mp hPostSafe p hp
                                        simpa [arrCallPostSafe, Bool.and_eq_true] using h
                                      let ⟨out, evNext⟩ ← next.checkBlockWithEvidence certs paramNames paramWidths
                                        retEnsures retEvidence (postconditions ++ frameFacts)
                                      let flowEq : cert.flow = body := beq_iff_eq.mp hBodyEqB
                                      let outEq : cert.out = none := beq_iff_eq.mp hOutB
                                      let preEq : preconditions = instantiateArrCallFacts scalarArgs arrayArgs cert.facts :=
                                        beq_iff_eq.mp hPreShapeB
                                      let postEq : postconditions = instantiateArrCallPosts cert.resultId resultId
                                          scalarArgs arrayArgs outputs cert.postconditions := beq_iff_eq.mp hPostShapeB
                                      have callAccepted :
                                          ∀ fuel st, (∀ f ∈ facts, f.Holds st) →
                                            ∃ callSt, ArrFlow.runCallAux fuel st scalarArgs arrayArgs resultId outputs body =
                                              some callSt ∧
                                              (∀ p ∈ postconditions, p.Holds callSt) ∧
                                              (∀ f ∈ frameFacts, f.Holds callSt) := by
                                        intro fuel st hValid
                                        let input := arrCallInputState scalarArgs arrayArgs st
                                        have hArgsParts :
                                            decide ((scalarArgs.map Prod.fst).Nodup ∧
                                              (arrayArgs.map Prod.fst).Nodup) = true ∧
                                            arrCallActualsSafe scalarArgs arrayArgs = true := by
                                          simpa [arrCallArgsSafe] using hArgsSafe
                                        have hIdsNodup : (scalarArgs.map Prod.fst).Nodup ∧
                                            (arrayArgs.map Prod.fst).Nodup := of_decide_eq_true hArgsParts.1
                                        have hScalarNodup := hIdsNodup.1
                                        have hArrayNodup := hIdsNodup.2
                                        have hActualSafe :
                                            (scalarArgs.all (fun (_, e) =>
                                              (scalarArgs.map Prod.fst).all e.avoidsVar &&
                                              (arrayArgs.map Prod.fst).all e.avoidsArr) = true) ∧
                                            (arrayArgs.all (fun (formal, actual) =>
                                              decide (actual = formal ∨
                                                actual ∉ arrayArgs.map Prod.fst)) = true) := by
                                          simpa [arrCallActualsSafe, Bool.and_eq_true] using hArgsParts.2
                                        have hInputScalarEq : ∀ formal actual, (formal, actual) ∈ scalarArgs →
                                            input.1 formal = actual.eval input := by
                                          intro formal actual hMem
                                          have hBound := arrCallInputState_scalar_arg scalarArgs arrayArgs st
                                            formal actual hScalarNodup hMem
                                          have hActual : actual.eval input = actual.eval st :=
                                            eval_expr_congr_list
                                              (vars := scalarArgs.map Prod.fst) (arrs := arrayArgs.map Prod.fst)
                                              (by
                                                intro v hv
                                                have hAll := List.all_eq_true.mp hActualSafe.1
                                                have hEntry := hAll (formal, actual) hMem
                                                have hEntryParts :
                                                    (scalarArgs.map Prod.fst).all actual.avoidsVar = true ∧
                                                      (arrayArgs.map Prod.fst).all actual.avoidsArr = true := by
                                                  simpa only [Bool.and_eq_true] using hEntry
                                                exact List.all_eq_true.mp hEntryParts.1 v hv)
                                              (by
                                                intro a ha
                                                have hAll := List.all_eq_true.mp hActualSafe.1
                                                have hEntry := hAll (formal, actual) hMem
                                                have hEntryParts :
                                                    (scalarArgs.map Prod.fst).all actual.avoidsVar = true ∧
                                                      (arrayArgs.map Prod.fst).all actual.avoidsArr = true := by
                                                  simpa only [Bool.and_eq_true] using hEntry
                                                exact List.all_eq_true.mp hEntryParts.2 a ha)
                                              (fun v hv => (arrCallInputState_var scalarArgs arrayArgs st v hv).symm)
                                              (fun a ha => (arrCallInputState_arr scalarArgs arrayArgs st a ha).symm)
                                          exact hBound.trans hActual.symm
                                        have hInputActualEq : ∀ formal actual, (formal, actual) ∈ arrayArgs →
                                            input.2 actual = st.2 actual := by
                                          intro formal actual hMem
                                          have hFormal := arrCallInputState_array_arg scalarArgs arrayArgs st
                                            formal actual hArrayNodup hMem
                                          by_cases hSame : actual = formal
                                          · subst actual
                                            simpa [input] using hFormal
                                          · have hNoActual : actual ∉ arrayArgs.map Prod.fst := by
                                              intro hMemActual
                                              have hSafe := List.all_eq_true.mp hActualSafe.2 (formal, actual) hMem
                                              rcases of_decide_eq_true hSafe with hSameFormal | hNoPair
                                              · exact hSame hSameFormal
                                              · exact hNoPair hMemActual
                                            simpa [input] using
                                              arrCallInputState_arr scalarArgs arrayArgs st actual hNoActual
                                        have hInputArrayEq : ∀ formal actual, (formal, actual) ∈ arrayArgs →
                                            input.2 actual = input.2 formal := by
                                          intro formal actual hMem
                                          have hFormal := arrCallInputState_array_arg scalarArgs arrayArgs st
                                            formal actual hArrayNodup hMem
                                          have hFormalInput : input.2 formal = st.2 actual := by
                                            simpa [input] using hFormal
                                          exact (hInputActualEq formal actual hMem).trans hFormalInput.symm
                                        have hInputFacts : ∀ f ∈ cert.facts, f.Holds input := by
                                          intro f hMem
                                          have hInstMem : instantiateArrCallProp scalarArgs arrayArgs f ∈ preconditions := by
                                            rw [preEq]
                                            exact List.mem_map.mpr ⟨f, hMem, rfl⟩
                                          have hInst : (instantiateArrCallProp scalarArgs arrayArgs f).Holds st :=
                                            proveArrPoint_sound facts _ st
                                              (List.all_eq_true.mp hPre _ hInstMem) hValid
                                          have hInstFrame := hPreFrameAll
                                            (instantiateArrCallProp scalarArgs arrayArgs f) hInstMem
                                          have hInputInst := arrCallInputState_preserves_prop
                                            (instantiateArrCallProp scalarArgs arrayArgs f) st scalarArgs arrayArgs
                                            (fun id hid => List.all_eq_true.mp hInstFrame.1 id hid)
                                            (fun a ha => List.all_eq_true.mp hInstFrame.2 a ha)
                                            hInst
                                          have hSafeF := hPreSafeAll f hMem
                                          exact (instantiateArrCallProp_holds scalarArgs arrayArgs f input hSafeF
                                            hInputScalarEq hInputArrayEq).mp hInputInst
                                        have hAccepted := cert.runSafe fuel input hInputFacts
                                        cases hBodyRun : cert.flow.runAux fuel input with
                                        | none => exact False.elim (hAccepted.1 (by simpa [flowEq] using hBodyRun))
                                        | some res =>
                                          rcases res with ⟨calleeSt, retVal⟩
                                          cases retVal with
                                          | none =>
                                            have hBodyContinue : body.runAux fuel input = some (calleeSt, none) := by
                                              simpa [flowEq] using hBodyRun
                                            have hCertContinue : cert.flow.runAux fuel input = some (calleeSt, none) := by
                                              simpa [flowEq] using hBodyContinue
                                            obtain ⟨outFacts, hOutSome, _⟩ := hAccepted.2 calleeSt hCertContinue
                                            simp [outEq] at hOutSome
                                          | some result =>
                                            have hBodyReturn : body.runAux fuel input = some (calleeSt, some result) := by
                                              simpa [flowEq] using hBodyRun
                                            let callSt := arrCallOutputState resultId outputs result st calleeSt
                                            have hRunCall : ArrFlow.runCallAux fuel st scalarArgs arrayArgs resultId outputs body =
                                                some callSt := by
                                              simp [ArrFlow.runCallAux, input, hBodyReturn, callSt]
                                            have hRetPosts := cert.returnPosts fuel input calleeSt result
                                              hInputFacts hBodyRun
                                            have hRetId : calleeSt.1 cert.resultId = result :=
                                              ArrFlow.runAux_return_through_var cert.resultId
                                                hRetB fuel input calleeSt result hBodyRun
                                            have hCallResult : callSt.1 resultId = result := by
                                              simp [callSt, arrCallOutputState, updateEnv]
                                            have hCallFormalResult : callSt.1 cert.resultId = result := by
                                              by_cases hEq : cert.resultId = resultId
                                              · simpa [hEq] using hCallResult
                                              · rw [arrCallOutputState_var resultId outputs result st calleeSt
                                                  cert.resultId hEq]
                                                exact hRetId
                                            have hBodyPres := ArrFlow.runAux_preserves_unassigned fuel input
                                              calleeSt (some result) body hBodyReturn
                                            have hCallVarEq : ∀ v, v ∉ frameVars → st.1 v = callSt.1 v := by
                                              intro v hv
                                              have hvParts : v ≠ resultId ∧ v ∉ scalarArgs.map Prod.fst ∧
                                                  v ∉ body.assignedVars := by
                                                simpa [frameVars, List.mem_cons, List.mem_append] using hv
                                              have hInput := arrCallInputState_var scalarArgs arrayArgs st v hvParts.2.1
                                              have hOut := arrCallOutputState_var resultId outputs result st calleeSt
                                                v hvParts.1
                                              exact hInput.symm.trans ((hBodyPres.1 v hvParts.2.2).trans hOut.symm)
                                            have hCallArrEq : ∀ a, a ∉ frameArrs → st.2 a = callSt.2 a := by
                                              intro a ha
                                              have haParts : a ∉ arrayArgs.map Prod.fst ∧ a ∉ body.assignedArrs ∧
                                                  a ∉ outputs.map Prod.fst := by
                                                simpa [frameArrs, List.mem_append] using ha
                                              have hInput := arrCallInputState_arr scalarArgs arrayArgs st a haParts.1
                                              have hOut := arrCallOutputState_arr resultId outputs result st calleeSt a haParts.2.2
                                              exact hInput.symm.trans ((hBodyPres.2 a haParts.2.1).trans hOut.symm)
                                            have hVarFiltered : ∀ f ∈ filterArrAvoidsVars frameVars facts,
                                                f.Holds (callSt.1, st.2) :=
                                              filterArrAvoidsVars_holds (facts := facts) (vars := frameVars)
                                                (env1 := st.1) (env2 := callSt.1) (aenv := st.2)
                                                hValid hCallVarEq
                                            have hFrame : ∀ f ∈ frameFacts, f.Holds callSt := by
                                              intro f hf
                                              exact filterArrAvoidsArrs_holds
                                                (facts := filterArrAvoidsVars frameVars facts)
                                                (arrs := frameArrs) (env := callSt.1) (ae1 := st.2) (ae2 := callSt.2)
                                                hVarFiltered hCallArrEq f hf
                                            have hPost : ∀ p ∈ postconditions, p.Holds callSt := by
                                              intro p hp
                                              rw [postEq] at hp
                                              obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hp
                                              have hPostParts := hPostSafeAll orig hOrig
                                              have hFrameParts := hPostFrameAll orig hOrig
                                              have hOutputEq : ∀ src dst,
                                                  (src, dst) ∈ outputs.map (fun (dst, src) => (src, dst)) →
                                                  callSt.2 dst = callSt.2 src := by
                                                intro src dst hMem
                                                obtain ⟨⟨dst', src'⟩, hOut, hEq⟩ := List.mem_map.mp hMem
                                                have hPairEq : (src', dst') = (src, dst) := by simpa using hEq
                                                have hParts := Prod.mk.inj hPairEq
                                                have hSrcEq : src = src' := hParts.1.symm
                                                have hDstEq : dst = dst' := hParts.2.symm
                                                subst src
                                                subst dst
                                                have hFresh : src' ∉ outputs.map Prod.fst := by
                                                  have hFreshBool := List.all_eq_true.mp hAliasParts.2
                                                    (dst', src') hOut
                                                  simpa using hFreshBool
                                                have hOutEq := arrCallOutputState_output_eq resultId outputs result st
                                                  calleeSt dst' src' hOutputsNodup hFresh hOut
                                                simpa [callSt] using hOutEq
                                              have hScalarEq : ∀ formal actual, (formal, actual) ∈ scalarArgs →
                                                  callSt.1 formal = actual.eval callSt := by
                                                intro formal actual hMem
                                                have hFormalInput := arrCallInputState_scalar_arg scalarArgs arrayArgs st
                                                  formal actual hScalarNodup hMem
                                                have hFormalBody : input.1 formal = calleeSt.1 formal :=
                                                  hBodyPres.1 formal (by
                                                    rcases hParamsScalarAll formal actual hMem with
                                                      ⟨_, hNotAssignedBool⟩
                                                    have hNotAssigned : formal ∉ body.assignedVars := by
                                                      simpa using hNotAssignedBool
                                                    exact hNotAssigned)
                                                have hFormalOutput : callSt.1 formal = calleeSt.1 formal :=
                                                  arrCallOutputState_var resultId outputs result st calleeSt formal
                                                    (by
                                                      rcases hParamsScalarAll formal actual hMem with
                                                        ⟨hNotResultBool, _⟩
                                                      have hNotResult : formal ≠ resultId := by
                                                        simpa using hNotResultBool
                                                      intro hEq
                                                      exact hNotResult hEq)
                                                have hEval : actual.eval callSt = actual.eval st :=
                                                  eval_expr_congr_list (vars := frameVars) (arrs := frameArrs)
                                                    (by
                                                      have hAll := List.all_eq_true.mp hArgsStableParts.1 (formal, actual) hMem
                                                      have hParts : frameVars.all actual.avoidsVar = true ∧
                                                          frameArrs.all actual.avoidsArr = true := by
                                                        simpa [frameVars, frameArrs, Bool.and_eq_true] using hAll
                                                      exact List.all_eq_true.mp hParts.1)
                                                    (by
                                                      have hAll := List.all_eq_true.mp hArgsStableParts.1 (formal, actual) hMem
                                                      have hParts : frameVars.all actual.avoidsVar = true ∧
                                                          frameArrs.all actual.avoidsArr = true := by
                                                        simpa [frameVars, frameArrs, Bool.and_eq_true] using hAll
                                                      exact List.all_eq_true.mp hParts.2)
                                                    hCallVarEq hCallArrEq
                                                exact hFormalOutput.trans (hFormalBody.symm.trans (hFormalInput.trans hEval.symm))
                                              have hArrayEq : ∀ formal actual, (formal, actual) ∈ arrayArgs →
                                                  callSt.2 actual = callSt.2 formal := by
                                                intro formal actual hMem
                                                have hFormalInput := arrCallInputState_array_arg scalarArgs arrayArgs st
                                                  formal actual hArrayNodup hMem
                                                have hFormalBody : input.2 formal = calleeSt.2 formal :=
                                                  hBodyPres.2 formal (by
                                                    rcases hParamsArrayAll formal actual hMem with
                                                      ⟨hNotAssignedBool, _⟩
                                                    have hNotAssigned : formal ∉ body.assignedArrs := by
                                                      simpa using hNotAssignedBool
                                                    exact hNotAssigned)
                                                have hFormalOutput : callSt.2 formal = calleeSt.2 formal :=
                                                  arrCallOutputState_arr resultId outputs result st calleeSt formal
                                                    (by
                                                      rcases hParamsArrayAll formal actual hMem with
                                                        ⟨_, hNotOutputBool⟩
                                                      have hNotOutput : formal ∉ outputs.map Prod.fst := by
                                                        simpa using hNotOutputBool
                                                      exact hNotOutput)
                                                have hInputActual := hInputActualEq formal actual hMem
                                                have hActualStable : callSt.2 actual = st.2 actual := by
                                                  have hNotBoth : actual ∉ body.assignedArrs ++ outputs.map Prod.fst := by
                                                    have hArrSafe := List.all_eq_true.mp hArgsStableParts.2 (formal, actual) hMem
                                                    simpa using hArrSafe
                                                  have hBodyNot : actual ∉ body.assignedArrs := by
                                                    intro hMemArr
                                                    exact hNotBoth (List.mem_append_left _ hMemArr)
                                                  have hOutNot : actual ∉ outputs.map Prod.fst := by
                                                    intro hMemArr
                                                    exact hNotBoth (List.mem_append_right _ hMemArr)
                                                  exact (arrCallOutputState_arr resultId outputs result st calleeSt actual hOutNot).trans
                                                    ((hBodyPres.2 actual hBodyNot).symm.trans hInputActual)
                                                exact hActualStable.trans
                                                  (hFormalInput.symm.trans (hFormalBody.trans hFormalOutput.symm))
                                              have hCalleeVarEq : ∀ v, v ≠ resultId → calleeSt.1 v = callSt.1 v := by
                                                intro v hv
                                                exact (arrCallOutputState_var resultId outputs result st calleeSt v hv).symm
                                              have hCalleeArrEq : ∀ a, a ∉ outputs.map Prod.fst →
                                                  calleeSt.2 a = callSt.2 a := by
                                                intro a ha
                                                exact (arrCallOutputState_arr resultId outputs result st calleeSt a ha).symm
                                              exact instantiateArrCallPost_holds cert.resultId resultId
                                                scalarArgs arrayArgs outputs orig callSt calleeSt result
                                                (hRetPosts orig hOrig)
                                                hFrameParts.1
                                                (fun a ha => List.all_eq_true.mp hFrameParts.2 a ha)
                                                hPostParts.1
                                                hCallFormalResult hCallResult hCalleeVarEq hCalleeArrEq hOutputEq
                                                hPostParts.2 hScalarEq hArrayEq
                                            exact ⟨callSt, hRunCall, hPost, hFrame⟩
                                      return ⟨out, .call callAccepted evNext⟩
                                    else throw "unproved call precondition"
                                  else throw "call postcondition substitution is unsafe"
                                else throw "call postconditions reference caller output slots"
                              else throw "call output arrays alias their own source slots"
                            else throw "call output array is modified by the callee body"
                          else throw "call array parameter aliases a callee local slot"
                        else throw "call scalar parameter aliases a callee local slot"
                      else throw "call argument changes during callee execution"
                    else throw "call arguments alias callee parameter slots"
                  else throw "call precondition refers to a callee parameter slot"
                else throw "call precondition substitution is unsafe"
              else throw "call postconditions do not match the verified contract"
            else throw "call preconditions do not match the verified contract"
          else throw "callee return value is not normalized through its result slot"
        else throw "callee certificate permits fallthrough"
      else throw s!"call body does not match verified contract for '{callee}'"

/-- Compatibility wrapper: use only the built-in point prover. -/
def ArrFlow.checkBlockWith (certs : List ArrFunctionCertificate)
    (paramNames : List String) (paramWidths : List Nat)
    (retEnsures : ArrExpr → List ArrProp) (facts : List ArrProp) :
    (flow : ArrFlow) → Except String { out : Option (List ArrProp) // ArrAccepted retEnsures facts flow out } :=
  fun flow => flow.checkBlockWithEvidence certs paramNames paramWidths retEnsures
    (fun _ _ => none) facts

def ArrFlow.checkBlock (paramNames : List String) (paramWidths : List Nat)
    (retEnsures : ArrExpr → List ArrProp) (facts : List ArrProp) (flow : ArrFlow) :
    Except String { out : Option (List ArrProp) // ArrAccepted retEnsures facts flow out } :=
  flow.checkBlockWith [] paramNames paramWidths retEnsures facts

private theorem zipIdx_mem {α : Type _} {l : List α} {e : α} {i : Nat}
    (h : (e, i) ∈ l.zipIdx) : e ∈ l ∧ l[i]? = some e := by
  have h1 : ∀ (l : List α) (n : Nat), (e, i) ∈ l.zipIdx n → e ∈ l ∧ l[i - n]? = some e := by
    intro l
    induction l with
    | nil => intro n h; simp at h
    | cons x xs ih =>
      intro n h
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | hT
      · simp
      · obtain ⟨hMem, hGet⟩ := ih (n + 1) hT
        refine ⟨List.mem_cons_of_mem _ hMem, ?_⟩
        have hGe : n + 1 ≤ i := by
          clear hGet ih hMem
          induction xs generalizing n with
          | nil => simp at hT
          | cons y ys ihy =>
            simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at hT
            rcases hT with ⟨_, rfl⟩ | hT2
            · omega
            · exact Nat.le_of_succ_le (ihy (n + 1) hT2)
        have hSub : i - n = (i - (n + 1)) + 1 := by omega
        rw [hSub]
        simpa using hGet
  simpa using h1 l 0 h

theorem joinArrFacts_holds_yes {facts : List ArrProp} {yes no : ArrFlow}
    {outY outN : Option (List ArrProp)} {fy : List ArrProp} {st st1 : ArrState}
    (hOY : outY = some fy)
    (hValid : ∀ f ∈ facts, f.Holds st)
    (hFy : ∀ f ∈ fy, f.Holds st1)
    (hVY : ∀ v, v ∉ yes.assignedVars → st.1 v = st1.1 v)
    (hAY : ∀ a, a ∉ yes.assignedArrs → st.2 a = st1.2 a) :
    ∀ f ∈ joinArrFacts facts yes no outY outN, f.Holds st1 := by
  intro f hf
  cases hON : outN with
  | none =>
    simp only [joinArrFacts, hOY, hON] at hf
    exact hFy f hf
  | some fn_ =>
    simp only [joinArrFacts, hOY, hON, List.mem_cons, List.mem_append, List.mem_filter] at hf
    rcases hf with rfl | (⟨hf1, _⟩ | ⟨hf2, hKeep⟩) | hFr
    · simp only [ArrProp.Holds]
      left
      apply conjArrList_holds
      intro p hp
      have hp' := List.mem_filter.mp (mem_take_subset 8 _ hp)
      exact hFy p hp'.1
    · exact hFy f hf1
    · simp only [Bool.and_eq_true] at hKeep
      exact proveArrPoint_sound fy f st1 hKeep.2 hFy
    · exact filterArrAvoidsArrs_holds (arrs := yes.assignedArrs ++ no.assignedArrs)
        (env := st1.1) (ae1 := st.2) (ae2 := st1.2)
        (filterArrAvoidsVars_holds (vars := yes.assignedVars ++ no.assignedVars)
          (env1 := st.1) (env2 := st1.1) (aenv := st.2) hValid
          (fun k hk => hVY k (fun h => hk (List.mem_append_left _ h))))
        (fun k hk => hAY k (fun h => hk (List.mem_append_left _ h))) f hFr

theorem joinArrFacts_holds_no {facts : List ArrProp} {yes no : ArrFlow}
    {outY outN : Option (List ArrProp)} {fn_ : List ArrProp} {st st1 : ArrState}
    (hON : outN = some fn_)
    (hValid : ∀ f ∈ facts, f.Holds st)
    (hFn : ∀ f ∈ fn_, f.Holds st1)
    (hVN : ∀ v, v ∉ no.assignedVars → st.1 v = st1.1 v)
    (hAN : ∀ a, a ∉ no.assignedArrs → st.2 a = st1.2 a) :
    ∀ f ∈ joinArrFacts facts yes no outY outN, f.Holds st1 := by
  intro f hf
  cases hOY : outY with
  | none =>
    simp only [joinArrFacts, hOY, hON] at hf
    exact hFn f hf
  | some fy =>
    simp only [joinArrFacts, hOY, hON, List.mem_cons, List.mem_append, List.mem_filter] at hf
    rcases hf with rfl | (⟨hf1, hKeep⟩ | ⟨hf2, _⟩) | hFr
    · simp only [ArrProp.Holds]
      right
      apply conjArrList_holds
      intro p hp
      have hp' := List.mem_filter.mp (mem_take_subset 8 _ hp)
      exact hFn p hp'.1
    · cases hContains : fn_.contains f with
      | true =>
        have hfMem : f ∈ fn_ := List.contains_iff_mem.mp hContains
        exact hFn f hfMem
      | false =>
        simp only [hContains, Bool.false_or] at hKeep
        exact proveArrPoint_sound fn_ f st1 hKeep hFn
    · exact hFn f hf2
    · exact filterArrAvoidsArrs_holds (arrs := yes.assignedArrs ++ no.assignedArrs)
        (env := st1.1) (ae1 := st.2) (ae2 := st1.2)
        (filterArrAvoidsVars_holds (vars := yes.assignedVars ++ no.assignedVars)
          (env1 := st.1) (env2 := st1.1) (aenv := st.2) hValid
          (fun k hk => hVN k (fun h => hk (List.mem_append_right _ h))))
        (fun k hk => hAN k (fun h => hk (List.mem_append_right _ h))) f hFr

theorem runArrWhile_return_inv
    {facts : List ArrProp} {guard : ArrProp} {invs : List ArrProp} {measure : ArrExpr}
    {body : ArrFlow} {updates : List (Nat × ArrExpr)} {arrUpdates : List (Nat × Nat)}
    {outBody : Option (List ArrProp)}
    {fuel : Nat} {st st' : ArrState} {result : Nat}
    (hDec : guard.isDecidable = true)
    (hMeasV : ∀ v ∈ body.assignedVars, measure.avoidsVar v = true)
    (hMeasA : ∀ a ∈ body.assignedArrs, measure.avoidsArr a = true)
    (hSafe : ∀ inv ∈ invs, safeLoopSubst updates inv = true)
    (hInit : ∀ inv ∈ invs, ArrFactsEntails facts inv)
    (hPres : ∀ outB, outBody = some outB →
      (∀ inv ∈ invs, ArrFactsEntails outB (substLoopProp updates arrUpdates inv)) ∧
      ArrFactsEntails outB (.lt (substLoopExpr updates arrUpdates measure) measure))
    (hBodyCont : ∀ (fuel : Nat) (st : ArrState),
      (∀ f ∈ (guard :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)), f.Holds st) →
      body.runAux fuel st ≠ none ∧
      (∀ st', body.runAux fuel st = some (st', none) →
        ∃ outFacts, outBody = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st'))
    (hValid : ∀ f ∈ facts, f.Holds st)
    (hRun : runArrWhile guard (body.runAux fuel) updates arrUpdates (measure.eval st + 1) st =
      some (st', some result)) :
    ∃ stBody, body.runAux fuel stBody = some (st', some result) ∧
      (∀ f ∈ (guard :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)), f.Holds stBody) := by
  let modVars := body.assignedVars ++ updates.map Prod.fst
  let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
  let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
  have hInit0 : ∀ inv ∈ invs, inv.Holds st := fun inv hInv => hInit inv hInv st hValid
  have hFr0 : ∀ f ∈ frameFacts, f.Holds st := fun f hf =>
    filterArrAvoidsArrs_holds (arrs := modArrs) (env := st.1) (ae1 := st.2) (ae2 := st.2)
      (filterArrAvoidsVars_holds (vars := modVars) (env1 := st.1) (env2 := st.1) (aenv := st.2) hValid
        (fun _ _ => rfl)) (fun _ _ => rfl) f hf
  have hRetWhile : ∀ (steps : Nat) (stCur : ArrState),
      measure.eval stCur < steps →
      (∀ inv ∈ invs, inv.Holds stCur) →
      (∀ f ∈ frameFacts, f.Holds stCur) →
      runArrWhile guard (body.runAux fuel) updates arrUpdates steps stCur = some (st', some result) →
      ∃ stBody, body.runAux fuel stBody = some (st', some result) ∧
        guard.Holds stBody ∧ (∀ inv ∈ invs, inv.Holds stBody) ∧ (∀ f ∈ frameFacts, f.Holds stBody) := by
    intro steps
    induction steps with
    | zero => intro _ hLt; omega
    | succ s ihS =>
      intro stCur hLt hInvs hFr hRunStep
      simp only [runArrWhile] at hRunStep
      by_cases hG : guard.evalBool stCur = true
      · simp only [hG, ↓reduceIte] at hRunStep
        have hG' : guard.Holds stCur := (ArrProp.evalBool_eq_true_iff guard stCur hDec).mp hG
        have hLoopValid : ∀ f ∈ (guard :: invs ++ frameFacts), f.Holds stCur := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact hG'
          · rcases List.mem_append.mp hf1 with hI | hF
            · exact hInvs f hI
            · exact hFr f hF
        obtain ⟨hB, hBCont⟩ := hBodyCont fuel stCur hLoopValid
        cases hRunB : body.runAux fuel stCur with
        | none => exact False.elim (hB hRunB)
        | some p =>
          rcases p with ⟨st1, r1⟩
          cases r1 with
          | some v1 => exact ⟨stCur, by simpa [hRunB] using hRunStep, hG', hInvs, hFr⟩
          | none =>
            obtain ⟨outB, hOB, hOutB⟩ := hBCont st1 hRunB
            obtain ⟨hVB, hAB⟩ := ArrFlow.runAux_preserves_unassigned fuel stCur st1 none body hRunB
            let stNext : ArrState := (applyArrScalarUpdates updates st1, applyArrEnvUpdates arrUpdates st1.2)
            have hMeas1 : measure.eval st1 = measure.eval stCur :=
              eval_expr_congr_list hMeasV hMeasA hVB hAB
            have hPresB := hPres outB hOB
            have hMeasLt : (substLoopExpr updates arrUpdates measure).eval st1 < measure.eval st1 :=
              hPresB.2 st1 hOutB
            have hMeasNext : measure.eval stNext < s := by
              have hEqM : (substLoopExpr updates arrUpdates measure).eval st1 = measure.eval stNext :=
                substLoopTerm_eval.substLoopExpr_eval updates arrUpdates measure st1
              omega
            have hInvsNext : ∀ inv ∈ invs, inv.Holds stNext := by
              intro inv hInv
              have hPrv := hPresB.1 inv hInv st1 hOutB
              exact (substLoopProp_holds updates arrUpdates inv st1 (hSafe inv hInv)).mp hPrv
            have hFrNext : ∀ f ∈ frameFacts, f.Holds stNext := by
              intro f hf
              have hAvA : (modArrs.all (fun a => f.avoidsArr a)) = true := (List.mem_filter.mp hf).2
              have hAvV : (modVars.all (fun v => f.avoidsVar v)) = true := (List.mem_filter.mp (List.mem_filter.mp hf).1).2
              have hEqV : ∀ v, v ∉ modVars → stCur.1 v = stNext.1 v := by
                intro v hv
                have hvB : v ∉ body.assignedVars := fun h => hv (List.mem_append_left _ h)
                have hvU : v ∉ updates.map Prod.fst := fun h => hv (List.mem_append_right _ h)
                exact (hVB v hvB).trans (applyArrScalarUpdates_eq_of_not_mem updates st1 v hvU).symm
              have hEqA : ∀ a, a ∉ modArrs → stCur.2 a = stNext.2 a := by
                intro a ha
                have haB : a ∉ body.assignedArrs := fun h => ha (List.mem_append_left _ h)
                have haU : a ∉ arrUpdates.map Prod.fst := fun h => ha (List.mem_append_right _ h)
                exact (hAB a haB).trans (applyArrEnvUpdates_eq_of_not_mem arrUpdates st1.2 a haU).symm
              have h1 : f.Holds (stCur.1, stNext.2) :=
                filterArrAvoidsArrs_holds (facts := [f]) (arrs := modArrs)
                  (env := stCur.1) (ae1 := stCur.2) (ae2 := stNext.2)
                  (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact hFr _ hf)
                  hEqA f (by simp only [filterArrAvoidsArrs, List.mem_filter, List.mem_singleton, true_and]; exact hAvA)
              exact filterArrAvoidsVars_holds (facts := [f]) (vars := modVars)
                (env1 := stCur.1) (env2 := stNext.1) (aenv := stNext.2)
                (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact h1)
                hEqV f (by simp only [filterArrAvoidsVars, List.mem_filter, List.mem_singleton, true_and]; exact hAvV)
            have hRec : runArrWhile guard (body.runAux fuel) updates arrUpdates s stNext = some (st', some result) := by
              simpa [hRunB] using hRunStep
            exact ihS stNext hMeasNext hInvsNext hFrNext hRec
      · simp [hG] at hRunStep
  have hFull := hRetWhile (measure.eval st + 1) st (by omega) hInit0 hFr0 hRun
  rcases hFull with ⟨stBody, hBodyRun, hGuardBody, hInvsBody, hFrBody⟩
  refine ⟨stBody, hBodyRun, ?_⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf1
  · exact hGuardBody
  · rcases List.mem_append.mp hf1 with hI | hF
    · exact hInvsBody f hI
    · exact hFrBody f hF

theorem runArrFor_return_inv
    {facts : List ArrProp} {idx : Nat} {lo hi : ArrExpr} {invs : List ArrProp}
    {body : ArrFlow} {updates : List (Nat × ArrExpr)} {arrUpdates : List (Nat × Nat)}
    {outBody : Option (List ArrProp)}
    {fuel : Nat} {st st' : ArrState} {result : Nat}
    (hIdxNotIn : idx ∉ body.assignedVars)
    (hLoV : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), lo.avoidsVar v = true)
    (hHiV : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), hi.avoidsVar v = true)
    (hLoA : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, lo.avoidsArr a = true)
    (hHiA : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, hi.avoidsArr a = true)
    (hSafe : ∀ inv ∈ invs, safeLoopSubst ((idx, .add (.var idx) (.const 1)) :: updates) inv = true)
    (hEntry : ArrFactsEntails facts (.le lo hi))
    (hInit : ∀ inv ∈ invs, ArrFactsEntails
      (.eq (.var idx) lo :: filterArrAvoidsVars [idx] facts) inv)
    (hPres : ∀ outB, outBody = some outB →
      ∀ inv ∈ invs, ArrFactsEntails outB
        (substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv))
    (hBodyCont : ∀ (fuel : Nat) (st : ArrState),
      (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)), f.Holds st) →
      body.runAux fuel st ≠ none ∧
      (∀ st', body.runAux fuel st = some (st', none) →
        ∃ outFacts, outBody = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st'))
    (hValid : ∀ f ∈ facts, f.Holds st)
    (hRun : runArrFor idx (body.runAux fuel) updates arrUpdates (hi.eval st - lo.eval st)
      (updateEnv st.1 idx (lo.eval st), st.2) = some (st', some result)) :
    ∃ stBody, body.runAux fuel stBody = some (st', some result) ∧
      (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)), f.Holds stBody) := by
  let upd := (idx, ArrExpr.add (.var idx) (.const 1)) :: updates
  let modVars := idx :: (body.assignedVars ++ updates.map Prod.fst)
  let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
  let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
  have hLe : lo.eval st ≤ hi.eval st := hEntry st hValid
  have hFrame0 : ∀ f ∈ frameFacts, f.Holds (updateEnv st.1 idx (lo.eval st), st.2) :=
    fun f hf => filterArrAvoidsArrs_holds (arrs := modArrs)
      (env := updateEnv st.1 idx (lo.eval st)) (ae1 := st.2) (ae2 := st.2)
      (filterArrAvoidsVars_holds (vars := modVars)
        (env1 := st.1) (env2 := updateEnv st.1 idx (lo.eval st)) (aenv := st.2) hValid
        (fun v hv => by have hNe : v ≠ idx := fun h => hv (by simp [modVars, h]); simp [updateEnv, hNe]))
      (fun _ _ => rfl) f hf
  have hLo0 : lo.eval (updateEnv st.1 idx (lo.eval st), st.2) = lo.eval st :=
    ArrTerm.eval_congr_var.eval_congr_var_expr (hLoV idx (by simp))
      (fun v hv => by simp [updateEnv, hv])
  have hHi0 : hi.eval (updateEnv st.1 idx (lo.eval st), st.2) = hi.eval st :=
    ArrTerm.eval_congr_var.eval_congr_var_expr (hHiV idx (by simp))
      (fun v hv => by simp [updateEnv, hv])
  have hInit0 : ∀ inv ∈ invs, inv.Holds (updateEnv st.1 idx (lo.eval st), st.2) := by
    intro inv hInv
    apply hInit inv hInv
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hF
    · simp only [ArrProp.Holds, ArrExpr.eval, updateEnv, ↓reduceIte, hLo0]
    · exact filterArrAvoidsVars_holds (vars := [idx])
        (env1 := st.1) (env2 := updateEnv st.1 idx (lo.eval st)) (aenv := st.2) hValid
        (fun v hv => by have hNe : v ≠ idx := fun h => hv (by simp [h]); simp [updateEnv, hNe]) f hF
  have hRetFor : ∀ (steps : Nat) (stCur : ArrState),
      stCur.1 idx + steps = hi.eval st →
      lo.eval st ≤ stCur.1 idx →
      lo.eval stCur = lo.eval st →
      hi.eval stCur = hi.eval st →
      (∀ inv ∈ invs, inv.Holds stCur) →
      (∀ f ∈ frameFacts, f.Holds stCur) →
      runArrFor idx (body.runAux fuel) updates arrUpdates steps stCur = some (st', some result) →
      ∃ stBody, body.runAux fuel stBody = some (st', some result) ∧
        (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++ frameFacts), f.Holds stBody) := by
    intro steps
    induction steps with
    | zero => intro _ _ _ _ _ _ _ hRunStep; simp [runArrFor] at hRunStep
    | succ s ihS =>
      intro stCur hSum hGeLo hLoCur hHiCur hInvs hFr hRunStep
      simp only [runArrFor] at hRunStep
      have hLoopValid : ∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++ frameFacts), f.Holds stCur := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf1
        · simp only [ArrProp.Holds, ArrExpr.eval, hLoCur]; exact hGeLo
        · rcases List.mem_cons.mp hf1 with rfl | hf2
          · simp only [ArrProp.Holds, ArrExpr.eval, hHiCur]; omega
          · rcases List.mem_append.mp hf2 with hI | hF
            · exact hInvs f hI
            · exact hFr f hF
      obtain ⟨hB, hBCont⟩ := hBodyCont fuel stCur hLoopValid
      cases hRunB : body.runAux fuel stCur with
      | none => exact False.elim (hB hRunB)
      | some p =>
        rcases p with ⟨st1, r1⟩
        cases r1 with
        | some v1 => exact ⟨stCur, by simpa [hRunB] using hRunStep, hLoopValid⟩
        | none =>
          obtain ⟨outB, hOB, hOutB⟩ := hBCont st1 hRunB
          obtain ⟨hVB, hAB⟩ := ArrFlow.runAux_preserves_unassigned fuel stCur st1 none body hRunB
          have hIdx1 : st1.1 idx = stCur.1 idx := (hVB idx hIdxNotIn).symm
          let stNext : ArrState := (applyArrScalarUpdates upd st1, applyArrEnvUpdates arrUpdates st1.2)
          have hNextIdx : stNext.1 idx = st1.1 idx + 1 := by
            simp only [stNext, upd, applyArrScalarUpdates, List.map_cons, List.find?_cons, beq_self_eq_true, ArrExpr.eval]
          have hEqV : ∀ v, v ∉ modVars → stCur.1 v = stNext.1 v := by
            intro v hv
            have hNe : v ≠ idx := fun h => hv (by simp [modVars, h])
            have hvB : v ∉ body.assignedVars := fun h => hv (by simp [modVars, h])
            have hvU : v ∉ upd.map Prod.fst := by
              simp only [upd, List.map_cons, List.mem_cons, not_or]
              exact ⟨hNe, fun h => hv (by simp [modVars, h])⟩
            exact (hVB v hvB).trans (applyArrScalarUpdates_eq_of_not_mem upd st1 v hvU).symm
          have hEqA : ∀ a, a ∉ modArrs → stCur.2 a = stNext.2 a := by
            intro a ha
            have haB : a ∉ body.assignedArrs := fun h => ha (List.mem_append_left _ h)
            have haU : a ∉ arrUpdates.map Prod.fst := fun h => ha (List.mem_append_right _ h)
            exact (hAB a haB).trans (applyArrEnvUpdates_eq_of_not_mem arrUpdates st1.2 a haU).symm
          have hLo1 : lo.eval stNext = lo.eval st :=
            (eval_expr_congr_list hLoV hLoA hEqV hEqA).trans hLoCur
          have hHi1 : hi.eval stNext = hi.eval st :=
            (eval_expr_congr_list hHiV hHiA hEqV hEqA).trans hHiCur
          have hInvsNext : ∀ inv ∈ invs, inv.Holds stNext := by
            intro inv hInv
            have hPrv := hPres outB hOB inv hInv st1 hOutB
            exact (substLoopProp_holds upd arrUpdates inv st1 (hSafe inv hInv)).mp hPrv
          have hFrNext : ∀ f ∈ frameFacts, f.Holds stNext := by
            intro f hf
            have hAvA := (List.mem_filter.mp hf).2
            have hAvV := (List.mem_filter.mp (List.mem_filter.mp hf).1).2
            have h1 : f.Holds (stCur.1, stNext.2) :=
              filterArrAvoidsArrs_holds (facts := [f]) (arrs := modArrs)
                (env := stCur.1) (ae1 := stCur.2) (ae2 := stNext.2)
                (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact hFr _ hf)
                hEqA f (by simp only [filterArrAvoidsArrs, List.mem_filter, List.mem_singleton, true_and]; exact hAvA)
            exact filterArrAvoidsVars_holds (facts := [f]) (vars := modVars)
              (env1 := stCur.1) (env2 := stNext.1) (aenv := stNext.2)
              (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact h1)
              hEqV f (by simp only [filterArrAvoidsVars, List.mem_filter, List.mem_singleton, true_and]; exact hAvV)
          have hRec : runArrFor idx (body.runAux fuel) updates arrUpdates s stNext = some (st', some result) := by
            simpa [hRunB] using hRunStep
          exact ihS stNext (by rw [hNextIdx, hIdx1]; omega) (by rw [hNextIdx, hIdx1]; omega) hLo1 hHi1 hInvsNext hFrNext hRec
  have hFull := hRetFor (hi.eval st - lo.eval st) (updateEnv st.1 idx (lo.eval st), st.2)
    (by simp [updateEnv]; omega) (by simp [updateEnv]) hLo0 hHi0 hInit0 hFrame0 hRun
  exact hFull

private theorem whileLoop_safe_and_cont
    {facts : List ArrProp} {guard : ArrProp} {invs : List ArrProp} {measure : ArrExpr}
    {body : ArrFlow} {updates : List (Nat × ArrExpr)} {arrUpdates : List (Nat × Nat)}
    {next : ArrFlow} {outBody out : Option (List ArrProp)}
    {fuel : Nat} {st : ArrState}
    (hDec : guard.isDecidable = true)
    (hMeasV : ∀ v ∈ body.assignedVars, measure.avoidsVar v = true)
    (hMeasA : ∀ a ∈ body.assignedArrs, measure.avoidsArr a = true)
    (hSafe : ∀ inv ∈ invs, safeLoopSubst updates inv = true)
    (hInit : ∀ inv ∈ invs, ArrFactsEntails facts inv)
    (hPres : ∀ outB, outBody = some outB →
      (∀ inv ∈ invs, ArrFactsEntails outB (substLoopProp updates arrUpdates inv)) ∧
      ArrFactsEntails outB (.lt (substLoopExpr updates arrUpdates measure) measure))
    (ihB : ∀ (fuel : Nat) (st : ArrState),
      (∀ f ∈ (guard :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)), f.Holds st) →
      body.runAux fuel st ≠ none ∧
      (∀ st', body.runAux fuel st = some (st', none) →
        ∃ outFacts, outBody = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st'))
    (ihNext : ∀ (fuel : Nat) (st : ArrState),
      (∀ f ∈ (.not guard :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)), f.Holds st) →
      next.runAux fuel st ≠ none ∧
      (∀ st', next.runAux fuel st = some (st', none) →
        ∃ outFacts, out = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st'))
    (hValid : ∀ f ∈ facts, f.Holds st) :
    (ArrFlow.whileLoop guard invs measure body updates arrUpdates next).runAux fuel st ≠ none ∧
    (∀ st', (ArrFlow.whileLoop guard invs measure body updates arrUpdates next).runAux fuel st = some (st', none) →
      ∃ outFacts, out = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st') ∧
    (∀ stEnd, runArrWhile guard (body.runAux fuel) updates arrUpdates (measure.eval st + 1) st =
      some (stEnd, none) →
        (ArrProp.not guard).Holds stEnd ∧ (∀ inv ∈ invs, inv.Holds stEnd) ∧
          (∀ f ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts), f.Holds stEnd)) := by
  let modVars := body.assignedVars ++ updates.map Prod.fst
  let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
  let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
  have hInit0 : ∀ inv ∈ invs, inv.Holds st := fun inv hInv => hInit inv hInv st hValid
  have hFr0 : ∀ f ∈ frameFacts, f.Holds st := fun f hf =>
    filterArrAvoidsArrs_holds (arrs := modArrs) (env := st.1) (ae1 := st.2) (ae2 := st.2)
      (filterArrAvoidsVars_holds (vars := modVars) (env1 := st.1) (env2 := st.1) (aenv := st.2) hValid
        (fun _ _ => rfl)) (fun _ _ => rfl) f hf
  have hRunWhile : ∀ (steps : Nat) (stCur : ArrState),
      measure.eval stCur < steps →
      (∀ inv ∈ invs, inv.Holds stCur) →
      (∀ f ∈ frameFacts, f.Holds stCur) →
      runArrWhile guard (body.runAux fuel) updates arrUpdates steps stCur ≠ none ∧
      (∀ stEnd, runArrWhile guard (body.runAux fuel) updates arrUpdates steps stCur = some (stEnd, none) →
        (ArrProp.not guard).Holds stEnd ∧
        (∀ inv ∈ invs, inv.Holds stEnd) ∧
        (∀ f ∈ frameFacts, f.Holds stEnd)) := by
    intro steps
    induction steps with
    | zero => intro _ hLt; omega
    | succ s ihS =>
      intro stCur hLt hInvs hFr
      simp only [runArrWhile]
      by_cases hG : guard.evalBool stCur = true
      · simp only [hG, ↓reduceIte]
        have hG' : guard.Holds stCur := (ArrProp.evalBool_eq_true_iff guard stCur hDec).mp hG
        have hLoopValid : ∀ f ∈ (guard :: invs ++ frameFacts), f.Holds stCur := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact hG'
          · rcases List.mem_append.mp hf1 with hI | hF
            · exact hInvs f hI
            · exact hFr f hF
        obtain ⟨hB, hBCont⟩ := ihB fuel stCur hLoopValid
        cases hRunB : body.runAux fuel stCur with
        | none => exact False.elim (hB hRunB)
        | some p =>
          rcases p with ⟨st1, r1⟩
          cases r1 with
          | some v1 => exact ⟨by simp, fun _ h => by simp at h⟩
          | none =>
            obtain ⟨outB, hOB, hOutB⟩ := hBCont st1 hRunB
            obtain ⟨hVB, hAB⟩ := ArrFlow.runAux_preserves_unassigned fuel stCur st1 none body hRunB
            let stNext : ArrState := (applyArrScalarUpdates updates st1, applyArrEnvUpdates arrUpdates st1.2)
            have hMeas1 : measure.eval st1 = measure.eval stCur :=
              eval_expr_congr_list hMeasV hMeasA hVB hAB
            have hPresB := hPres outB hOB
            have hMeasLt : (substLoopExpr updates arrUpdates measure).eval st1 < measure.eval st1 :=
              hPresB.2 st1 hOutB
            have hMeasNext : measure.eval stNext < s := by
              have hEqM : (substLoopExpr updates arrUpdates measure).eval st1 = measure.eval stNext :=
                substLoopTerm_eval.substLoopExpr_eval updates arrUpdates measure st1
              omega
            have hInvsNext : ∀ inv ∈ invs, inv.Holds stNext := by
              intro inv hInv
              have hPrv := hPresB.1 inv hInv st1 hOutB
              exact (substLoopProp_holds updates arrUpdates inv st1 (hSafe inv hInv)).mp hPrv
            have hFrNext : ∀ f ∈ frameFacts, f.Holds stNext := by
              intro f hf
              have hAvA : (modArrs.all (fun a => f.avoidsArr a)) = true := (List.mem_filter.mp hf).2
              have hAvV : (modVars.all (fun v => f.avoidsVar v)) = true := (List.mem_filter.mp (List.mem_filter.mp hf).1).2
              have hEqV : ∀ v, v ∉ modVars → stCur.1 v = stNext.1 v := by
                intro v hv
                have hvB : v ∉ body.assignedVars := fun h => hv (List.mem_append_left _ h)
                have hvU : v ∉ updates.map Prod.fst := fun h => hv (List.mem_append_right _ h)
                exact (hVB v hvB).trans (applyArrScalarUpdates_eq_of_not_mem updates st1 v hvU).symm
              have hEqA : ∀ a, a ∉ modArrs → stCur.2 a = stNext.2 a := by
                intro a ha
                have haB : a ∉ body.assignedArrs := fun h => ha (List.mem_append_left _ h)
                have haU : a ∉ arrUpdates.map Prod.fst := fun h => ha (List.mem_append_right _ h)
                exact (hAB a haB).trans (applyArrEnvUpdates_eq_of_not_mem arrUpdates st1.2 a haU).symm
              have h1 : f.Holds (stCur.1, stNext.2) :=
                filterArrAvoidsArrs_holds (facts := [f]) (arrs := modArrs)
                  (env := stCur.1) (ae1 := stCur.2) (ae2 := stNext.2)
                  (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact hFr _ hf)
                  hEqA f (by simp only [filterArrAvoidsArrs, List.mem_filter, List.mem_singleton, true_and]; exact hAvA)
              exact filterArrAvoidsVars_holds (facts := [f]) (vars := modVars)
                (env1 := stCur.1) (env2 := stNext.1) (aenv := stNext.2)
                (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact h1)
                hEqV f (by simp only [filterArrAvoidsVars, List.mem_filter, List.mem_singleton, true_and]; exact hAvV)
            exact ihS stNext hMeasNext hInvsNext hFrNext
      · simp only [hG, Bool.false_eq_true, ↓reduceIte]
        have hNotG : (ArrProp.not guard).Holds stCur := by
          intro hH; exact hG ((ArrProp.evalBool_eq_true_iff guard stCur hDec).mpr hH)
        exact ⟨by simp, fun stEnd hEq => by cases hEq; exact ⟨hNotG, hInvs, hFr⟩⟩
  simp only [ArrFlow.runAux]
  obtain ⟨hW, hWCont⟩ := hRunWhile (measure.eval st + 1) st (by omega) hInit0 hFr0
  cases hRunW : runArrWhile guard (body.runAux fuel) updates arrUpdates (measure.eval st + 1) st with
  | none => exact False.elim (hW hRunW)
  | some p =>
    rcases p with ⟨stEnd, rEnd⟩
    cases rEnd with
    | some vEnd => exact ⟨by simp, fun _ h => by simp at h, fun _ h => by cases h⟩
    | none =>
      have hExit : ∀ f ∈ (.not guard :: invs ++ frameFacts), f.Holds stEnd := by
        obtain ⟨hNotG, hInvsEnd, hFrEnd⟩ := hWCont stEnd hRunW
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf1
        · exact hNotG
        · rcases List.mem_append.mp hf1 with hI | hF
          · exact hInvsEnd f hI
          · exact hFrEnd f hF
      obtain ⟨hNextSafe, hNextCont⟩ := ihNext fuel stEnd hExit
      exact ⟨hNextSafe, hNextCont, fun stEnd' hEq => by
        cases hEq
        exact hWCont stEnd hRunW⟩

private theorem forRange_safe_and_cont
    {facts : List ArrProp} {idx : Nat} {lo hi : ArrExpr} {invs : List ArrProp}
    {body : ArrFlow} {updates : List (Nat × ArrExpr)} {arrUpdates : List (Nat × Nat)}
    {next : ArrFlow} {outBody out : Option (List ArrProp)}
    {fuel : Nat} {st : ArrState}
    (hIdxNotIn : idx ∉ body.assignedVars)
    (_hIdxNotUpd : idx ∉ updates.map Prod.fst)
    (hLoV : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), lo.avoidsVar v = true)
    (hHiV : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), hi.avoidsVar v = true)
    (hLoA : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, lo.avoidsArr a = true)
    (hHiA : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, hi.avoidsArr a = true)
    (hSafe : ∀ inv ∈ invs, safeLoopSubst ((idx, .add (.var idx) (.const 1)) :: updates) inv = true)
    (hEntry : ArrFactsEntails facts (.le lo hi))
    (hInit : ∀ inv ∈ invs, ArrFactsEntails
      (.eq (.var idx) lo :: filterArrAvoidsVars [idx] facts) inv)
    (hPres : ∀ outB, outBody = some outB →
      ∀ inv ∈ invs, ArrFactsEntails outB
        (substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv))
    (ihB : ∀ (fuel : Nat) (st : ArrState),
      (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)), f.Holds st) →
      body.runAux fuel st ≠ none ∧
      (∀ st', body.runAux fuel st = some (st', none) →
        ∃ outFacts, outBody = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st'))
    (ihNext : ∀ (fuel : Nat) (st : ArrState),
      (∀ f ∈ (.eq (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)), f.Holds st) →
      next.runAux fuel st ≠ none ∧
      (∀ st', next.runAux fuel st = some (st', none) →
        ∃ outFacts, out = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st'))
    (hValid : ∀ f ∈ facts, f.Holds st) :
    (ArrFlow.forRange idx lo hi invs body updates arrUpdates next).runAux fuel st ≠ none ∧
    (∀ st', (ArrFlow.forRange idx lo hi invs body updates arrUpdates next).runAux fuel st = some (st', none) →
      ∃ outFacts, out = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st') ∧
    (∀ stEnd, runArrFor idx (body.runAux fuel) updates arrUpdates (hi.eval st - lo.eval st)
      (updateEnv st.1 idx (lo.eval st), st.2) = some (stEnd, none) →
        stEnd.1 idx = hi.eval st ∧ hi.eval stEnd = hi.eval st ∧
          (∀ inv ∈ invs, inv.Holds stEnd) ∧
            (∀ f ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts), f.Holds stEnd)) := by
  let upd := (idx, ArrExpr.add (.var idx) (.const 1)) :: updates
  let modVars := idx :: (body.assignedVars ++ updates.map Prod.fst)
  let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
  let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
  have hLe : lo.eval st ≤ hi.eval st := hEntry st hValid
  have hFrame0 : ∀ f ∈ frameFacts, f.Holds (updateEnv st.1 idx (lo.eval st), st.2) :=
    fun f hf => filterArrAvoidsArrs_holds (arrs := modArrs)
      (env := updateEnv st.1 idx (lo.eval st)) (ae1 := st.2) (ae2 := st.2)
      (filterArrAvoidsVars_holds (vars := modVars)
        (env1 := st.1) (env2 := updateEnv st.1 idx (lo.eval st)) (aenv := st.2) hValid
        (fun v hv => by have hNe : v ≠ idx := fun h => hv (by simp [modVars, h]); simp [updateEnv, hNe]))
      (fun _ _ => rfl) f hf
  have hLo0 : lo.eval (updateEnv st.1 idx (lo.eval st), st.2) = lo.eval st :=
    ArrTerm.eval_congr_var.eval_congr_var_expr (hLoV idx (by simp))
      (fun v hv => by simp [updateEnv, hv])
  have hHi0 : hi.eval (updateEnv st.1 idx (lo.eval st), st.2) = hi.eval st :=
    ArrTerm.eval_congr_var.eval_congr_var_expr (hHiV idx (by simp))
      (fun v hv => by simp [updateEnv, hv])
  have hInit0 : ∀ inv ∈ invs, inv.Holds (updateEnv st.1 idx (lo.eval st), st.2) := by
    intro inv hInv
    apply hInit inv hInv
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hF
    · simp only [ArrProp.Holds, ArrExpr.eval, updateEnv, ↓reduceIte, hLo0]
    · exact filterArrAvoidsVars_holds (vars := [idx])
        (env1 := st.1) (env2 := updateEnv st.1 idx (lo.eval st)) (aenv := st.2) hValid
        (fun v hv => by have hNe : v ≠ idx := fun h => hv (by simp [h]); simp [updateEnv, hNe]) f hF
  have hRunFor : ∀ (steps : Nat) (stCur : ArrState),
      stCur.1 idx + steps = hi.eval st →
      lo.eval st ≤ stCur.1 idx →
      lo.eval stCur = lo.eval st →
      hi.eval stCur = hi.eval st →
      (∀ inv ∈ invs, inv.Holds stCur) →
      (∀ f ∈ frameFacts, f.Holds stCur) →
      runArrFor idx (body.runAux fuel) updates arrUpdates steps stCur ≠ none ∧
      (∀ stEnd, runArrFor idx (body.runAux fuel) updates arrUpdates steps stCur = some (stEnd, none) →
        stEnd.1 idx = hi.eval st ∧
        hi.eval stEnd = hi.eval st ∧
        (∀ inv ∈ invs, inv.Holds stEnd) ∧
        (∀ f ∈ frameFacts, f.Holds stEnd)) := by
    intro steps
    induction steps with
    | zero =>
      intro stCur hSum _ _ hHiCur hInvs hFr
      simp only [runArrFor]
      exact ⟨by simp, fun stEnd hEq => by cases hEq; exact ⟨by omega, hHiCur, hInvs, hFr⟩⟩
    | succ s ihS =>
      intro stCur hSum hGeLo hLoCur hHiCur hInvs hFr
      simp only [runArrFor]
      have hLoopValid : ∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++ frameFacts), f.Holds stCur := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf1
        · simp only [ArrProp.Holds, ArrExpr.eval, hLoCur]; exact hGeLo
        · rcases List.mem_cons.mp hf1 with rfl | hf2
          · simp only [ArrProp.Holds, ArrExpr.eval, hHiCur]; omega
          · rcases List.mem_append.mp hf2 with hI | hF
            · exact hInvs f hI
            · exact hFr f hF
      obtain ⟨hB, hBCont⟩ := ihB fuel stCur hLoopValid
      cases hRunB : body.runAux fuel stCur with
      | none => exact False.elim (hB hRunB)
      | some p =>
        rcases p with ⟨st1, r1⟩
        cases r1 with
        | some v1 => exact ⟨by simp, fun _ h => by simp at h⟩
        | none =>
          obtain ⟨outB, hOB, hOutB⟩ := hBCont st1 hRunB
          obtain ⟨hVB, hAB⟩ := ArrFlow.runAux_preserves_unassigned fuel stCur st1 none body hRunB
          have hIdx1 : st1.1 idx = stCur.1 idx := (hVB idx hIdxNotIn).symm
          let stNext : ArrState := (applyArrScalarUpdates upd st1, applyArrEnvUpdates arrUpdates st1.2)
          have hNextIdx : stNext.1 idx = st1.1 idx + 1 := by
            simp only [stNext, upd, applyArrScalarUpdates, List.map_cons, List.find?_cons, beq_self_eq_true, ArrExpr.eval]
          have hEqV : ∀ v, v ∉ modVars → stCur.1 v = stNext.1 v := by
            intro v hv
            have hNe : v ≠ idx := fun h => hv (by simp [modVars, h])
            have hvB : v ∉ body.assignedVars := fun h => hv (by simp [modVars, h])
            have hvU : v ∉ upd.map Prod.fst := by
              simp only [upd, List.map_cons, List.mem_cons, not_or]
              exact ⟨hNe, fun h => hv (by simp [modVars, h])⟩
            exact (hVB v hvB).trans (applyArrScalarUpdates_eq_of_not_mem upd st1 v hvU).symm
          have hEqA : ∀ a, a ∉ modArrs → stCur.2 a = stNext.2 a := by
            intro a ha
            have haB : a ∉ body.assignedArrs := fun h => ha (List.mem_append_left _ h)
            have haU : a ∉ arrUpdates.map Prod.fst := fun h => ha (List.mem_append_right _ h)
            exact (hAB a haB).trans (applyArrEnvUpdates_eq_of_not_mem arrUpdates st1.2 a haU).symm
          have hLo1 : lo.eval stNext = lo.eval st :=
            (eval_expr_congr_list hLoV hLoA hEqV hEqA).trans hLoCur
          have hHi1 : hi.eval stNext = hi.eval st :=
            (eval_expr_congr_list hHiV hHiA hEqV hEqA).trans hHiCur
          have hInvsNext : ∀ inv ∈ invs, inv.Holds stNext := by
            intro inv hInv
            have hPrv := hPres outB hOB inv hInv st1 hOutB
            exact (substLoopProp_holds upd arrUpdates inv st1 (hSafe inv hInv)).mp hPrv
          have hFrNext : ∀ f ∈ frameFacts, f.Holds stNext := by
            intro f hf
            have hAvA := (List.mem_filter.mp hf).2
            have hAvV := (List.mem_filter.mp (List.mem_filter.mp hf).1).2
            have h1 : f.Holds (stCur.1, stNext.2) :=
              filterArrAvoidsArrs_holds (facts := [f]) (arrs := modArrs)
                (env := stCur.1) (ae1 := stCur.2) (ae2 := stNext.2)
                (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact hFr _ hf)
                hEqA f (by simp only [filterArrAvoidsArrs, List.mem_filter, List.mem_singleton, true_and]; exact hAvA)
            exact filterArrAvoidsVars_holds (facts := [f]) (vars := modVars)
              (env1 := stCur.1) (env2 := stNext.1) (aenv := stNext.2)
              (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact h1)
              hEqV f (by simp only [filterArrAvoidsVars, List.mem_filter, List.mem_singleton, true_and]; exact hAvV)
          exact ihS stNext (by rw [hNextIdx, hIdx1]; omega) (by rw [hNextIdx, hIdx1]; omega) hLo1 hHi1 hInvsNext hFrNext
  simp only [ArrFlow.runAux]
  obtain ⟨hF, hFCont⟩ := hRunFor (hi.eval st - lo.eval st) (updateEnv st.1 idx (lo.eval st), st.2)
    (by simp [updateEnv]; omega) (by simp [updateEnv]) hLo0 hHi0 hInit0 hFrame0
  cases hRunF : runArrFor idx (body.runAux fuel) updates arrUpdates (hi.eval st - lo.eval st) (updateEnv st.1 idx (lo.eval st), st.2) with
  | none => exact False.elim (hF hRunF)
  | some p =>
    rcases p with ⟨stEnd, rEnd⟩
    cases rEnd with
    | some vEnd => exact ⟨by simp, fun _ h => by simp at h, fun _ h => by cases h⟩
    | none =>
      have hExit : ∀ f ∈ (.eq (.var idx) hi :: invs ++ frameFacts), f.Holds stEnd := by
        obtain ⟨hIdxEnd, hHiEnd, hInvsEnd, hFrameEnd⟩ := hFCont stEnd hRunF
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf1
        · simp only [ArrProp.Holds, ArrExpr.eval]; rw [hIdxEnd, hHiEnd]
        · rcases List.mem_append.mp hf1 with hI | hF
          · exact hInvsEnd f hI
          · exact hFrameEnd f hF
      obtain ⟨hNextSafe, hNextCont⟩ := ihNext fuel stEnd hExit
      exact ⟨hNextSafe, hNextCont, fun stEnd' hEq => by
        cases hEq
        exact hFCont stEnd hRunF⟩

set_option maxHeartbeats 800000 in
private theorem arrayWrite_facts_holds
    {facts : List ArrProp} {dstArrId srcArrId : Nat} {idx val : ArrExpr}
    {st : ArrState} (hNe : dstArrId ≠ srcArrId)
    (hAvIdx : idx.avoidsArr dstArrId = true) (hAvVal : val.avoidsArr dstArrId = true)
    (hLt : idx.eval st < (st.2 srcArrId).len)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ (.eq (.arrLen dstArrId) (.arrLen srcArrId) ::
      .eq (.select (.var dstArrId) idx) val ::
      disjointWriteFacts dstArrId srcArrId idx facts ++
      writePreservesForall dstArrId srcArrId idx facts ++
      filterArrAvoidsArrs [dstArrId] (.lt idx (.arrLen srcArrId) :: facts)),
      f.Holds (st.1, updateArrEnv st.2 dstArrId
        ((st.2 srcArrId).write (idx.eval st) (val.eval st))) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hT
  · simp [ArrProp.Holds, ArrExpr.eval, updateArrEnv, ArrVal.write, hNe.symm]
  · rcases List.mem_cons.mp hT with rfl | hFr
    · have hI := ArrTerm.eval_congr_arr.eval_congr_arr_expr (env := st.1)
        (ae1 := updateArrEnv st.2 dstArrId
          ((st.2 srcArrId).write (idx.eval st) (val.eval st))) (ae2 := st.2)
        hAvIdx (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
      have hV := ArrTerm.eval_congr_arr.eval_congr_arr_expr (env := st.1)
        (ae1 := updateArrEnv st.2 dstArrId
          ((st.2 srcArrId).write (idx.eval st) (val.eval st))) (ae2 := st.2)
        hAvVal (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
      simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateArrEnv, ↓reduceIte]
      rw [hI, hV]
      simp [ArrVal.write]
    · rcases List.mem_append.mp hFr with hDisj | hFr'
      · rcases List.mem_append.mp hDisj with hDisj' | hForall
        · exact disjointWriteFacts_holds hNe hValid f hDisj'
        · exact writePreservesForall_holds hNe hValid f hForall
      · exact filterArrAvoidsArrs_holds (env := st.1)
          (ae1 := st.2)
          (ae2 := updateArrEnv st.2 dstArrId
            ((st.2 srcArrId).write (idx.eval st) (val.eval st)))
          (fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hF
            · exact hLt
            · exact hValid g hF) (fun k hk => by
            have hNe' : k ≠ dstArrId := fun h => hk (by simp [h])
            simp only [updateArrEnv]; split; contradiction; rfl) f hFr'

set_option maxHeartbeats 800000 in
private theorem arraySwap_facts_holds
    {facts : List ArrProp} {dstArrId srcArrId : Nat} {i j : ArrExpr}
    {st : ArrState} (hNe : dstArrId ≠ srcArrId)
    (hAvI : i.avoidsArr dstArrId = true) (hAvJ : j.avoidsArr dstArrId = true)
    (hLtI : i.eval st < (st.2 srcArrId).len) (hLtJ : j.eval st < (st.2 srcArrId).len)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ (.perm dstArrId srcArrId ::
      .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
      .eq (.select (.var dstArrId) i) (.select (.var srcArrId) j) ::
      .eq (.select (.var dstArrId) j) (.select (.var srcArrId) i) ::
      disjointSwapFacts dstArrId srcArrId i j facts ++
      filterArrAvoidsArrs [dstArrId]
        (.lt i (.arrLen srcArrId) :: .lt j (.arrLen srcArrId) :: facts)),
      f.Holds (st.1, updateArrEnv st.2 dstArrId
        ((st.2 srcArrId).swap (i.eval st) (j.eval st))) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hT1
  · simp only [ArrProp.Holds, updateArrEnv, ↓reduceIte, hNe.symm]
    exact ArrVal.swap_perm _ hLtI hLtJ
  · rcases List.mem_cons.mp hT1 with rfl | hT2
    · simp [ArrProp.Holds, ArrExpr.eval, updateArrEnv, ArrVal.swap, hNe.symm]
    · rcases List.mem_cons.mp hT2 with rfl | hT3
      · have hI := ArrTerm.eval_congr_arr.eval_congr_arr_expr (env := st.1)
          (ae1 := updateArrEnv st.2 dstArrId
            ((st.2 srcArrId).swap (i.eval st) (j.eval st))) (ae2 := st.2)
          hAvI (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
        have hJ := ArrTerm.eval_congr_arr.eval_congr_arr_expr (env := st.1)
          (ae1 := updateArrEnv st.2 dstArrId
            ((st.2 srcArrId).swap (i.eval st) (j.eval st))) (ae2 := st.2)
          hAvJ (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
        simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateArrEnv, ↓reduceIte, hNe.symm]
        rw [hI, hJ]
        simp [ArrVal.swap]
      · rcases List.mem_cons.mp hT3 with rfl | hT4
        · have hI := ArrTerm.eval_congr_arr.eval_congr_arr_expr (env := st.1)
            (ae1 := updateArrEnv st.2 dstArrId
              ((st.2 srcArrId).swap (i.eval st) (j.eval st))) (ae2 := st.2)
            hAvI (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
          have hJ := ArrTerm.eval_congr_arr.eval_congr_arr_expr (env := st.1)
            (ae1 := updateArrEnv st.2 dstArrId
              ((st.2 srcArrId).swap (i.eval st) (j.eval st))) (ae2 := st.2)
            hAvJ (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
          simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateArrEnv, ↓reduceIte, hNe.symm]
          rw [hI, hJ]
          simp only [ArrVal.swap]
          by_cases hJI : j.eval st = i.eval st <;> simp [hJI]
        · rcases List.mem_append.mp hT4 with hDisj | hFr
          · exact disjointSwapFacts_holds hNe hValid f hDisj
          · exact filterArrAvoidsArrs_holds (fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hF1
              · exact hLtI
              · rcases List.mem_cons.mp hF1 with rfl | hF2
                · exact hLtJ
                · exact hValid g hF2) (fun k hk => by
              have hNe' : k ≠ dstArrId := fun h => hk (by simp [h])
              simp only [updateArrEnv]; split; contradiction; rfl) f hFr

set_option maxHeartbeats 800000 in
theorem ArrAccepted.safe_and_cont
    {retEnsures : ArrExpr → List ArrProp} {facts : List ArrProp} {flow : ArrFlow}
    {out : Option (List ArrProp)} (acc : ArrAccepted retEnsures facts flow out)
    (fuel : Nat) (st : ArrState) (hValid : ∀ f ∈ facts, f.Holds st) :
    flow.runAux fuel st ≠ none ∧
    (∀ st', flow.runAux fuel st = some (st', none) →
      ∃ outFacts, out = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st') := by
  induction acc generalizing fuel st with
  | ret _ => exact ⟨by simp [ArrFlow.runAux], fun _ h => by simp [ArrFlow.runAux] at h⟩
  | cont => exact ⟨by simp [ArrFlow.runAux], fun _ h => by
      simp [ArrFlow.runAux] at h; rcases h with ⟨rfl, _⟩; exact ⟨_, rfl, hValid⟩⟩
  | unreachable hRef => exact False.elim (refuteArrFacts_sound _ st hRef hValid)
  | @bind facts id value next out hNext ih =>
    apply ih fuel (updateEnv st.1 id (value.eval st), st.2)
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · split at h1
      · next hAv =>
        simp only [List.mem_singleton] at h1; subst h1
        simp only [ArrProp.Holds, ArrExpr.eval, updateEnv, ↓reduceIte]
        exact (ArrTerm.eval_congr_var.eval_congr_var_expr hAv
          (fun k hk => by simp [updateEnv, hk])).symm
      · cases h1
    · exact filterArrAvoidsVars_holds hValid (fun k hk => by
        have hNe : k ≠ id := by simpa using hk
        simp only [updateEnv]; split; contradiction; rfl) f h2
  | @branch facts guard yes no hDec hYes hNo ihY ihN =>
    simp only [ArrFlow.runAux]
    by_cases hG : guard.evalBool st = true
    · simp only [hG, ↓reduceIte]
      have hG' : guard.Holds st := (ArrProp.evalBool_eq_true_iff guard st hDec).mp hG
      exact ihY fuel st (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hT; exact hG'; exact hValid f hT)
    · simp only [hG, Bool.false_eq_true, ↓reduceIte]
      have hG' : (ArrProp.not guard).Holds st := by
        intro hH; exact hG ((ArrProp.evalBool_eq_true_iff guard st hDec).mpr hH)
      exact ihN fuel st (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hT; exact hG'; exact hValid f hT)
  | obligations hGoals hNext ih =>
    exact ih fuel st (fun f hf => by
      rcases List.mem_append.mp hf with h1 | h2
      · exact hGoals f h1 st hValid
      · exact hValid f h2)
  | assert hClauses hNext ih =>
    exact ih fuel st (fun f hf => by
      rcases List.mem_append.mp hf with h1 | h2
      · exact proveArrPoint_sound _ _ st (hClauses f h1) hValid
      · exact hValid f h2)
  | @arrayInit facts arrId elems next out hAv hNext ih =>
    apply ih fuel (st.1, updateArrEnv st.2 arrId
      { len := (elems.map (·.eval st)).length, data := fun k => (elems.map (·.eval st))[k]?.getD 0 })
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hT
    · simp [ArrProp.Holds, ArrExpr.eval, updateArrEnv]
    · rcases List.mem_append.mp hT with hEl | hFr
      · obtain ⟨⟨e, i⟩, hMem, rfl⟩ := List.mem_map.mp hEl
        obtain ⟨hMemE, hGetE⟩ := zipIdx_mem hMem
        have hAvE := hAv e hMemE
        simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateArrEnv, ↓reduceIte]
        have hEq : (elems.map (·.eval st))[i]? = some (e.eval st) := by
          simp [List.getElem?_map, hGetE]
        rw [hEq]; simp only [Option.getD_some]
        exact (ArrTerm.eval_congr_arr.eval_congr_arr_expr hAvE
          (fun k hk => by simp only [updateArrEnv]; split; contradiction; rfl)).symm
      · exact filterArrAvoidsArrs_holds hValid (fun k hk => by
          have hNe : k ≠ arrId := by simpa using hk
          simp [updateArrEnv, hNe]) f hFr
  | @arrayRead facts dstId arrId idx next out hBound hNext ih =>
    have hLt : idx.eval st < (st.2 arrId).len := proveArrPoint_sound _ _ st hBound hValid
    simp only [ArrFlow.runAux, hLt, ↓reduceIte]
    apply ih fuel (updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)), st.2)
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · split at h1
      · next hAv =>
        simp only [List.mem_singleton] at h1; subst h1
        simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateEnv, ↓reduceIte]
        have hIdx := ArrTerm.eval_congr_var.eval_congr_var_expr
          (env1 := updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st))) (env2 := st.1) (aenv := st.2)
          hAv (fun k hk => by simp only [updateEnv]; split <;> first | contradiction | rfl)
        rw [hIdx]
      · cases h1
    · exact filterArrAvoidsVars_holds (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hF
        · exact hLt
        · exact hValid g hF) (fun k hk => by
        have hNe : k ≠ dstId := fun h => hk (by simp [h])
        simp only [updateEnv]; split; contradiction; rfl) f h2
  | @arrayWrite facts dstArrId srcArrId idx val next out hNe hAvIdx hAvVal hBound hNext ih =>
    have hLt : idx.eval st < (st.2 srcArrId).len := proveArrPoint_sound _ _ st hBound hValid
    simp only [ArrFlow.runAux, hLt, ↓reduceIte]
    apply ih fuel (st.1, updateArrEnv st.2 dstArrId ((st.2 srcArrId).write (idx.eval st) (val.eval st)))
    exact arrayWrite_facts_holds hNe hAvIdx hAvVal hLt hValid
  | @arraySwap facts dstArrId srcArrId i j next out hNe hAvI hAvJ hBoundI hBoundJ hNext ih =>
    have hLtI : i.eval st < (st.2 srcArrId).len := proveArrPoint_sound _ _ st hBoundI hValid
    have hLtJ : j.eval st < (st.2 srcArrId).len := proveArrPoint_sound _ _ st hBoundJ hValid
    simp only [ArrFlow.runAux, hLtI, hLtJ, Bool.and_self]
    apply ih fuel (st.1, updateArrEnv st.2 dstArrId ((st.2 srcArrId).swap (i.eval st) (j.eval st)))
    exact arraySwap_facts_holds hNe hAvI hAvJ hLtI hLtJ hValid
  | @arrayCopy facts dstArrId srcArrId next out hNe hNext ih =>
    simp only [ArrFlow.runAux]
    let aenv' := updateArrEnv st.2 dstArrId (st.2 srcArrId)
    have hEqDst : aenv' dstArrId = aenv' srcArrId := by
      simp [aenv', updateArrEnv, hNe.symm]
    have hOther : ∀ k, k ∉ [dstArrId] → st.2 k = aenv' k := fun k hk => by
      have hNe' : k ≠ dstArrId := fun h => hk (by simp [h])
      simp [aenv', updateArrEnv, hNe']
    apply ih fuel (st.1, aenv')
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hT1
    · simp [ArrProp.Holds, hEqDst, Array.Perm.refl]
    · rcases List.mem_cons.mp hT1 with rfl | hT2
      · simp [ArrProp.Holds, ArrExpr.eval, hEqDst]
      · rcases List.mem_append.mp hT2 with hMap | hFr
        · obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hMap
          have hOrigH := filterArrAvoidsArrs_holds (arrs := [dstArrId])
            (env := st.1) (ae1 := st.2) (ae2 := aenv') hValid hOther orig hOrig
          exact (substArrId_holds srcArrId dstArrId orig (st.1, aenv') hEqDst).mpr hOrigH
        · exact filterArrAvoidsArrs_holds (arrs := [dstArrId])
            (env := st.1) (ae1 := st.2) (ae2 := aenv') hValid hOther f hFr
  | @call facts callee scalarArgs arrayArgs resultId outputs preconditions postconditions body next out
      hCall hNext ih =>
    obtain ⟨callSt, hCallRun, hPost, hFrame⟩ := hCall fuel st hValid
    rw [ArrFlow.runAux_call, hCallRun]
    have hNextValid : ∀ f ∈ postconditions ++
        filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
          (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts),
        f.Holds callSt := by
      intro f hf
      rcases List.mem_append.mp hf with hPostMem | hFrameMem
      · exact hPost f hPostMem
      · exact hFrame f hFrameMem
    exact ih fuel callSt hNextValid
  | @ifJoin facts guard yes no next outY outN out hDec hYes hNo hNext ihY ihN ihNext =>
    simp only [ArrFlow.runAux]
    by_cases hG : guard.evalBool st = true
    · simp only [hG, ↓reduceIte]
      have hG' : guard.Holds st := (ArrProp.evalBool_eq_true_iff guard st hDec).mp hG
      obtain ⟨hY, hYCont⟩ := ihY fuel st (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hT; exact hG'; exact hValid f hT)
      cases hRunY : yes.runAux fuel st with
      | none => exact False.elim (hY hRunY)
      | some p =>
        rcases p with ⟨st1, r1⟩
        cases r1 with
        | some v1 => exact ⟨by simp, fun _ h => by simp at h⟩
        | none =>
          obtain ⟨fy, hOY, hFy⟩ := hYCont st1 hRunY
          obtain ⟨hVY, hAY⟩ := ArrFlow.runAux_preserves_unassigned fuel st st1 none yes hRunY
          exact ihNext fuel st1 (joinArrFacts_holds_yes hOY hValid hFy hVY hAY)
    · simp only [hG, Bool.false_eq_true, ↓reduceIte]
      have hG' : (ArrProp.not guard).Holds st := by
        intro hH; exact hG ((ArrProp.evalBool_eq_true_iff guard st hDec).mpr hH)
      obtain ⟨hN, hNCont⟩ := ihN fuel st (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hT; exact hG'; exact hValid f hT)
      cases hRunN : no.runAux fuel st with
      | none => exact False.elim (hN hRunN)
      | some p =>
        rcases p with ⟨st1, r1⟩
        cases r1 with
        | some v1 => exact ⟨by simp, fun _ h => by simp at h⟩
        | none =>
          obtain ⟨fn, hON, hFn⟩ := hNCont st1 hRunN
          obtain ⟨hVN, hAN⟩ := ArrFlow.runAux_preserves_unassigned fuel st st1 none no hRunN
          exact ihNext fuel st1 (joinArrFacts_holds_no hON hValid hFn hVN hAN)
  | @whileLoop facts guard invs measure body updates arrUpdates next outBody out
      hDec hMeasV hMeasA hSafe hInit hBody hPres hNext ihB ihNext =>
    have hLoop := whileLoop_safe_and_cont (fuel := fuel) (st := st)
      hDec hMeasV hMeasA hSafe hInit hPres ihB ihNext hValid
    exact ⟨hLoop.1, hLoop.2.1⟩
  | @forRange facts idx lo hi invs body updates arrUpdates next outBody out
      hIdxNotIn hIdxNotUpd hLoV hHiV hLoA hHiA hSafe hEntry hInit hBody hPres hNext ihB ihNext =>
    have hFor := forRange_safe_and_cont (fuel := fuel) (st := st)
      hIdxNotIn hIdxNotUpd hLoV hHiV hLoA hHiA
      hSafe hEntry hInit hPres ihB ihNext hValid
    exact ⟨hFor.1, hFor.2.1⟩

set_option maxHeartbeats 800000 in
/-- Preservation for admitted straight-line and branch/join collection flows.
    Local contracts provide state-indexed fit evidence and exact array-width
    equalities. Loop and call constructors are excluded by `WidthSafetyFlow`;
    their explicit boundary premise is reserved for Task 3. -/
theorem ArrAccepted.wellTyped_preservation_in_width_safety_flow
    {widths : ArrWidthCtx} {retEnsures : ArrExpr → List ArrProp}
    {facts : List ArrProp} {flow : ArrFlow} {out : Option (List ArrProp)}
    (accepted : ArrAccepted retEnsures facts flow out)
    (hShape : ArrFlow.WidthSafetyFlow flow)
    (hContracts : ArrFlow.LocalWidthContracts widths facts flow)
    (fuel : Nat) (st st' : ArrState) (result : Option Nat)
    (hTyped : WellTypedArrState widths st)
    (hValid : ∀ f ∈ facts, f.Holds st)
    (hRun : flow.runAux fuel st = some (st', result)) :
  WellTypedArrState widths st' := by
  have hLocal := hContracts accepted
  clear hContracts
  induction hLocal generalizing fuel st st' result with
  | @ret facts value hRet =>
      simp only [ArrFlow.runAux] at hRun
      cases hRun
      exact hTyped
  | @cont facts =>
      simp only [ArrFlow.runAux] at hRun
      cases hRun
      exact hTyped
  | @unreachable facts hRef =>
      simp [ArrFlow.runAux] at hRun
  | @bind facts id value next out hAccepted hFit hLocalNext ih =>
      cases hShape with
      | bind hShapeNext =>
        obtain ⟨bits, hWidth, hValue⟩ := hFit st hValid
        have hTypedStep : WellTypedArrState widths
            (updateEnv st.1 id (value.eval st), st.2) := by
          constructor
          · intro key width hKeyWidth
            by_cases hKey : key = id
            · subst key
              rw [hWidth] at hKeyWidth
              cases hKeyWidth
              simpa [ArrExpr.fitsOn, updateEnv] using hValue
            · simpa [ArrState.setScalar, updateEnv, hKey] using hTyped.1 key width hKeyWidth
          · intro key width idx hArrayWidth hBound
            exact hTyped.2 key width idx hArrayWidth hBound
        have hValidNext : ∀ f ∈
            (if value.avoidsVar id then [.eq (.var id) value] else []) ++
              filterArrAvoidsVars [id] facts,
            f.Holds (updateEnv st.1 id (value.eval st), st.2) := by
          intro f hf
          rcases List.mem_append.mp hf with hEq | hFr
          · by_cases hAv : value.avoidsVar id = true
            · simp [hAv] at hEq
              subst f
              simp only [ArrProp.Holds, ArrExpr.eval, updateEnv, ↓reduceIte]
              exact (ArrTerm.eval_congr_var.eval_congr_var_expr hAv
                (fun k hk => by simp [updateEnv, hk])).symm
            · simp [hAv] at hEq
          · exact filterArrAvoidsVars_holds hValid
              (fun k hk => by
                have hNe : k ≠ id := by simpa using hk
                simp only [updateEnv]
                split <;> first | contradiction | rfl) f hFr
        have hRunNext : next.runAux fuel
            (updateEnv st.1 id (value.eval st), st.2) = some (st', result) := by
          simpa [ArrFlow.runAux] using hRun
        exact ih hShapeNext fuel (updateEnv st.1 id (value.eval st), st.2) st' result
          hTypedStep hValidNext hRunNext
  | @branch facts guard yes no hDec hYes hNo hLocalYes hLocalNo ihYes ihNo =>
      cases hShape with
      | branch hShapeYes hShapeNo =>
        simp only [ArrFlow.runAux] at hRun
        by_cases hGuard : guard.evalBool st = true
        · simp only [hGuard, ↓reduceIte] at hRun
          have hGuardValid : guard.Holds st :=
            (ArrProp.evalBool_eq_true_iff guard st hDec).mp hGuard
          exact ihYes hShapeYes fuel st st' result hTyped
            (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hf
              · exact hGuardValid
              · exact hValid f hf)
            hRun
        · simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hRun
          have hGuardValid : (ArrProp.not guard).Holds st := by
            intro h
            exact hGuard ((ArrProp.evalBool_eq_true_iff guard st hDec).mpr h)
          exact ihNo hShapeNo fuel st st' result hTyped
            (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hf
              · exact hGuardValid
              · exact hValid f hf)
            hRun
  | @ifJoin facts guard yes no next outY outN out hDec hYes hNo hNext hLocalYes hLocalNo hLocalNext ihYes ihNo ihNext =>
      cases hShape with
      | ifJoin hShapeYes hShapeNo hShapeNext =>
        simp only [ArrFlow.runAux] at hRun
        by_cases hGuard : guard.evalBool st = true
        · simp only [hGuard, ↓reduceIte] at hRun
          have hGuardValid : guard.Holds st :=
            (ArrProp.evalBool_eq_true_iff guard st hDec).mp hGuard
          have hValidYes : ∀ f ∈ guard :: facts, f.Holds st := by
            intro f hf
            rcases List.mem_cons.mp hf with rfl | hf
            · exact hGuardValid
            · exact hValid f hf
          cases hRunYes : yes.runAux fuel st with
          | none => simp [hRunYes] at hRun
          | some p =>
            rcases p with ⟨stY, retY⟩
            cases retY with
            | some rY =>
              have hRunYes' : yes.runAux fuel st = some (stY, some rY) := hRunYes
              have hEq : (stY, some rY) = (st', result) := by
                simpa [hRunYes] using hRun
              have hState : stY = st' := congrArg Prod.fst hEq
              subst stY
              exact ihYes hShapeYes fuel st st' (some rY) hTyped hValidYes
                hRunYes'
            | none =>
              have hBranchTyped : WellTypedArrState widths stY :=
                ihYes hShapeYes fuel st stY none hTyped hValidYes hRunYes
              obtain ⟨factsY, hOutY, hFactsY⟩ :=
                hYes.safe_and_cont fuel st hValidYes |>.2 stY hRunYes
              obtain ⟨hVarsY, hArrsY⟩ :=
                ArrFlow.runAux_preserves_unassigned fuel st stY none yes hRunYes
              have hValidNext : ∀ f ∈ joinArrFacts facts yes no outY outN, f.Holds stY :=
                joinArrFacts_holds_yes hOutY hValid hFactsY hVarsY hArrsY
              have hRunNext : next.runAux fuel stY = some (st', result) := by
                simpa [hRunYes] using hRun
              exact ihNext hShapeNext fuel stY st' result hBranchTyped hValidNext hRunNext

        · simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hRun
          have hGuardValid : (ArrProp.not guard).Holds st := by
            intro h
            exact hGuard ((ArrProp.evalBool_eq_true_iff guard st hDec).mpr h)
          have hValidNo : ∀ f ∈ ArrProp.not guard :: facts, f.Holds st := by
            intro f hf
            rcases List.mem_cons.mp hf with rfl | hf
            · exact hGuardValid
            · exact hValid f hf
          cases hRunNo : no.runAux fuel st with
          | none => simp [hRunNo] at hRun
          | some p =>
            rcases p with ⟨stN, retN⟩
            cases retN with
            | some rN =>
              have hRunNo' : no.runAux fuel st = some (stN, some rN) := hRunNo
              have hEq : (stN, some rN) = (st', result) := by
                simpa [hRunNo] using hRun
              have hState : stN = st' := congrArg Prod.fst hEq
              subst stN
              exact ihNo hShapeNo fuel st st' (some rN) hTyped hValidNo
                hRunNo'
            | none =>
              have hBranchTyped : WellTypedArrState widths stN :=
                ihNo hShapeNo fuel st stN none hTyped hValidNo hRunNo
              obtain ⟨factsN, hOutN, hFactsN⟩ :=
                hNo.safe_and_cont fuel st hValidNo |>.2 stN hRunNo
              obtain ⟨hVarsN, hArrsN⟩ :=
                ArrFlow.runAux_preserves_unassigned fuel st stN none no hRunNo
              have hValidNext : ∀ f ∈ joinArrFacts facts yes no outY outN, f.Holds stN :=
                joinArrFacts_holds_no hOutN hValid hFactsN hVarsN hArrsN
              have hRunNext : next.runAux fuel stN = some (st', result) := by
                simpa [hRunNo] using hRun
              exact ihNext hShapeNext fuel stN st' result hBranchTyped hValidNext hRunNext

  | @obligations facts goals next out hGoals hNext hLocalNext ih =>
      cases hShape with
      | obligations hShapeNext =>
        have hValidNext : ∀ f ∈ goals ++ facts, f.Holds st := by
          intro f hf
          rcases List.mem_append.mp hf with hG | hF
          · exact hGoals f hG st hValid
          · exact hValid f hF
        have hRunNext : next.runAux fuel st = some (st', result) := by
          simpa [ArrFlow.runAux] using hRun
        exact ih hShapeNext fuel st st' result hTyped hValidNext hRunNext
  | @assert facts goals next out hGoals hNext hLocalNext ih =>
      cases hShape with
      | assert hShapeNext =>
        have hValidNext : ∀ f ∈ goals ++ facts, f.Holds st := by
          intro f hf
          rcases List.mem_append.mp hf with hG | hF
          · exact proveArrPoint_sound facts f st (hGoals f hG) hValid
          · exact hValid f hF
        have hRunNext : next.runAux fuel st = some (st', result) := by
          simpa [ArrFlow.runAux] using hRun
        exact ih hShapeNext fuel st st' result hTyped hValidNext hRunNext
  | @arrayInit facts arrId elems next out hAv hNext hFits hLocalNext ih =>
      cases hShape with
      | arrayInit hShapeNext =>
        obtain ⟨bits, hWidth, hFits⟩ := hFits st hValid
        have hTypedStep := arrayInit_runAux_preserves_wellTyped widths st arrId bits elems
          hTyped hWidth (by
            intro value hValue
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hValue
            exact hFits e he)
        let vals := elems.map (·.eval st)
        let av : ArrVal := { len := vals.length, data := fun k => vals[k]?.getD 0 }
        let stInit := (st.1, updateArrEnv st.2 arrId av)
        have hValidNext : ∀ f ∈
            (.eq (.arrLen arrId) (.const elems.length) ::
              (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
              filterArrAvoidsArrs [arrId] facts), f.Holds stInit := by
          intro f hf
          rcases List.mem_cons.mp hf with hLen | hTail
          · subst f
            simp [ArrProp.Holds, ArrExpr.eval, stInit, updateArrEnv, av, vals]
          · rcases List.mem_append.mp hTail with hElem | hFrame
            · obtain ⟨⟨e, i⟩, hMem, rfl⟩ := List.mem_map.mp hElem
              obtain ⟨hMemE, hGetE⟩ := zipIdx_mem hMem
              have hAvE := hAv e hMemE
              simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, stInit, updateArrEnv,
                ↓reduceIte]
              have hEq : vals[i]? = some (e.eval st) := by
                simp [vals, List.getElem?_map, hGetE]
              have hData : av.data i = e.eval st := by
                show vals[i]?.getD 0 = e.eval st
                rw [hEq]
                rfl
              rw [hData]
              exact (ArrTerm.eval_congr_arr.eval_congr_arr_expr hAvE
                (fun a ha => by simp [updateArrEnv, ha])).symm
            · exact filterArrAvoidsArrs_holds hValid
                (fun a ha => by
                  have hNe : a ≠ arrId := fun h => ha (by simp [h])
                  simp [updateArrEnv, hNe]) f hFrame
        have hRunNext : next.runAux fuel stInit = some (st', result) := by
          simpa [ArrFlow.runAux, stInit, av, vals] using hRun
        exact ih hShapeNext fuel stInit st' result hTypedStep hValidNext hRunNext
  | @arrayRead facts dstId arrId idx next out hBound hNext hWidths hLocalNext ih =>
      cases hShape with
      | arrayRead hShapeNext =>
        obtain ⟨bits, hDstWidth, hSrcWidth⟩ := hWidths
        have hLt : idx.eval st < (st.2 arrId).len :=
          proveArrPoint_sound facts (.lt idx (.arrLen arrId)) st hBound hValid
        have hTypedStep :=
          arrayRead_preserves_wellTyped widths st dstId arrId (idx.eval st) bits
            hTyped hDstWidth hSrcWidth hLt
        let stRead := (updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)), st.2)
        have hValidNext : ∀ f ∈
            ((if idx.avoidsVar dstId then
                [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
              filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)),
            f.Holds stRead := by
          intro f hf
          rcases List.mem_append.mp hf with hEq | hRest
          · by_cases hAv : idx.avoidsVar dstId = true
            · simp [hAv] at hEq
              subst f
              have hIdx : idx.eval stRead = idx.eval st :=
                ArrTerm.eval_congr_var.eval_congr_var_expr hAv
                  (fun k hk => by simp [updateEnv, hk])
              simp [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, stRead, updateEnv, hIdx]
            · simp [hAv] at hEq
          · exact filterArrAvoidsVars_holds
              (fun g hg => by
                rcases List.mem_cons.mp hg with rfl | hF
                · exact hLt
                · exact hValid g hF)
              (fun k hk => by
                have hNe : k ≠ dstId := by simpa using hk
                simp [updateEnv, hNe]) f hRest
        have hRunNext : next.runAux fuel stRead = some (st', result) := by
          simpa [ArrFlow.runAux, hLt, stRead] using hRun
        exact ih hShapeNext fuel stRead st' result hTypedStep hValidNext hRunNext
  | @arrayWrite facts dst src idx value next out hNe hAvIdx hAvVal hBound hNext hWidths hFit hLocalNext ih =>
      cases hShape with
      | arrayWrite hShapeNext =>
        obtain ⟨bits, hDstWidth, hSrcWidth⟩ := hWidths
        obtain ⟨fitBits, hFitWidth, hValue⟩ := hFit st hValid
        have hBitsEq : fitBits = bits :=
          Option.some.inj (hFitWidth.symm.trans hDstWidth)
        subst fitBits
        have hLt : idx.eval st < (st.2 src).len :=
          proveArrPoint_sound facts (.lt idx (.arrLen src)) st hBound hValid
        have hTypedStep := arrayWrite_preserves_wellTyped widths st dst src
          (idx.eval st) (value.eval st) bits hTyped hDstWidth hSrcWidth hLt hValue
        let stWrite :=
          (st.1, updateArrEnv st.2 dst ((st.2 src).write (idx.eval st) (value.eval st)))
        have hValidNext := arrayWrite_facts_holds hNe hAvIdx hAvVal hLt hValid
        have hRunNext : next.runAux fuel stWrite = some (st', result) := by
          simpa [ArrFlow.runAux, hLt, stWrite] using hRun
        exact ih hShapeNext fuel stWrite st' result hTypedStep hValidNext hRunNext
  | @arraySwap facts dst src i j next out hNe hAvI hAvJ hBoundI hBoundJ hNext hWidths hLocalNext ih =>
      cases hShape with
      | arraySwap hShapeNext =>
        obtain ⟨bits, hDstWidth, hSrcWidth⟩ := hWidths
        have hLtI : i.eval st < (st.2 src).len :=
          proveArrPoint_sound facts (.lt i (.arrLen src)) st hBoundI hValid
        have hLtJ : j.eval st < (st.2 src).len :=
          proveArrPoint_sound facts (.lt j (.arrLen src)) st hBoundJ hValid
        have hTypedStep := arraySwap_preserves_wellTyped widths st dst src
          (i.eval st) (j.eval st) bits hTyped hDstWidth hSrcWidth hLtI hLtJ
        let stSwap :=
          (st.1, updateArrEnv st.2 dst ((st.2 src).swap (i.eval st) (j.eval st)))
        have hValidNext := arraySwap_facts_holds hNe hAvI hAvJ hLtI hLtJ hValid
        have hRunNext : next.runAux fuel stSwap = some (st', result) := by
          simpa [ArrFlow.runAux, hLtI, hLtJ, stSwap] using hRun
        exact ih hShapeNext fuel stSwap st' result hTypedStep hValidNext hRunNext
  | @arrayCopy facts dst src next out hNe hNext hWidths hLocalNext ih =>
      cases hShape with
      | arrayCopy hShapeNext =>
        obtain ⟨bits, hDstWidth, hSrcWidth⟩ := hWidths
        have hTypedStep := arrayCopy_preserves_wellTyped widths st dst src bits
          hTyped hDstWidth hSrcWidth
        let aenv' := updateArrEnv st.2 dst (st.2 src)
        let stCopy := (st.1, aenv')
        have hEqDst : aenv' dst = aenv' src := by
          simp [aenv', updateArrEnv, hNe.symm]
        have hOther : ∀ k, k ∉ [dst] → st.2 k = aenv' k := by
          intro k hk
          have hNe' : k ≠ dst := fun h => hk (by simp [h])
          simp [aenv', updateArrEnv, hNe']
        have hValidNext : ∀ f ∈
            (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
              ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
              filterArrAvoidsArrs [dst] facts), f.Holds stCopy := by
          intro f hf
          rcases List.mem_cons.mp hf with hPerm | hTail
          · subst f
            simp only [ArrProp.Holds, stCopy, aenv', updateArrEnv, ↓reduceIte, hNe.symm]
            exact Array.Perm.refl _
          · rcases List.mem_cons.mp hTail with hLen | hTail'
            · subst f
              simp [ArrProp.Holds, ArrExpr.eval, stCopy, aenv', updateArrEnv, hNe.symm]
            · rcases List.mem_append.mp hTail' with hSub | hFr
              · obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hSub
                have hOrigH := filterArrAvoidsArrs_holds (arrs := [dst])
                  (env := st.1) (ae1 := st.2) (ae2 := aenv') hValid hOther orig hOrig
                exact (substArrId_holds src dst orig stCopy hEqDst).mpr hOrigH
              · exact filterArrAvoidsArrs_holds (arrs := [dst])
                  (env := st.1) (ae1 := st.2) (ae2 := aenv') hValid hOther f hFr
        have hRunNext : next.runAux fuel stCopy = some (st', result) := by
          simpa [ArrFlow.runAux, stCopy, aenv'] using hRun
        exact ih hShapeNext fuel stCopy st' result hTypedStep hValidNext hRunNext
  | @call facts callee scalarArgs arrayArgs resultId outputs pres posts body next out hCall hNext hBoundary hLocalNext ihNext =>
    cases hShape
  | @whileLoop facts guard invs measure body updates arrUpdates next outBody out
      hDec hMeasV hMeasA hSafe hInit hBody hPres hNext hBoundary hBodyWidth hNextWidth
      ihBody ihNext =>
    cases hShape
  | @forRange facts idx lo hi invs body updates arrUpdates next outBody out
      hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs hHiAvArrs hSafeInvs hEntry
      hInit hBody hPres hNext hBoundary hBodyWidth hNextWidth ihBody ihNext =>
    cases hShape


/-! ### Task 3: loop/call width contracts and full-flow preservation -/

theorem updateEnv_preserves_wellTyped (widths : ArrWidthCtx) (st : ArrState)
    (id value : Nat) (hTyped : WellTypedArrState widths st)
    (hFit : ∀ bits, widths.scalarBits id = some bits → fitsWidth bits value) :
    WellTypedArrState widths (updateEnv st.1 id value, st.2) := by
  constructor
  · intro key bits hWidth
    by_cases hKey : key = id
    · subst key
      simpa [updateEnv] using hFit bits hWidth
    · simpa [updateEnv, hKey] using hTyped.1 key bits hWidth
  · intro key bits idx hWidth hBound
    exact hTyped.2 key bits idx hWidth hBound

theorem applyArrScalarUpdates_preserves_wellTyped (widths : ArrWidthCtx)
    (updates : List (Nat × ArrExpr)) (st : ArrState)
    (hTyped : WellTypedArrState widths st)
    (hFit : ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ updates → ∀ bits,
      widths.scalarBits id = some bits → e.fitsOn widths st bits) :
    WellTypedArrState widths (applyArrScalarUpdates updates st, st.2) := by
  constructor
  · intro id bits hWidth
    change fitsWidth bits (applyArrScalarUpdates updates st id)
    rw [applyArrScalarUpdates_eq_find]
    unfold lookupVarUpd
    cases hFind : updates.find? (fun p => p.1 == id) with
    | none =>
      simp only [ArrExpr.eval]
      exact hTyped.1 id bits hWidth
    | some p =>
      have hMem : p ∈ updates := List.mem_of_find?_eq_some hFind
      have hIdEq : p.1 = id :=
        beq_iff_eq.mp (List.find?_some (p := fun q : Nat × ArrExpr => q.1 == id) hFind)
      obtain ⟨k, e⟩ := p
      simp only [] at hIdEq
      subst k
      simp only []
      exact hFit id e hMem bits hWidth
  · intro id bits idx hWidth hBound
    exact hTyped.2 id bits idx hWidth hBound

theorem applyArrEnvUpdates_preserves_wellTyped (widths : ArrWidthCtx)
    (arrUpdates : List (Nat × Nat)) (st : ArrState)
    (hTyped : WellTypedArrState widths st)
    (hEq : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates → ∀ bits,
      widths.arrayBits dst = some bits → widths.arrayBits src = some bits) :
    WellTypedArrState widths (st.1, applyArrEnvUpdates arrUpdates st.2) := by
  constructor
  · intro id bits hWidth
    exact hTyped.1 id bits hWidth
  · intro id bits idx hWidth hBound
    change idx < (applyArrEnvUpdates arrUpdates st.2 id).len at hBound
    change fitsWidth bits ((applyArrEnvUpdates arrUpdates st.2 id).data idx)
    rw [applyArrEnvUpdates_eq_find] at hBound ⊢
    unfold lookupArrUpd at hBound ⊢
    cases hFind : arrUpdates.find? (fun p => p.1 == id) with
    | none =>
      rw [hFind] at hBound
      exact hTyped.2 id bits idx hWidth hBound
    | some p =>
      have hMem : p ∈ arrUpdates := List.mem_of_find?_eq_some hFind
      have hIdEq : p.1 = id :=
        beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat => q.1 == id) hFind)
      obtain ⟨k, src⟩ := p
      simp only [] at hIdEq
      subst k
      rw [hFind] at hBound
      exact hTyped.2 src bits idx (hEq id src hMem bits hWidth) hBound

theorem arrCallInputState_preserves_wellTyped (widths : ArrWidthCtx)
    (scalarArgs : List (Nat × ArrExpr)) (arrayArgs : List (Nat × Nat)) (st : ArrState)
    (hTyped : WellTypedArrState widths st)
    (hScalar : ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ scalarArgs → ∀ bits,
      widths.scalarBits id = some bits → e.fitsOn widths st bits)
    (hArray : ∀ (id src : Nat), (id, src) ∈ arrayArgs → ∀ bits,
      widths.arrayBits id = some bits → widths.arrayBits src = some bits) :
    WellTypedArrState widths (arrCallInputState scalarArgs arrayArgs st) := by
  have hScalarFold : ∀ (args : List (Nat × ArrExpr)) (env : Env),
      (∀ (id : Nat) (e : ArrExpr), (id, e) ∈ args → ∀ bits,
        widths.scalarBits id = some bits → e.fitsOn widths st bits) →
      (∀ (id : Nat) (bits : Nat), widths.scalarBits id = some bits →
        fitsWidth bits (env id)) →
      ∀ (id : Nat) (bits : Nat), widths.scalarBits id = some bits →
        fitsWidth bits ((args.foldl
          (fun env (p : Nat × ArrExpr) => updateEnv env p.1 (p.2.eval st)) env) id) := by
    intro args
    induction args with
    | nil =>
      intro env _ hEnv id bits hWidth
      exact hEnv id bits hWidth
    | cons pair rest ih =>
      obtain ⟨i, v⟩ := pair
      intro env hFit hEnv id bits hWidth
      have hEnv' : ∀ (key : Nat) (b : Nat), widths.scalarBits key = some b →
          fitsWidth b ((updateEnv env i (v.eval st)) key) := by
        intro key b hKeyWidth
        by_cases hKey : key = i
        · subst key
          have hFitCard := hFit i v (by simp) b hKeyWidth
          simpa [updateEnv, ArrExpr.fitsOn] using hFitCard
        · simpa [updateEnv, hKey] using hEnv key b hKeyWidth
      have hRestFit : ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ rest → ∀ bits,
          widths.scalarBits id = some bits → e.fitsOn widths st bits :=
        fun id e hMem => hFit id e (List.mem_cons_of_mem _ hMem)
      exact ih (updateEnv env i (v.eval st)) hRestFit hEnv' id bits hWidth
  have hArrayFold : ∀ (args : List (Nat × Nat)) (aenv : ArrEnv),
      (∀ (id src : Nat), (id, src) ∈ args → ∀ bits,
        widths.arrayBits id = some bits → widths.arrayBits src = some bits) →
      (∀ (id : Nat) (bits : Nat), widths.arrayBits id = some bits →
        (aenv id).Fits bits) →
      ∀ (id : Nat) (bits : Nat), widths.arrayBits id = some bits →
        ((args.foldl (fun aenv (p : Nat × Nat) => updateArrEnv aenv p.1 (st.2 p.2)) aenv) id).Fits bits := by
    intro args
    induction args with
    | nil =>
      intro aenv _ hEnv id bits hWidth
      exact hEnv id bits hWidth
    | cons pair rest ih =>
      obtain ⟨dst, src⟩ := pair
      intro aenv hEq hEnv id bits hWidth
      have hEnv' : ∀ (key : Nat) (b : Nat), widths.arrayBits key = some b →
          ((updateArrEnv aenv dst (st.2 src)) key).Fits b := by
        intro key b hKeyWidth
        by_cases hKey : key = dst
        · subst key
          simp only [updateArrEnv, ↓reduceIte]
          exact fun idx hBound => hTyped.2 src b idx (hEq dst src (by simp) b hKeyWidth) hBound
        · simpa [updateArrEnv, hKey] using hEnv key b hKeyWidth
      have hRestEq : ∀ (id src : Nat), (id, src) ∈ rest → ∀ bits,
          widths.arrayBits id = some bits → widths.arrayBits src = some bits :=
        fun id src hMem => hEq id src (List.mem_cons_of_mem _ hMem)
      exact ih (updateArrEnv aenv dst (st.2 src)) hRestEq hEnv' id bits hWidth
  constructor
  · intro id bits hWidth
    exact hScalarFold scalarArgs st.1 hScalar hTyped.1 id bits hWidth
  · intro id bits idx hWidth hBound
    exact hArrayFold arrayArgs st.2 hArray
      (fun key b hKeyWidth => fun j hj => hTyped.2 key b j hKeyWidth hj)
      id bits hWidth idx hBound

theorem arrCallOutputState_preserves_wellTyped (widths : ArrWidthCtx)
    (resultId : Nat) (outputs : List (Nat × Nat)) (result : Nat)
    (caller callee : ArrState) (hCallee : WellTypedArrState widths callee)
    (hResult : ∀ bits, widths.scalarBits resultId = some bits →
      fitsWidth bits result)
    (hOutputs : ∀ (dst src : Nat), (dst, src) ∈ outputs → ∀ bits,
      widths.arrayBits dst = some bits → widths.arrayBits src = some bits) :
    WellTypedArrState widths (arrCallOutputState resultId outputs result caller callee) := by
  have hScalar : WellTypedArrState widths (updateEnv callee.1 resultId result, callee.2) :=
    updateEnv_preserves_wellTyped widths callee resultId result hCallee hResult
  have hArrayFold : ∀ (args : List (Nat × Nat)) (aenv : ArrEnv),
      (∀ (id src : Nat), (id, src) ∈ args → ∀ bits,
        widths.arrayBits id = some bits → widths.arrayBits src = some bits) →
      (∀ (id : Nat) (bits : Nat), widths.arrayBits id = some bits →
        (aenv id).Fits bits) →
      ∀ (id : Nat) (bits : Nat), widths.arrayBits id = some bits →
        ((args.foldl (fun aenv (p : Nat × Nat) => updateArrEnv aenv p.1 (callee.2 p.2)) aenv) id).Fits bits := by
    intro args
    induction args with
    | nil =>
      intro aenv _ hEnv id bits hWidth
      exact hEnv id bits hWidth
    | cons pair rest ih =>
      obtain ⟨dst, src⟩ := pair
      intro aenv hEq hEnv id bits hWidth
      have hEnv' : ∀ (key : Nat) (b : Nat), widths.arrayBits key = some b →
          ((updateArrEnv aenv dst (callee.2 src)) key).Fits b := by
        intro key b hKeyWidth
        by_cases hKey : key = dst
        · subst key
          simp only [updateArrEnv, ↓reduceIte]
          exact fun idx hBound => hCallee.2 src b idx (hEq dst src (by simp) b hKeyWidth) hBound
        · simpa [updateArrEnv, hKey] using hEnv key b hKeyWidth
      have hRestEq : ∀ (id src : Nat), (id, src) ∈ rest → ∀ bits,
          widths.arrayBits id = some bits → widths.arrayBits src = some bits :=
        fun id src hMem => hEq id src (List.mem_cons_of_mem _ hMem)
      exact ih (updateArrEnv aenv dst (callee.2 src)) hRestEq hEnv' id bits hWidth
  have hArrayFits : ∀ (id : Nat) (bits : Nat), widths.arrayBits id = some bits →
      ((arrCallOutputState resultId outputs result caller callee).2 id).Fits bits :=
    fun id bits hWidth => hArrayFold outputs callee.2 hOutputs
      (fun key b hKeyWidth => fun j hj => hCallee.2 key b j hKeyWidth hj) id bits hWidth
  constructor
  · intro id bits hWidth
    by_cases hId : id = resultId
    · subst id
      have hVal : (arrCallOutputState resultId outputs result caller callee).1 resultId =
          result := by
        simp [arrCallOutputState, updateEnv]
      rw [hVal]
      exact hResult bits hWidth
    · have hVal : (arrCallOutputState resultId outputs result caller callee).1 id = callee.1 id := by
        simp [arrCallOutputState, updateEnv, hId]
      rw [hVal]
      exact hCallee.1 id bits hWidth
  · intro id bits idx hWidth hBound
    exact hArrayFits id bits hWidth idx hBound


theorem runArrWhile_preserves_wellTyped {widths : ArrWidthCtx} {facts : List ArrProp}
    {guard : ArrProp} {invs : List ArrProp} {measure : ArrExpr} {body : ArrFlow}
    {updates : List (Nat × ArrExpr)} {arrUpdates : List (Nat × Nat)}
    {outBody : Option (List ArrProp)}
    (hDec : guard.isDecidable = true)
    (_hMeasV : ∀ v ∈ body.assignedVars, measure.avoidsVar v = true)
    (_hMeasA : ∀ a ∈ body.assignedArrs, measure.avoidsArr a = true)
    (hSafe : ∀ inv ∈ invs, safeLoopSubst updates inv = true)
    (hInit : ∀ inv ∈ invs, ArrFactsEntails facts inv)
    (hPres : ∀ outB, outBody = some outB →
      (∀ inv ∈ invs, ArrFactsEntails outB (substLoopProp updates arrUpdates inv)) ∧
      ArrFactsEntails outB (.lt (substLoopExpr updates arrUpdates measure) measure))
    (hBodyPres : ∀ (fuel : Nat) (st st' : ArrState) (r : Option Nat),
      (∀ f ∈ (guard :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)),
        f.Holds st) →
      WellTypedArrState widths st →
      body.runAux fuel st = some (st', r) → WellTypedArrState widths st')
    (hBodySafe : ∀ (fuel : Nat) (st : ArrState),
      (∀ f ∈ (guard :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)),
        f.Holds st) →
      body.runAux fuel st ≠ none ∧
      (∀ st', body.runAux fuel st = some (st', none) →
        ∃ outB, outBody = some outB ∧ ∀ f ∈ outB, f.Holds st'))
    (hScalarFit : ∀ st, WellTypedArrState widths st →
      (∀ outB, outBody = some outB → ∀ f ∈ outB, f.Holds st) →
      (∃ outB, outBody = some outB) →
      ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ updates → ∀ bits,
        widths.scalarBits id = some bits → e.fitsOn widths st bits)
    (hArrEq : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates → ∀ bits,
      widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
    (fuel : Nat) (st st' : ArrState) (result : Option Nat)
    (hTyped : WellTypedArrState widths st)
    (hValid : ∀ f ∈ facts, f.Holds st)
    (hRun : runArrWhile guard (body.runAux fuel) updates arrUpdates
      (measure.eval st + 1) st = some (st', result)) :
    WellTypedArrState widths st' := by
  let modVars := body.assignedVars ++ updates.map Prod.fst
  let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
  let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
  have hInit0 : ∀ inv ∈ invs, inv.Holds st :=
    fun inv hInv => hInit inv hInv st hValid
  have hFr0 : ∀ f ∈ frameFacts, f.Holds st := fun f hf =>
    filterArrAvoidsArrs_holds (arrs := modArrs) (env := st.1) (ae1 := st.2) (ae2 := st.2)
      (filterArrAvoidsVars_holds (vars := modVars) (env1 := st.1) (env2 := st.1)
        (aenv := st.2) hValid (fun _ _ => rfl)) (fun _ _ => rfl) f hf
  have key : ∀ (steps : Nat) (stCur : ArrState),
      (∀ inv ∈ invs, inv.Holds stCur) →
      (∀ f ∈ frameFacts, f.Holds stCur) →
      WellTypedArrState widths stCur →
      runArrWhile guard (body.runAux fuel) updates arrUpdates steps stCur =
        some (st', result) →
      WellTypedArrState widths st' := by
    intro steps
    induction steps with
    | zero =>
      intro stCur _ _ hTypedCur hRunCur
      simp only [runArrWhile, Option.some.injEq, Prod.mk.injEq] at hRunCur
      obtain ⟨rfl, -⟩ := hRunCur
      exact hTypedCur
    | succ s ih =>
      intro stCur hInvs hFr hTypedCur hRunCur
      simp only [runArrWhile] at hRunCur
      by_cases hG : guard.evalBool stCur = true
      · simp only [hG, ↓reduceIte] at hRunCur
        have hG' : guard.Holds stCur :=
          (ArrProp.evalBool_eq_true_iff guard stCur hDec).mp hG
        have hLoopValid : ∀ f ∈ (guard :: invs ++ frameFacts), f.Holds stCur := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact hG'
          · rcases List.mem_append.mp hf1 with hI | hF
            · exact hInvs f hI
            · exact hFr f hF
        cases hRunB : body.runAux fuel stCur with
        | none => exact False.elim ((hBodySafe fuel stCur hLoopValid).1 hRunB)
        | some p =>
          rcases p with ⟨st1, r1⟩
          cases r1 with
          | some v =>
            have hT1 : WellTypedArrState widths st1 :=
              hBodyPres fuel stCur st1 (some v) hLoopValid hTypedCur hRunB
            have hEq : (st1, some v) = (st', result) := by
              simpa [hRunB] using hRunCur
            obtain ⟨rfl, -⟩ := Prod.mk.inj hEq
            exact hT1
          | none =>
            obtain ⟨outB, hOB, hOutB⟩ := (hBodySafe fuel stCur hLoopValid).2 st1 hRunB
            have hT1 : WellTypedArrState widths st1 :=
              hBodyPres fuel stCur st1 none hLoopValid hTypedCur hRunB
            obtain ⟨hVB, hAB⟩ :=
              ArrFlow.runAux_preserves_unassigned fuel stCur st1 none body hRunB
            let stNext : ArrState :=
              (applyArrScalarUpdates updates st1, applyArrEnvUpdates arrUpdates st1.2)
            have hOutValid : ∀ oB, outBody = some oB → ∀ f ∈ oB, f.Holds st1 := by
              intro oB hEq
              have hEqB : oB = outB := Option.some.inj (hEq.symm.trans hOB)
              subst oB
              exact hOutB
            have hTNext : WellTypedArrState widths stNext := by
              have h1 := applyArrScalarUpdates_preserves_wellTyped widths updates st1 hT1
                (hScalarFit st1 hT1 hOutValid ⟨outB, hOB⟩)
              have h2 := applyArrEnvUpdates_preserves_wellTyped widths arrUpdates st1 hT1 hArrEq
              exact ⟨h1.1, h2.2⟩
            have hInvsNext : ∀ inv ∈ invs, inv.Holds stNext := by
              intro inv hInv
              have hPrv := (hPres outB hOB).1 inv hInv st1 hOutB
              exact (substLoopProp_holds updates arrUpdates inv st1 (hSafe inv hInv)).mp hPrv
            have hFrNext : ∀ f ∈ frameFacts, f.Holds stNext := by
              intro f hf
              have hAvA : (modArrs.all (fun a => f.avoidsArr a)) = true :=
                (List.mem_filter.mp hf).2
              have hAvV : (modVars.all (fun v => f.avoidsVar v)) = true :=
                (List.mem_filter.mp (List.mem_filter.mp hf).1).2
              have hEqV : ∀ v, v ∉ modVars → stCur.1 v = stNext.1 v := by
                intro v hv
                have hvB : v ∉ body.assignedVars :=
                  fun h => hv (List.mem_append_left _ h)
                have hvU : v ∉ updates.map Prod.fst :=
                  fun h => hv (List.mem_append_right _ h)
                exact (hVB v hvB).trans
                  (applyArrScalarUpdates_eq_of_not_mem updates st1 v hvU).symm
              have hEqA : ∀ a, a ∉ modArrs → stCur.2 a = stNext.2 a := by
                intro a ha
                have haB : a ∉ body.assignedArrs :=
                  fun h => ha (List.mem_append_left _ h)
                have haU : a ∉ arrUpdates.map Prod.fst :=
                  fun h => ha (List.mem_append_right _ h)
                exact (hAB a haB).trans
                  (applyArrEnvUpdates_eq_of_not_mem arrUpdates st1.2 a haU).symm
              have h1 : f.Holds (stCur.1, stNext.2) :=
                filterArrAvoidsArrs_holds (facts := [f]) (arrs := modArrs)
                  (env := stCur.1) (ae1 := stCur.2) (ae2 := stNext.2)
                  (fun g hg => by
                    simp only [List.mem_singleton] at hg
                    subst hg
                    exact hFr _ hf)
                  hEqA f (by
                    simp only [filterArrAvoidsArrs, List.mem_filter, List.mem_singleton,
                      true_and]
                    exact hAvA)
              exact filterArrAvoidsVars_holds (facts := [f]) (vars := modVars)
                (env1 := stCur.1) (env2 := stNext.1) (aenv := stNext.2)
                (fun g hg => by
                  simp only [List.mem_singleton] at hg
                  subst hg
                  exact h1)
                hEqV f (by
                  simp only [filterArrAvoidsVars, List.mem_filter, List.mem_singleton,
                    true_and]
                  exact hAvV)
            have hRec : runArrWhile guard (body.runAux fuel) updates arrUpdates s stNext =
                some (st', result) := by
              simpa [hRunB, stNext] using hRunCur
            exact ih stNext hInvsNext hFrNext hTNext hRec
      · simp only [hG, Bool.false_eq_true, ↓reduceIte] at hRunCur
        simp only [Option.some.injEq, Prod.mk.injEq] at hRunCur
        obtain ⟨rfl, -⟩ := hRunCur
        exact hTypedCur
  exact key (measure.eval st + 1) st hInit0 hFr0 hTyped hRun


theorem runArrFor_preserves_wellTyped {widths : ArrWidthCtx} {facts : List ArrProp}
    {idx : Nat} {lo hi : ArrExpr} {invs : List ArrProp} {body : ArrFlow}
    {updates : List (Nat × ArrExpr)} {arrUpdates : List (Nat × Nat)}
    {outBody : Option (List ArrProp)}
    (hIdxNotIn : idx ∉ body.assignedVars)
    (_hIdxNotUpd : idx ∉ updates.map Prod.fst)
    (hLoV : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst),
      lo.avoidsVar v = true)
    (hHiV : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst),
      hi.avoidsVar v = true)
    (hLoA : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst,
      lo.avoidsArr a = true)
    (hHiA : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst,
      hi.avoidsArr a = true)
    (hSafe : ∀ inv ∈ invs,
      safeLoopSubst ((idx, .add (.var idx) (.const 1)) :: updates) inv = true)
    (hEntry : ArrFactsEntails facts (.le lo hi))
    (hInit : ∀ inv ∈ invs,
      ArrFactsEntails (.eq (.var idx) lo :: filterArrAvoidsVars [idx] facts) inv)
    (hPres : ∀ outB, outBody = some outB →
      ∀ inv ∈ invs, ArrFactsEntails outB
        (substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv))
    (hBodyPres : ∀ (fuel : Nat) (st st' : ArrState) (r : Option Nat),
      (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)),
        f.Holds st) →
      WellTypedArrState widths st →
      body.runAux fuel st = some (st', r) → WellTypedArrState widths st')
    (hBodySafe : ∀ (fuel : Nat) (st : ArrState),
      (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)),
        f.Holds st) →
      body.runAux fuel st ≠ none ∧
      (∀ st', body.runAux fuel st = some (st', none) →
        ∃ outB, outBody = some outB ∧ ∀ f ∈ outB, f.Holds st'))
    (hIdxFit : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
      ∀ bits, widths.scalarBits idx = some bits → lo.fitsOn widths st bits)
    (hScalarFit : ∀ st, WellTypedArrState widths st →
      (∀ outB, outBody = some outB → ∀ f ∈ outB, f.Holds st) →
      (∃ outB, outBody = some outB) →
      ∀ (id : Nat) (e : ArrExpr),
        (id, e) ∈ ((idx, .add (.var idx) (.const 1)) :: updates) → ∀ bits,
        widths.scalarBits id = some bits → e.fitsOn widths st bits)
    (hArrEq : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates → ∀ bits,
      widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
    (fuel : Nat) (st st' : ArrState) (result : Option Nat)
    (hTyped : WellTypedArrState widths st)
    (hValid : ∀ f ∈ facts, f.Holds st)
    (hRun : runArrFor idx (body.runAux fuel) updates arrUpdates
      (hi.eval st - lo.eval st) (updateEnv st.1 idx (lo.eval st), st.2) =
      some (st', result)) :
    WellTypedArrState widths st' := by
  let upd := (idx, ArrExpr.add (.var idx) (.const 1)) :: updates
  let modVars := idx :: (body.assignedVars ++ updates.map Prod.fst)
  let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
  let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
  have hLe : lo.eval st ≤ hi.eval st := hEntry st hValid
  have hFrame0 : ∀ f ∈ frameFacts, f.Holds (updateEnv st.1 idx (lo.eval st), st.2) :=
    fun f hf => filterArrAvoidsArrs_holds (arrs := modArrs)
      (env := updateEnv st.1 idx (lo.eval st)) (ae1 := st.2) (ae2 := st.2)
      (filterArrAvoidsVars_holds (vars := modVars)
        (env1 := st.1) (env2 := updateEnv st.1 idx (lo.eval st)) (aenv := st.2) hValid
        (fun v hv => by
          have hNe : v ≠ idx := fun h => hv (by simp [modVars, h])
          simp [updateEnv, hNe]))
      (fun _ _ => rfl) f hf
  have hLo0 : lo.eval (updateEnv st.1 idx (lo.eval st), st.2) = lo.eval st :=
    ArrTerm.eval_congr_var.eval_congr_var_expr (hLoV idx (by simp))
      (fun v hv => by simp [updateEnv, hv])
  have hHi0 : hi.eval (updateEnv st.1 idx (lo.eval st), st.2) = hi.eval st :=
    ArrTerm.eval_congr_var.eval_congr_var_expr (hHiV idx (by simp))
      (fun v hv => by simp [updateEnv, hv])
  have hInit0 : ∀ inv ∈ invs, inv.Holds (updateEnv st.1 idx (lo.eval st), st.2) := by
    intro inv hInv
    apply hInit inv hInv
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hF
    · simp only [ArrProp.Holds, ArrExpr.eval, updateEnv, ↓reduceIte, hLo0]
    · exact filterArrAvoidsVars_holds (vars := [idx])
        (env1 := st.1) (env2 := updateEnv st.1 idx (lo.eval st)) (aenv := st.2) hValid
        (fun v hv => by
          have hNe : v ≠ idx := fun h => hv (by simp [h])
          simp [updateEnv, hNe]) f hF
  have hTyped0 : WellTypedArrState widths (updateEnv st.1 idx (lo.eval st), st.2) :=
    updateEnv_preserves_wellTyped widths st idx (lo.eval st) hTyped
      (fun bits hWidth => hIdxFit st hValid hTyped bits hWidth)
  have key : ∀ (steps : Nat) (stCur : ArrState),
      stCur.1 idx + steps = hi.eval st →
      lo.eval st ≤ stCur.1 idx →
      lo.eval stCur = lo.eval st →
      hi.eval stCur = hi.eval st →
      (∀ inv ∈ invs, inv.Holds stCur) →
      (∀ f ∈ frameFacts, f.Holds stCur) →
      WellTypedArrState widths stCur →
      runArrFor idx (body.runAux fuel) updates arrUpdates steps stCur =
        some (st', result) →
      WellTypedArrState widths st' := by
    intro steps
    induction steps with
    | zero =>
      intro stCur _ _ _ _ _ _ hTypedCur hRunCur
      simp only [runArrFor, Option.some.injEq, Prod.mk.injEq] at hRunCur
      obtain ⟨rfl, -⟩ := hRunCur
      exact hTypedCur
    | succ s ih =>
      intro stCur hSum hGeLo hLoCur hHiCur hInvs hFr hTypedCur hRunCur
      simp only [runArrFor] at hRunCur
      have hLoopValid : ∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi ::
          invs ++ frameFacts), f.Holds stCur := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf1
        · simp only [ArrProp.Holds, ArrExpr.eval, hLoCur]; exact hGeLo
        · rcases List.mem_cons.mp hf1 with rfl | hf2
          · simp only [ArrProp.Holds, ArrExpr.eval, hHiCur]; omega
          · rcases List.mem_append.mp hf2 with hI | hF
            · exact hInvs f hI
            · exact hFr f hF
      cases hRunB : body.runAux fuel stCur with
      | none => exact False.elim ((hBodySafe fuel stCur hLoopValid).1 hRunB)
      | some p =>
        rcases p with ⟨st1, r1⟩
        cases r1 with
        | some v =>
          have hT1 : WellTypedArrState widths st1 :=
            hBodyPres fuel stCur st1 (some v) hLoopValid hTypedCur hRunB
          have hEq : (st1, some v) = (st', result) := by
            simpa [hRunB] using hRunCur
          obtain ⟨rfl, -⟩ := Prod.mk.inj hEq
          exact hT1
        | none =>
          obtain ⟨outB, hOB, hOutB⟩ := (hBodySafe fuel stCur hLoopValid).2 st1 hRunB
          have hT1 : WellTypedArrState widths st1 :=
            hBodyPres fuel stCur st1 none hLoopValid hTypedCur hRunB
          obtain ⟨hVB, hAB⟩ :=
            ArrFlow.runAux_preserves_unassigned fuel stCur st1 none body hRunB
          have hIdx1 : st1.1 idx = stCur.1 idx := (hVB idx hIdxNotIn).symm
          let stNext : ArrState :=
            (applyArrScalarUpdates upd st1, applyArrEnvUpdates arrUpdates st1.2)
          have hOutValid : ∀ oB, outBody = some oB → ∀ f ∈ oB, f.Holds st1 := by
            intro oB hEq
            have hEqB : oB = outB := Option.some.inj (hEq.symm.trans hOB)
            subst oB
            exact hOutB
          have hTNext : WellTypedArrState widths stNext := by
            have h1 := applyArrScalarUpdates_preserves_wellTyped widths upd st1 hT1
              (hScalarFit st1 hT1 hOutValid ⟨outB, hOB⟩)
            have h2 := applyArrEnvUpdates_preserves_wellTyped widths arrUpdates st1 hT1 hArrEq
            exact ⟨h1.1, h2.2⟩
          have hNextIdx : stNext.1 idx = st1.1 idx + 1 := by
            simp only [stNext, upd, applyArrScalarUpdates, List.map_cons,
              List.find?_cons, beq_self_eq_true, ArrExpr.eval]
          have hEqV : ∀ v, v ∉ modVars → stCur.1 v = stNext.1 v := by
            intro v hv
            have hNe : v ≠ idx := fun h => hv (by simp [modVars, h])
            have hvB : v ∉ body.assignedVars := fun h => hv (by simp [modVars, h])
            have hvU : v ∉ upd.map Prod.fst := by
              simp only [upd, List.map_cons, List.mem_cons, not_or]
              exact ⟨hNe, fun h => hv (by simp [modVars, h])⟩
            exact (hVB v hvB).trans
              (applyArrScalarUpdates_eq_of_not_mem upd st1 v hvU).symm
          have hEqA : ∀ a, a ∉ modArrs → stCur.2 a = stNext.2 a := by
            intro a ha
            have haB : a ∉ body.assignedArrs := fun h => ha (List.mem_append_left _ h)
            have haU : a ∉ arrUpdates.map Prod.fst :=
              fun h => ha (List.mem_append_right _ h)
            exact (hAB a haB).trans
              (applyArrEnvUpdates_eq_of_not_mem arrUpdates st1.2 a haU).symm
          have hLo1 : lo.eval stNext = lo.eval st :=
            (eval_expr_congr_list hLoV hLoA hEqV hEqA).trans hLoCur
          have hHi1 : hi.eval stNext = hi.eval st :=
            (eval_expr_congr_list hHiV hHiA hEqV hEqA).trans hHiCur
          have hInvsNext : ∀ inv ∈ invs, inv.Holds stNext := by
            intro inv hInv
            have hPrv := hPres outB hOB inv hInv st1 hOutB
            exact (substLoopProp_holds upd arrUpdates inv st1 (hSafe inv hInv)).mp hPrv
          have hFrNext : ∀ f ∈ frameFacts, f.Holds stNext := by
            intro f hf
            have hAvA := (List.mem_filter.mp hf).2
            have hAvV := (List.mem_filter.mp (List.mem_filter.mp hf).1).2
            have h1 : f.Holds (stCur.1, stNext.2) :=
              filterArrAvoidsArrs_holds (facts := [f]) (arrs := modArrs)
                (env := stCur.1) (ae1 := stCur.2) (ae2 := stNext.2)
                (fun g hg => by
                  simp only [List.mem_singleton] at hg
                  subst hg
                  exact hFr _ hf)
                hEqA f (by
                  simp only [filterArrAvoidsArrs, List.mem_filter, List.mem_singleton,
                    true_and]
                  exact hAvA)
            exact filterArrAvoidsVars_holds (facts := [f]) (vars := modVars)
              (env1 := stCur.1) (env2 := stNext.1) (aenv := stNext.2)
              (fun g hg => by
                simp only [List.mem_singleton] at hg
                subst hg
                exact h1)
              hEqV f (by
                simp only [filterArrAvoidsVars, List.mem_filter, List.mem_singleton,
                  true_and]
                exact hAvV)
          have hRec : runArrFor idx (body.runAux fuel) updates arrUpdates s stNext =
              some (st', result) := by
            simpa [hRunB] using hRunCur
          exact ih stNext (by rw [hNextIdx, hIdx1]; omega)
            (by rw [hNextIdx, hIdx1]; omega) hLo1 hHi1 hInvsNext hFrNext hTNext hRec
  have hSum0 : (updateEnv st.1 idx (lo.eval st), st.2).1 idx +
      (hi.eval st - lo.eval st) = hi.eval st := by
    simp only [updateEnv, ↓reduceIte]
    omega
  exact key (hi.eval st - lo.eval st) (updateEnv st.1 idx (lo.eval st), st.2)
    hSum0 (by simp [updateEnv]) hLo0 hHi0 hInit0 hFrame0 hTyped0 hRun


/-- Width contracts for every `ArrFlow` constructor, indexed by an
    `ArrAccepted` derivation. Unlike `LocalWidthContracts`, the loop and call
    constructors carry decomposed premises (scalar update fits, array update
    width equalities, call copy-in fits/equalities, a semantic callee-body
    preservation premise, and a result-fit premise) instead of the boundary. -/
inductive ArrAccepted.WidthContracts (widths : ArrWidthCtx) :
    {retEnsures : ArrExpr → List ArrProp} → {facts : List ArrProp} →
    {flow : ArrFlow} → {out : Option (List ArrProp)} →
    ArrAccepted retEnsures facts flow out → Prop where
  | ret {retEnsures facts value}
      (hRet : ∀ g ∈ retEnsures value, ArrFactsEntails facts g) :
      WidthContracts widths (@ArrAccepted.ret retEnsures facts value hRet)
  | cont {retEnsures facts} :
      WidthContracts widths (@ArrAccepted.cont retEnsures facts)
  | unreachable {retEnsures facts} (hRef : refuteArrFacts facts = true) :
      WidthContracts widths (@ArrAccepted.unreachable retEnsures facts hRef)
  | bind {retEnsures facts id value next out}
      {hAccepted : ArrAccepted retEnsures
        ((if value.avoidsVar id then [.eq (.var id) value] else []) ++
          filterArrAvoidsVars [id] facts) next out}
      (hFit : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∃ bits, widths.scalarBits id = some bits ∧ value.fitsOn widths st bits)
      (hNext : WidthContracts widths hAccepted) :
      WidthContracts widths
        (@ArrAccepted.bind retEnsures facts id value next out hAccepted)
  | branch {retEnsures facts guard yes no}
      {hDec : guard.isDecidable = true}
      {hYes : ArrAccepted retEnsures (guard :: facts) yes none}
      {hNo : ArrAccepted retEnsures (.not guard :: facts) no none}
      (hYesWidth : WidthContracts widths hYes)
      (hNoWidth : WidthContracts widths hNo) :
      WidthContracts widths
        (@ArrAccepted.branch retEnsures facts guard yes no hDec hYes hNo)
  | ifJoin {retEnsures facts guard yes no next outY outN out}
      {hDec : guard.isDecidable = true}
      {hYes : ArrAccepted retEnsures (guard :: facts) yes outY}
      {hNo : ArrAccepted retEnsures (.not guard :: facts) no outN}
      {hNext : ArrAccepted retEnsures (joinArrFacts facts yes no outY outN) next out}
      (hYesWidth : WidthContracts widths hYes)
      (hNoWidth : WidthContracts widths hNo)
      (hNextWidth : WidthContracts widths hNext) :
      WidthContracts widths
        (@ArrAccepted.ifJoin retEnsures facts guard yes no next outY outN out
          hDec hYes hNo hNext)
  | obligations {retEnsures facts goals next out}
      {hGoals : ∀ g ∈ goals, ArrFactsEntails facts g}
      {hNext : ArrAccepted retEnsures (goals ++ facts) next out}
      (hNextWidth : WidthContracts widths hNext) :
      WidthContracts widths
        (@ArrAccepted.obligations retEnsures facts goals next out hGoals hNext)
  | assert {retEnsures facts goals next out}
      {hGoals : ∀ g ∈ goals, proveArrPoint facts g = true}
      {hNext : ArrAccepted retEnsures (goals ++ facts) next out}
      (hNextWidth : WidthContracts widths hNext) :
      WidthContracts widths
        (@ArrAccepted.assert retEnsures facts goals next out hGoals hNext)
  | arrayInit {retEnsures facts arrId elems next out}
      {hAv : ∀ e ∈ elems, e.avoidsArr arrId = true}
      {hNext : ArrAccepted retEnsures
        (.eq (.arrLen arrId) (.const elems.length) ::
          (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
          filterArrAvoidsArrs [arrId] facts) next out}
      (hFits : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∃ bits, widths.arrayBits arrId = some bits ∧
          ∀ e ∈ elems, e.fitsOn widths st bits)
      (hNextWidth : WidthContracts widths hNext) :
      WidthContracts widths
        (@ArrAccepted.arrayInit retEnsures facts arrId elems next out hAv hNext)
  | arrayRead {retEnsures facts dstId arrId idx next out}
      {hBound : proveArrPoint facts (.lt idx (.arrLen arrId)) = true}
      {hNext : ArrAccepted retEnsures
        ((if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
          filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)) next out}
      (hWidths : ∃ bits, widths.scalarBits dstId = some bits ∧
        widths.arrayBits arrId = some bits)
      (hNextWidth : WidthContracts widths hNext) :
      WidthContracts widths
        (@ArrAccepted.arrayRead retEnsures facts dstId arrId idx next out hBound hNext)
  | arrayWrite {retEnsures facts dst src idx value next out}
      {hNe : dst ≠ src} {hAvIdx : idx.avoidsArr dst = true}
      {hAvVal : value.avoidsArr dst = true}
      {hBound : proveArrPoint facts (.lt idx (.arrLen src)) = true}
      {hNext : ArrAccepted retEnsures
        (.eq (.arrLen dst) (.arrLen src) ::
          .eq (.select (.var dst) idx) value ::
          disjointWriteFacts dst src idx facts ++
          writePreservesForall dst src idx facts ++
          filterArrAvoidsArrs [dst] (.lt idx (.arrLen src) :: facts)) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hFit : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∃ bits, widths.arrayBits dst = some bits ∧ value.fitsOn widths st bits)
      (hNextWidth : WidthContracts widths hNext) :
      WidthContracts widths
        (@ArrAccepted.arrayWrite retEnsures facts dst src idx value next out
          hNe hAvIdx hAvVal hBound hNext)
  | arraySwap {retEnsures facts dst src i j next out}
      {hNe : dst ≠ src} {hAvI : i.avoidsArr dst = true} {hAvJ : j.avoidsArr dst = true}
      {hBoundI : proveArrPoint facts (.lt i (.arrLen src)) = true}
      {hBoundJ : proveArrPoint facts (.lt j (.arrLen src)) = true}
      {hNext : ArrAccepted retEnsures
        (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
          .eq (.select (.var dst) i) (.select (.var src) j) ::
          .eq (.select (.var dst) j) (.select (.var src) i) ::
          disjointSwapFacts dst src i j facts ++
          filterArrAvoidsArrs [dst] (.lt i (.arrLen src) :: .lt j (.arrLen src) :: facts)) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hNextWidth : WidthContracts widths hNext) :
      WidthContracts widths
        (@ArrAccepted.arraySwap retEnsures facts dst src i j next out
          hNe hAvI hAvJ hBoundI hBoundJ hNext)
  | arrayCopy {retEnsures facts dst src next out}
      {hNe : dst ≠ src}
      {hNext : ArrAccepted retEnsures
        (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
          ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
          filterArrAvoidsArrs [dst] facts) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hNextWidth : WidthContracts widths hNext) :
      WidthContracts widths
        (@ArrAccepted.arrayCopy retEnsures facts dst src next out hNe hNext)
  | whileLoop {retEnsures facts guard invs measure body updates arrUpdates next outBody out}
      {hDec : guard.isDecidable = true}
      {hMeasV : ∀ v ∈ body.assignedVars, measure.avoidsVar v = true}
      {hMeasA : ∀ a ∈ body.assignedArrs, measure.avoidsArr a = true}
      {hSafe : ∀ inv ∈ invs, safeLoopSubst updates inv = true}
      {hInit : ∀ inv ∈ invs, ArrFactsEntails facts inv}
      {hBody : ArrAccepted retEnsures
        (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) body outBody}
      {hPres : ∀ outB, outBody = some outB →
        (∀ inv ∈ invs, ArrFactsEntails outB (substLoopProp updates arrUpdates inv)) ∧
        ArrFactsEntails outB (.lt (substLoopExpr updates arrUpdates measure) measure)}
      {hNext : ArrAccepted retEnsures
        (.not guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) next out}
      (hScalarFit : ∀ st, WellTypedArrState widths st →
        (∀ outB, outBody = some outB → ∀ f ∈ outB, f.Holds st) →
        (∃ outB, outBody = some outB) →
        ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ updates → ∀ bits,
          widths.scalarBits id = some bits → e.fitsOn widths st bits)
      (hArrEq : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates → ∀ bits,
        widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
      (hBodyWidth : WidthContracts widths hBody)
      (hNextWidth : WidthContracts widths hNext) :
      WidthContracts widths
        (@ArrAccepted.whileLoop retEnsures facts guard invs measure body updates arrUpdates
          next outBody out hDec hMeasV hMeasA hSafe hInit hBody hPres hNext)
  | forRange {retEnsures facts idx lo hi invs body updates arrUpdates next outBody out}
      {hIdxNotInBody : idx ∉ body.assignedVars}
      {hIdxNotInUpd : idx ∉ updates.map Prod.fst}
      {hLoAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), lo.avoidsVar v = true}
      {hHiAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), hi.avoidsVar v = true}
      {hLoAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, lo.avoidsArr a = true}
      {hHiAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, hi.avoidsArr a = true}
      {hSafeInvs : ∀ inv ∈ invs,
        safeLoopSubst ((idx, .add (.var idx) (.const 1)) :: updates) inv = true}
      {hEntry : ArrFactsEntails facts (.le lo hi)}
      {hInit : ∀ inv ∈ invs,
        ArrFactsEntails (.eq (.var idx) lo :: filterArrAvoidsVars [idx] facts) inv}
      {hBody : ArrAccepted retEnsures
        (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        body outBody}
      {hPres : ∀ outB, outBody = some outB →
        ∀ inv ∈ invs, ArrFactsEntails outB
          (substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv)}
      {hNext : ArrAccepted retEnsures
        (.eq (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        next out}
      (hIdxFit : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∀ bits, widths.scalarBits idx = some bits → lo.fitsOn widths st bits)
      (hScalarFit : ∀ st, WellTypedArrState widths st →
        (∀ outB, outBody = some outB → ∀ f ∈ outB, f.Holds st) →
        (∃ outB, outBody = some outB) →
        ∀ (id : Nat) (e : ArrExpr),
          (id, e) ∈ ((idx, .add (.var idx) (.const 1)) :: updates) → ∀ bits,
          widths.scalarBits id = some bits → e.fitsOn widths st bits)
      (hArrEq : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates → ∀ bits,
        widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
      (hBodyWidth : WidthContracts widths hBody)
      (hNextWidth : WidthContracts widths hNext) :
      WidthContracts widths
        (@ArrAccepted.forRange retEnsures facts idx lo hi invs body updates arrUpdates
          next outBody out hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs
          hHiAvArrs hSafeInvs hEntry hInit hBody hPres hNext)
  | call {retEnsures facts callee scalarArgs arrayArgs resultId outputs pres posts body next out}
      {hCall : ∀ fuel st, (∀ f ∈ facts, f.Holds st) →
        ∃ callSt, ArrFlow.runCallAux fuel st scalarArgs arrayArgs resultId outputs body = some callSt ∧
          (∀ p ∈ posts, p.Holds callSt) ∧
          (∀ f ∈ filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
            (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts),
            f.Holds callSt)}
      {hNext : ArrAccepted retEnsures
        (posts ++ filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
          (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts))
        next out}
      (hScalarFit : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ scalarArgs → ∀ bits,
          widths.scalarBits id = some bits → e.fitsOn widths st bits)
      (hArrayEq : ∀ (id src : Nat), (id, src) ∈ arrayArgs → ∀ bits,
        widths.arrayBits id = some bits → widths.arrayBits src = some bits)
      (hOutputsEq : ∀ (dst src : Nat), (dst, src) ∈ outputs → ∀ bits,
        widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
      (hBodyPres : ∀ (fuel : Nat) (st st' : ArrState) (result : Option Nat),
        (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) =
          some (st', result) → WellTypedArrState widths st')
      (hResultFit : ∀ (fuel : Nat) (st st' : ArrState) (result : Nat),
        (∀ f ∈ facts, f.Holds st) →
        body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) = some (st', some result) →
        ∀ bits, widths.scalarBits resultId = some bits → fitsWidth bits result)
      (hNextWidth : WidthContracts widths hNext) :
      WidthContracts widths
        (@ArrAccepted.call retEnsures facts callee scalarArgs arrayArgs resultId outputs
          pres posts body next out hCall hNext)

/-- Width contracts for every accepted derivation of a flow. -/
def ArrFlow.WidthContracts (widths : ArrWidthCtx) (facts : List ArrProp)
    (flow : ArrFlow) : Prop :=
  ∀ {retEnsures out} (hAccepted : ArrAccepted retEnsures facts flow out),
    ArrAccepted.WidthContracts widths hAccepted


set_option maxHeartbeats 800000 in
/-- Full-flow width preservation: an accepted flow with width contracts,
    a well-typed initial state, and valid entry facts preserves
    well-typedness through every constructor, including loops and calls.
    Loop bodies are lifted over `runArrWhile`/`runArrFor` fuel by
    `runArrWhile_preserves_wellTyped`/`runArrFor_preserves_wellTyped`, and
    calls by the copy-in/body/output lemmas. -/
theorem ArrFlow.runAux_preserves_wellTyped_of_derivation
    {widths : ArrWidthCtx} {retEnsures : ArrExpr → List ArrProp}
    {facts : List ArrProp} {flow : ArrFlow} {out : Option (List ArrProp)}
    (accepted : ArrAccepted retEnsures facts flow out)
    (hContracts : ArrAccepted.WidthContracts widths accepted)
    (fuel : Nat) (st st' : ArrState) (result : Option Nat)
    (hTyped : WellTypedArrState widths st)
    (hValid : ∀ f ∈ facts, f.Holds st)
    (hRun : flow.runAux fuel st = some (st', result)) :
  WellTypedArrState widths st' := by
  induction hContracts generalizing fuel st st' result with
  | @ret facts value hRet =>
      simp only [ArrFlow.runAux] at hRun
      cases hRun
      exact hTyped
  | @cont facts =>
      simp only [ArrFlow.runAux] at hRun
      cases hRun
      exact hTyped
  | @unreachable facts hRef =>
      simp [ArrFlow.runAux] at hRun
  | @bind facts id value next out hAccepted hFit hWidNext ih =>
      obtain ⟨bits, hWidth, hValue⟩ := hFit st hValid hTyped
      have hTypedStep : WellTypedArrState widths
          (updateEnv st.1 id (value.eval st), st.2) := by
        constructor
        · intro key width hKeyWidth
          by_cases hKey : key = id
          · subst key
            rw [hWidth] at hKeyWidth
            cases hKeyWidth
            simpa [ArrExpr.fitsOn, updateEnv] using hValue
          · simpa [ArrState.setScalar, updateEnv, hKey] using hTyped.1 key width hKeyWidth
        · intro key width idx hArrayWidth hBound
          exact hTyped.2 key width idx hArrayWidth hBound
      have hValidNext : ∀ f ∈
          (if value.avoidsVar id then [.eq (.var id) value] else []) ++
            filterArrAvoidsVars [id] facts,
          f.Holds (updateEnv st.1 id (value.eval st), st.2) := by
        intro f hf
        rcases List.mem_append.mp hf with hEq | hFr
        · by_cases hAv : value.avoidsVar id = true
          · simp [hAv] at hEq
            subst f
            simp only [ArrProp.Holds, ArrExpr.eval, updateEnv, ↓reduceIte]
            exact (ArrTerm.eval_congr_var.eval_congr_var_expr hAv
              (fun k hk => by simp [updateEnv, hk])).symm
          · simp [hAv] at hEq
        · exact filterArrAvoidsVars_holds hValid
            (fun k hk => by
              have hNe : k ≠ id := by simpa using hk
              simp only [updateEnv]
              split <;> first | contradiction | rfl) f hFr
      have hRunNext : next.runAux fuel
          (updateEnv st.1 id (value.eval st), st.2) = some (st', result) := by
        simpa [ArrFlow.runAux] using hRun
      exact ih fuel (updateEnv st.1 id (value.eval st), st.2) st' result
        hTypedStep hValidNext hRunNext
  | @branch facts guard yes no hDec hYes hNo hWidYes hWidNo ihYes ihNo =>
      simp only [ArrFlow.runAux] at hRun
      by_cases hGuard : guard.evalBool st = true
      · simp only [hGuard, ↓reduceIte] at hRun
        have hGuardValid : guard.Holds st :=
          (ArrProp.evalBool_eq_true_iff guard st hDec).mp hGuard
        exact ihYes fuel st st' result hTyped
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hf
            · exact hGuardValid
            · exact hValid f hf)
          hRun
      · simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hRun
        have hGuardValid : (ArrProp.not guard).Holds st := by
          intro h
          exact hGuard ((ArrProp.evalBool_eq_true_iff guard st hDec).mpr h)
        exact ihNo fuel st st' result hTyped
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hf
            · exact hGuardValid
            · exact hValid f hf)
          hRun
  | @ifJoin facts guard yes no next outY outN out hDec hYes hNo hNext hWidYes hWidNo hWidNext ihYes ihNo ihNext =>
      simp only [ArrFlow.runAux] at hRun
      by_cases hGuard : guard.evalBool st = true
      · simp only [hGuard, ↓reduceIte] at hRun
        have hGuardValid : guard.Holds st :=
          (ArrProp.evalBool_eq_true_iff guard st hDec).mp hGuard
        have hValidYes : ∀ f ∈ guard :: facts, f.Holds st := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hGuardValid
          · exact hValid f hf
        cases hRunYes : yes.runAux fuel st with
        | none => simp [hRunYes] at hRun
        | some p =>
          rcases p with ⟨stY, retY⟩
          cases retY with
          | some rY =>
            have hRunYes' : yes.runAux fuel st = some (stY, some rY) := hRunYes
            have hEq : (stY, some rY) = (st', result) := by
              simpa [hRunYes] using hRun
            have hState : stY = st' := congrArg Prod.fst hEq
            subst stY
            exact ihYes fuel st st' (some rY) hTyped hValidYes
              hRunYes'
          | none =>
            have hBranchTyped : WellTypedArrState widths stY :=
              ihYes fuel st stY none hTyped hValidYes hRunYes
            obtain ⟨factsY, hOutY, hFactsY⟩ :=
              hYes.safe_and_cont fuel st hValidYes |>.2 stY hRunYes
            obtain ⟨hVarsY, hArrsY⟩ :=
              ArrFlow.runAux_preserves_unassigned fuel st stY none yes hRunYes
            have hValidNext : ∀ f ∈ joinArrFacts facts yes no outY outN, f.Holds stY :=
              joinArrFacts_holds_yes hOutY hValid hFactsY hVarsY hArrsY
            have hRunNext : next.runAux fuel stY = some (st', result) := by
              simpa [hRunYes] using hRun
            exact ihNext fuel stY st' result hBranchTyped hValidNext hRunNext

      · simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hRun
        have hGuardValid : (ArrProp.not guard).Holds st := by
          intro h
          exact hGuard ((ArrProp.evalBool_eq_true_iff guard st hDec).mpr h)
        have hValidNo : ∀ f ∈ ArrProp.not guard :: facts, f.Holds st := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hGuardValid
          · exact hValid f hf
        cases hRunNo : no.runAux fuel st with
        | none => simp [hRunNo] at hRun
        | some p =>
          rcases p with ⟨stN, retN⟩
          cases retN with
          | some rN =>
            have hRunNo' : no.runAux fuel st = some (stN, some rN) := hRunNo
            have hEq : (stN, some rN) = (st', result) := by
              simpa [hRunNo] using hRun
            have hState : stN = st' := congrArg Prod.fst hEq
            subst stN
            exact ihNo fuel st st' (some rN) hTyped hValidNo
              hRunNo'
          | none =>
            have hBranchTyped : WellTypedArrState widths stN :=
              ihNo fuel st stN none hTyped hValidNo hRunNo
            obtain ⟨factsN, hOutN, hFactsN⟩ :=
              hNo.safe_and_cont fuel st hValidNo |>.2 stN hRunNo
            obtain ⟨hVarsN, hArrsN⟩ :=
              ArrFlow.runAux_preserves_unassigned fuel st stN none no hRunNo
            have hValidNext : ∀ f ∈ joinArrFacts facts yes no outY outN, f.Holds stN :=
              joinArrFacts_holds_no hOutN hValid hFactsN hVarsN hArrsN
            have hRunNext : next.runAux fuel stN = some (st', result) := by
              simpa [hRunNo] using hRun
            exact ihNext fuel stN st' result hBranchTyped hValidNext hRunNext

  | @obligations facts goals next out hGoals hNext hWidNext ih =>
      have hValidNext : ∀ f ∈ goals ++ facts, f.Holds st := by
        intro f hf
        rcases List.mem_append.mp hf with hG | hF
        · exact hGoals f hG st hValid
        · exact hValid f hF
      have hRunNext : next.runAux fuel st = some (st', result) := by
        simpa [ArrFlow.runAux] using hRun
      exact ih fuel st st' result hTyped hValidNext hRunNext
  | @assert facts goals next out hGoals hNext hWidNext ih =>
      have hValidNext : ∀ f ∈ goals ++ facts, f.Holds st := by
        intro f hf
        rcases List.mem_append.mp hf with hG | hF
        · exact proveArrPoint_sound facts f st (hGoals f hG) hValid
        · exact hValid f hF
      have hRunNext : next.runAux fuel st = some (st', result) := by
        simpa [ArrFlow.runAux] using hRun
      exact ih fuel st st' result hTyped hValidNext hRunNext
  | @arrayInit facts arrId elems next out hAv hNext hFits hWidNext ih =>
      obtain ⟨bits, hWidth, hFits⟩ := hFits st hValid hTyped
      have hTypedStep := arrayInit_runAux_preserves_wellTyped widths st arrId bits elems
        hTyped hWidth (by
          intro value hValue
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hValue
          exact hFits e he)
      let vals := elems.map (·.eval st)
      let av : ArrVal := { len := vals.length, data := fun k => vals[k]?.getD 0 }
      let stInit := (st.1, updateArrEnv st.2 arrId av)
      have hValidNext : ∀ f ∈
          (.eq (.arrLen arrId) (.const elems.length) ::
            (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
            filterArrAvoidsArrs [arrId] facts), f.Holds stInit := by
        intro f hf
        rcases List.mem_cons.mp hf with hLen | hTail
        · subst f
          simp [ArrProp.Holds, ArrExpr.eval, stInit, updateArrEnv, av, vals]
        · rcases List.mem_append.mp hTail with hElem | hFrame
          · obtain ⟨⟨e, i⟩, hMem, rfl⟩ := List.mem_map.mp hElem
            obtain ⟨hMemE, hGetE⟩ := zipIdx_mem hMem
            have hAvE := hAv e hMemE
            simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, stInit, updateArrEnv,
              ↓reduceIte]
            have hEq : vals[i]? = some (e.eval st) := by
              simp [vals, List.getElem?_map, hGetE]
            have hData : av.data i = e.eval st := by
              show vals[i]?.getD 0 = e.eval st
              rw [hEq]
              rfl
            rw [hData]
            exact (ArrTerm.eval_congr_arr.eval_congr_arr_expr hAvE
              (fun a ha => by simp [updateArrEnv, ha])).symm
          · exact filterArrAvoidsArrs_holds hValid
              (fun a ha => by
                have hNe : a ≠ arrId := fun h => ha (by simp [h])
                simp [updateArrEnv, hNe]) f hFrame
      have hRunNext : next.runAux fuel stInit = some (st', result) := by
        simpa [ArrFlow.runAux, stInit, av, vals] using hRun
      exact ih fuel stInit st' result hTypedStep hValidNext hRunNext
  | @arrayRead facts dstId arrId idx next out hBound hNext hWidths hWidNext ih =>
      obtain ⟨bits, hDstWidth, hSrcWidth⟩ := hWidths
      have hLt : idx.eval st < (st.2 arrId).len :=
        proveArrPoint_sound facts (.lt idx (.arrLen arrId)) st hBound hValid
      have hTypedStep :=
        arrayRead_preserves_wellTyped widths st dstId arrId (idx.eval st) bits
          hTyped hDstWidth hSrcWidth hLt
      let stRead := (updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)), st.2)
      have hValidNext : ∀ f ∈
          ((if idx.avoidsVar dstId then
              [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
            filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)),
          f.Holds stRead := by
        intro f hf
        rcases List.mem_append.mp hf with hEq | hRest
        · by_cases hAv : idx.avoidsVar dstId = true
          · simp [hAv] at hEq
            subst f
            have hIdx : idx.eval stRead = idx.eval st :=
              ArrTerm.eval_congr_var.eval_congr_var_expr hAv
                (fun k hk => by simp [updateEnv, hk])
            simp [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, stRead, updateEnv, hIdx]
          · simp [hAv] at hEq
        · exact filterArrAvoidsVars_holds
            (fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hF
              · exact hLt
              · exact hValid g hF)
            (fun k hk => by
              have hNe : k ≠ dstId := by simpa using hk
              simp [updateEnv, hNe]) f hRest
      have hRunNext : next.runAux fuel stRead = some (st', result) := by
        simpa [ArrFlow.runAux, hLt, stRead] using hRun
      exact ih fuel stRead st' result hTypedStep hValidNext hRunNext
  | @arrayWrite facts dst src idx value next out hNe hAvIdx hAvVal hBound hNext hWidths hFit hWidNext ih =>
      obtain ⟨bits, hDstWidth, hSrcWidth⟩ := hWidths
      obtain ⟨fitBits, hFitWidth, hValue⟩ := hFit st hValid hTyped
      have hBitsEq : fitBits = bits :=
        Option.some.inj (hFitWidth.symm.trans hDstWidth)
      subst fitBits
      have hLt : idx.eval st < (st.2 src).len :=
        proveArrPoint_sound facts (.lt idx (.arrLen src)) st hBound hValid
      have hTypedStep := arrayWrite_preserves_wellTyped widths st dst src
        (idx.eval st) (value.eval st) bits hTyped hDstWidth hSrcWidth hLt hValue
      let stWrite :=
        (st.1, updateArrEnv st.2 dst ((st.2 src).write (idx.eval st) (value.eval st)))
      have hValidNext := arrayWrite_facts_holds hNe hAvIdx hAvVal hLt hValid
      have hRunNext : next.runAux fuel stWrite = some (st', result) := by
        simpa [ArrFlow.runAux, hLt, stWrite] using hRun
      exact ih fuel stWrite st' result hTypedStep hValidNext hRunNext
  | @arraySwap facts dst src i j next out hNe hAvI hAvJ hBoundI hBoundJ hNext hWidths hWidNext ih =>
      obtain ⟨bits, hDstWidth, hSrcWidth⟩ := hWidths
      have hLtI : i.eval st < (st.2 src).len :=
        proveArrPoint_sound facts (.lt i (.arrLen src)) st hBoundI hValid
      have hLtJ : j.eval st < (st.2 src).len :=
        proveArrPoint_sound facts (.lt j (.arrLen src)) st hBoundJ hValid
      have hTypedStep := arraySwap_preserves_wellTyped widths st dst src
        (i.eval st) (j.eval st) bits hTyped hDstWidth hSrcWidth hLtI hLtJ
      let stSwap :=
        (st.1, updateArrEnv st.2 dst ((st.2 src).swap (i.eval st) (j.eval st)))
      have hValidNext := arraySwap_facts_holds hNe hAvI hAvJ hLtI hLtJ hValid
      have hRunNext : next.runAux fuel stSwap = some (st', result) := by
        simpa [ArrFlow.runAux, hLtI, hLtJ, stSwap] using hRun
      exact ih fuel stSwap st' result hTypedStep hValidNext hRunNext
  | @arrayCopy facts dst src next out hNe hNext hWidths hWidNext ih =>
      obtain ⟨bits, hDstWidth, hSrcWidth⟩ := hWidths
      have hTypedStep := arrayCopy_preserves_wellTyped widths st dst src bits
        hTyped hDstWidth hSrcWidth
      let aenv' := updateArrEnv st.2 dst (st.2 src)
      let stCopy := (st.1, aenv')
      have hEqDst : aenv' dst = aenv' src := by
        simp [aenv', updateArrEnv, hNe.symm]
      have hOther : ∀ k, k ∉ [dst] → st.2 k = aenv' k := by
        intro k hk
        have hNe' : k ≠ dst := fun h => hk (by simp [h])
        simp [aenv', updateArrEnv, hNe']
      have hValidNext : ∀ f ∈
          (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
            ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
            filterArrAvoidsArrs [dst] facts), f.Holds stCopy := by
        intro f hf
        rcases List.mem_cons.mp hf with hPerm | hTail
        · subst f
          simp only [ArrProp.Holds, stCopy, aenv', updateArrEnv, ↓reduceIte, hNe.symm]
          exact Array.Perm.refl _
        · rcases List.mem_cons.mp hTail with hLen | hTail'
          · subst f
            simp [ArrProp.Holds, ArrExpr.eval, stCopy, aenv', updateArrEnv, hNe.symm]
          · rcases List.mem_append.mp hTail' with hSub | hFr
            · obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hSub
              have hOrigH := filterArrAvoidsArrs_holds (arrs := [dst])
                (env := st.1) (ae1 := st.2) (ae2 := aenv') hValid hOther orig hOrig
              exact (substArrId_holds src dst orig stCopy hEqDst).mpr hOrigH
            · exact filterArrAvoidsArrs_holds (arrs := [dst])
                (env := st.1) (ae1 := st.2) (ae2 := aenv') hValid hOther f hFr
      have hRunNext : next.runAux fuel stCopy = some (st', result) := by
        simpa [ArrFlow.runAux, stCopy, aenv'] using hRun
      exact ih fuel stCopy st' result hTypedStep hValidNext hRunNext
  | @call facts callee scalarArgs arrayArgs resultId outputs pres posts body next out
      hCall hNext hScalarFit hArrayEq hOutputsEq hBodyPres hResultFit hWidNext ihNext =>
    obtain ⟨callSt, hCallRun, hPost, hFrame⟩ := hCall fuel st hValid
    rw [ArrFlow.runAux_call, hCallRun] at hRun
    have hNextValid : ∀ f ∈ posts ++
        filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
          (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts),
        f.Holds callSt := by
      intro f hf
      rcases List.mem_append.mp hf with hPostMem | hFrameMem
      · exact hPost f hPostMem
      · exact hFrame f hFrameMem
    have hCallTyped : WellTypedArrState widths callSt := by
      cases hBodyRun : body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) with
      | none => simp [ArrFlow.runCallAux, hBodyRun] at hCallRun
      | some p =>
        rcases p with ⟨calleeSt, r⟩
        cases r with
        | none =>
          have h2 : ArrFlow.runCallAux fuel st scalarArgs arrayArgs resultId outputs body =
              some st := by
            simp [ArrFlow.runCallAux, hBodyRun]
          rw [h2] at hCallRun
          have hEq : callSt = st := (Option.some.inj hCallRun).symm
          rw [hEq]
          exact hTyped
        | some result =>
          have hCalleeTyped : WellTypedArrState widths calleeSt :=
            hBodyPres fuel st calleeSt (some result) hValid hTyped hBodyRun
          have h2 : ArrFlow.runCallAux fuel st scalarArgs arrayArgs resultId outputs body =
              some (arrCallOutputState resultId outputs result st calleeSt) := by
            simp [ArrFlow.runCallAux, hBodyRun]
          rw [h2] at hCallRun
          have hEq : callSt =
              arrCallOutputState resultId outputs result st calleeSt :=
            (Option.some.inj hCallRun).symm
          rw [hEq]
          exact arrCallOutputState_preserves_wellTyped widths resultId outputs result
            st calleeSt hCalleeTyped
            (hResultFit fuel st calleeSt result hValid hBodyRun) hOutputsEq
    exact ihNext fuel callSt st' result hCallTyped hNextValid hRun
  | @whileLoop facts guard invs measure body updates arrUpdates next outBody out
      hDec hMeasV hMeasA hSafe hInit hBody hPres hNext hScalarFit hArrEq
      hWidBody hWidNext ihBody ihNext =>
    have hBodyPres : ∀ (fuel : Nat) (st st' : ArrState) (r : Option Nat),
        (∀ f ∈ (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)),
          f.Holds st) →
        WellTypedArrState widths st →
        body.runAux fuel st = some (st', r) → WellTypedArrState widths st' :=
      fun fuel s s' r hv ht hr => ihBody fuel s s' r ht hv hr
    have hBodySafe : ∀ (fuel : Nat) (st : ArrState),
        (∀ f ∈ (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)),
          f.Holds st) →
        body.runAux fuel st ≠ none ∧
        (∀ st', body.runAux fuel st = some (st', none) →
          ∃ outFacts, outBody = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st') :=
      fun fuel s hv => hBody.safe_and_cont fuel s hv
    have hLoopTyped : ∀ (stEnd : ArrState) (r : Option Nat),
        runArrWhile guard (body.runAux fuel) updates arrUpdates
          (measure.eval st + 1) st = some (stEnd, r) →
        WellTypedArrState widths stEnd :=
      fun stEnd r hR => runArrWhile_preserves_wellTyped hDec hMeasV hMeasA hSafe hInit
        hPres hBodyPres hBodySafe hScalarFit hArrEq fuel st stEnd r hTyped hValid hR
    simp only [ArrFlow.runAux] at hRun
    cases hLoopRun : runArrWhile guard (body.runAux fuel) updates arrUpdates
        (measure.eval st + 1) st with
    | none => simp [hLoopRun] at hRun
    | some p =>
      rcases p with ⟨stEnd, rEnd⟩
      cases rEnd with
      | some v =>
        have hT : WellTypedArrState widths stEnd :=
          hLoopTyped stEnd (some v) hLoopRun
        have hEq : (stEnd, some v) = (st', result) := by
          simpa [hLoopRun] using hRun
        obtain ⟨rfl, -⟩ := Prod.mk.inj hEq
        exact hT
      | none =>
        have hT : WellTypedArrState widths stEnd :=
          hLoopTyped stEnd none hLoopRun
        have hExit := (whileLoop_safe_and_cont (fuel := fuel) (st := st)
          hDec hMeasV hMeasA hSafe hInit hPres hBodySafe
          (fun fuel s hv => hNext.safe_and_cont fuel s hv) hValid).2.2 stEnd hLoopRun
        have hNextValid : ∀ f ∈ .not guard :: invs ++
            filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts),
            f.Holds stEnd := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact hExit.1
          · rcases List.mem_append.mp hf1 with hI | hF
            · exact hExit.2.1 f hI
            · exact hExit.2.2 f hF
        have hRunNext : next.runAux fuel stEnd = some (st', result) := by
          simpa [hLoopRun] using hRun
        exact ihNext fuel stEnd st' result hT hNextValid hRunNext
  | @forRange facts idx lo hi invs body updates arrUpdates next outBody out
      hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs hHiAvArrs hSafeInvs
      hEntry hInit hBody hPres hNext hIdxFit hScalarFit hArrEq
      hWidBody hWidNext ihBody ihNext =>
    have hBodyPres : ∀ (fuel : Nat) (st st' : ArrState) (r : Option Nat),
        (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)),
          f.Holds st) →
        WellTypedArrState widths st →
        body.runAux fuel st = some (st', r) → WellTypedArrState widths st' :=
      fun fuel s s' r hv ht hr => ihBody fuel s s' r ht hv hr
    have hBodySafe : ∀ (fuel : Nat) (st : ArrState),
        (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)),
          f.Holds st) →
        body.runAux fuel st ≠ none ∧
        (∀ st', body.runAux fuel st = some (st', none) →
          ∃ outFacts, outBody = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st') :=
      fun fuel s hv => hBody.safe_and_cont fuel s hv
    have hForTyped : ∀ (stEnd : ArrState) (r : Option Nat),
        runArrFor idx (body.runAux fuel) updates arrUpdates (hi.eval st - lo.eval st)
          (updateEnv st.1 idx (lo.eval st), st.2) = some (stEnd, r) →
        WellTypedArrState widths stEnd :=
      fun stEnd r hR => runArrFor_preserves_wellTyped hIdxNotInBody hIdxNotInUpd
        hLoAvVars hHiAvVars hLoAvArrs hHiAvArrs hSafeInvs hEntry hInit hPres
        hBodyPres hBodySafe hIdxFit hScalarFit hArrEq
        fuel st stEnd r hTyped hValid hR
    simp only [ArrFlow.runAux] at hRun
    cases hForRun : runArrFor idx (body.runAux fuel) updates arrUpdates
        (hi.eval st - lo.eval st) (updateEnv st.1 idx (lo.eval st), st.2) with
    | none => simp [hForRun] at hRun
    | some p =>
      rcases p with ⟨stEnd, rEnd⟩
      cases rEnd with
      | some v =>
        have hT : WellTypedArrState widths stEnd :=
          hForTyped stEnd (some v) hForRun
        have hEq : (stEnd, some v) = (st', result) := by
          simpa [hForRun] using hRun
        obtain ⟨rfl, -⟩ := Prod.mk.inj hEq
        exact hT
      | none =>
        have hT : WellTypedArrState widths stEnd :=
          hForTyped stEnd none hForRun
        have hExit := (forRange_safe_and_cont (fuel := fuel) (st := st)
          hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs hHiAvArrs
          hSafeInvs hEntry hInit hPres hBodySafe
          (fun fuel s hv => hNext.safe_and_cont fuel s hv) hValid).2.2 stEnd hForRun
        have hNextValid : ∀ f ∈ .eq (.var idx) hi :: invs ++
            filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts),
            f.Holds stEnd := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf1
          · simp only [ArrProp.Holds, ArrExpr.eval]
            rw [hExit.1, hExit.2.1]
          · rcases List.mem_append.mp hf1 with hI | hF
            · exact hExit.2.2.1 f hI
            · exact hExit.2.2.2 f hF
        have hRunNext : next.runAux fuel stEnd = some (st', result) := by
          simpa [hForRun] using hRun
        exact ihNext fuel stEnd st' result hT hNextValid hRunNext

theorem ArrFlow.runAux_preserves_wellTyped
    {widths : ArrWidthCtx} {retEnsures : ArrExpr → List ArrProp}
    {facts : List ArrProp} {flow : ArrFlow} {out : Option (List ArrProp)}
    (accepted : ArrAccepted retEnsures facts flow out)
    (hContracts : ArrFlow.WidthContracts widths facts flow)
    (fuel : Nat) (st st' : ArrState) (result : Option Nat)
    (hTyped : WellTypedArrState widths st)
    (hValid : ∀ f ∈ facts, f.Holds st)
    (hRun : flow.runAux fuel st = some (st', result)) :
  WellTypedArrState widths st' :=
  ArrFlow.runAux_preserves_wellTyped_of_derivation accepted (hContracts accepted)
    fuel st st' result hTyped hValid hRun

/-- Metadata-level width evidence indexed by an `ArrAccepted` derivation.
    Each fit condition is discharged either by an explicit fit proposition
    present in the node's facts (the parser's `.obligations` goals) or by a
    variable copy whose source has the same width (so a well-typed state
    gives the fit). Array transfers demand equal source/destination widths.
    Call nodes additionally carry the semantic callee-body preservation and
    result-fit premises. -/
theorem ArrAccepted.WidthContracts.of_metadata {widths : ArrWidthCtx}
    {retEnsures : ArrExpr → List ArrProp} {facts : List ArrProp} {flow : ArrFlow}
    {out : Option (List ArrProp)} {h : ArrAccepted retEnsures facts flow out}
    (hMeta : ArrAccepted.WidthMetadata widths h) :
    ArrAccepted.WidthContracts widths h := by
  induction hMeta with
  | ret hRet => exact .ret hRet
  | cont => exact .cont
  | unreachable hRef => exact .unreachable hRef
  | bind hMeta _hNextMeta ih =>
    obtain ⟨bits, hWidth, hOr⟩ := hMeta
    refine .bind (fun st hv ht => ⟨bits, hWidth, ?_⟩) ih
    rcases hOr with hLt | ⟨src, rfl, hSrcWidth⟩
    · exact hv _ hLt
    · exact ht.1 src bits hSrcWidth
  | @branch facts guard yes no hDec hYes hNo hYesMeta hNoMeta ihY ihN =>
    exact .branch (hDec := hDec) ihY ihN
  | @ifJoin facts guard yes no next outY outN out hDec hYes hNo hNext hYesMeta hNoMeta
      hNextMeta ihY ihN ihNext =>
    exact .ifJoin (hDec := hDec) ihY ihN ihNext
  | @obligations facts goals next out hGoals hNext hNextMeta ih =>
    exact .obligations (hGoals := hGoals) ih
  | @assert facts goals next out hGoals hNext hNextMeta ih =>
    exact .assert (hGoals := hGoals) ih
  | @arrayInit facts arrId elems next out hAv hNext hMeta _hNextMeta ih =>
    obtain ⟨bits, hWidth, hAll⟩ := hMeta
    refine .arrayInit (hAv := hAv) (fun st hv ht => ⟨bits, hWidth, fun e he => ?_⟩) ih
    rcases hAll e he with hLt | ⟨src, rfl, hSrcWidth⟩
    · exact hv _ hLt
    · exact ht.1 src bits hSrcWidth
  | @arrayRead facts dstId arrId idx next out hBound hNext hWidths _hNextMeta ih =>
    exact .arrayRead (hBound := hBound) hWidths ih
  | @arrayWrite facts dst src idx value next out hNe hAvIdx hAvVal hBound hNext
      hWidths hMeta _hNextMeta ih =>
    obtain ⟨bits, hWidth, hOr⟩ := hMeta
    refine .arrayWrite (hNe := hNe) (hAvIdx := hAvIdx) (hAvVal := hAvVal)
      (hBound := hBound) hWidths (fun st hv ht => ⟨bits, hWidth, ?_⟩) ih
    rcases hOr with hLt | ⟨src, rfl, hSrcWidth⟩
    · exact hv _ hLt
    · exact ht.1 src bits hSrcWidth
  | @arraySwap facts dst src i j next out hNe hAvI hAvJ hBoundI hBoundJ hNext
      hWidths _hNextMeta ih =>
    exact .arraySwap (hNe := hNe) (hAvI := hAvI) (hAvJ := hAvJ)
      (hBoundI := hBoundI) (hBoundJ := hBoundJ) hWidths ih
  | @arrayCopy facts dst src next out hNe hNext hWidths _hNextMeta ih =>
    exact .arrayCopy (hNe := hNe) hWidths ih
  | @whileLoop facts guard invs measure body updates arrUpdates next outBody out
      hDec hMeasV hMeasA hSafe hInit hBody hPres hNext hScalarMeta hArrEq hBodyMeta
      hNextMeta ihBody ihNext =>
    refine .whileLoop (hDec := hDec) (hMeasV := hMeasV) (hMeasA := hMeasA)
      (hSafe := hSafe) (hInit := hInit) (hBody := hBody) (hPres := hPres)
      (hNext := hNext) (fun st ht hout hex id e hMem bits hWidth => ?_) hArrEq ihBody ihNext
    rcases hScalarMeta id e hMem bits hWidth with ⟨src, rfl, hSrcW⟩ | hForall
    · exact ht.1 src bits hSrcW
    · obtain ⟨outB, hOB⟩ := hex
      exact hout outB hOB _ (hForall outB hOB)
  | @forRange facts idx lo hi invs body updates arrUpdates next outBody out
      hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs hHiAvArrs hSafeInvs
      hEntry hInit hBody hPres hNext hIdxMeta hScalarMeta hArrEq hBodyMeta
      hNextMeta ihBody ihNext =>
    refine .forRange (hIdxNotInBody := hIdxNotInBody) (hIdxNotInUpd := hIdxNotInUpd)
      (hLoAvVars := hLoAvVars) (hHiAvVars := hHiAvVars) (hLoAvArrs := hLoAvArrs)
      (hHiAvArrs := hHiAvArrs) (hSafeInvs := hSafeInvs) (hEntry := hEntry)
      (hInit := hInit) (hBody := hBody) (hPres := hPres) (hNext := hNext)
      (fun st hv ht bits hWidth => ?_)
      (fun st ht hout hex id e hMem bits hWidth => ?_) hArrEq ihBody ihNext
    · rcases hIdxMeta bits hWidth with hLt | ⟨src, rfl, hSrcWidth⟩
      · exact hv _ hLt
      · exact ht.1 src bits hSrcWidth
    · rcases hScalarMeta id e hMem bits hWidth with ⟨src, rfl, hSrcW⟩ | hForall
      · exact ht.1 src bits hSrcW
      · obtain ⟨outB, hOB⟩ := hex
        exact hout outB hOB _ (hForall outB hOB)
  | @call facts callee scalarArgs arrayArgs resultId outputs pres posts body next out hCall hNext hScalarMeta hArrayEq hOutputsEq hBodyPres hResultFit hNextMeta ih =>
    refine .call (hCall := hCall) (hNext := hNext) (fun st hv ht id e hMem bits hWidth => ?_) hArrayEq hOutputsEq
      hBodyPres hResultFit ih
    rcases hScalarMeta id e hMem bits hWidth with hLt | ⟨src, rfl, hSrcWidth⟩
    · exact hv _ hLt
    · exact ht.1 src bits hSrcWidth

/-- Decidable fit check for one scalar destination: either the exact fit
    proposition is in the threaded facts, or the value is a variable copy
    whose source width equals the destination width. -/
def copyFitOK (widths : ArrWidthCtx) (bits : Nat) (e : ArrExpr) : Bool :=
  match e with
  | .var src => widths.scalarBits src == some bits
  | _ => false

theorem copyFitOK_sound {widths : ArrWidthCtx} {bits : Nat} {e : ArrExpr}
    (h : copyFitOK widths bits e = true) :
    ∃ src, e = .var src ∧ widths.scalarBits src = some bits := by
  cases e with
  | var src =>
    refine ⟨src, rfl, ?_⟩
    simpa [copyFitOK, beq_iff_eq] using h
  | const _ | arrLen _ | select _ _ | add _ _ | sub _ _ | mulConst _ _ | min _ _ | max _ _
    => simp [copyFitOK] at h

def scalarFitOK (widths : ArrWidthCtx) (facts : List ArrProp) (id : Nat)
    (e : ArrExpr) : Bool :=
  match widths.scalarBits id with
  | none => false
  | some bits => decide (ArrProp.lt e (.const (2 ^ bits)) ∈ facts) ||
      copyFitOK widths bits e

theorem scalarFitOK_sound {widths : ArrWidthCtx} {facts : List ArrProp} {id : Nat}
    {e : ArrExpr} (h : scalarFitOK widths facts id e = true) :
    ∃ bits, widths.scalarBits id = some bits ∧
      (ArrProp.lt e (.const (2 ^ bits)) ∈ facts ∨
        ∃ src, e = .var src ∧ widths.scalarBits src = some bits) := by
  cases hBits : widths.scalarBits id with
  | none => simp [scalarFitOK, hBits] at h
  | some bits =>
    refine ⟨bits, rfl, ?_⟩
    simp only [scalarFitOK, hBits, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (copyFitOK_sound h)

def listScalarFitOK (widths : ArrWidthCtx) (facts : List ArrProp)
    (args : List (Nat × ArrExpr)) : Bool :=
  args.all fun (id, e) =>
    match widths.scalarBits id with
    | none => true
    | some bits => decide (ArrProp.lt e (.const (2 ^ bits)) ∈ facts) ||
        copyFitOK widths bits e

theorem listScalarFitOK_sound {widths : ArrWidthCtx} {facts : List ArrProp}
    {args : List (Nat × ArrExpr)} (h : listScalarFitOK widths facts args = true) :
    ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ args → ∀ bits,
      widths.scalarBits id = some bits →
      (ArrProp.lt e (.const (2 ^ bits)) ∈ facts ∨
        ∃ src, e = .var src ∧ widths.scalarBits src = some bits) := by
  intro id e hMem bits hWidth
  have hEntry := List.all_eq_true.mp h (id, e) hMem
  simp only [hWidth, Bool.or_eq_true, decide_eq_true_eq] at hEntry
  rcases hEntry with hLt | hCopy
  · exact Or.inl hLt
  · exact Or.inr (copyFitOK_sound hCopy)

def arrayInitFitOK (widths : ArrWidthCtx) (facts : List ArrProp) (arrId : Nat)
    (elems : List ArrExpr) : Bool :=
  match widths.arrayBits arrId with
  | none => false
  | some bits => elems.all fun e =>
      decide (ArrProp.lt e (.const (2 ^ bits)) ∈ facts) || copyFitOK widths bits e

theorem arrayInitFitOK_sound {widths : ArrWidthCtx} {facts : List ArrProp}
    {arrId : Nat} {elems : List ArrExpr}
    (h : arrayInitFitOK widths facts arrId elems = true) :
    ∃ bits, widths.arrayBits arrId = some bits ∧ ∀ e ∈ elems,
      (ArrProp.lt e (.const (2 ^ bits)) ∈ facts ∨
        ∃ src, e = .var src ∧ widths.scalarBits src = some bits) := by
  cases hBits : widths.arrayBits arrId with
  | none => simp [arrayInitFitOK, hBits] at h
  | some bits =>
    refine ⟨bits, rfl, fun e he => ?_⟩
    simp only [arrayInitFitOK, hBits] at h
    have hEntry := List.all_eq_true.mp h e he
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hEntry
    rcases hEntry with hLt | hCopy
    · exact Or.inl hLt
    · exact Or.inr (copyFitOK_sound hCopy)

def arrayWriteFitOK (widths : ArrWidthCtx) (facts : List ArrProp) (dst : Nat)
    (value : ArrExpr) : Bool :=
  match widths.arrayBits dst with
  | none => false
  | some bits => decide (ArrProp.lt value (.const (2 ^ bits)) ∈ facts) ||
      copyFitOK widths bits value

theorem arrayWriteFitOK_sound {widths : ArrWidthCtx} {facts : List ArrProp} {dst : Nat}
    {value : ArrExpr} (h : arrayWriteFitOK widths facts dst value = true) :
    ∃ bits, widths.arrayBits dst = some bits ∧
      (ArrProp.lt value (.const (2 ^ bits)) ∈ facts ∨
        ∃ src, value = .var src ∧ widths.scalarBits src = some bits) := by
  cases hBits : widths.arrayBits dst with
  | none => simp [arrayWriteFitOK, hBits] at h
  | some bits =>
    refine ⟨bits, rfl, ?_⟩
    simp only [arrayWriteFitOK, hBits, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hLt | hCopy
    · exact Or.inl hLt
    · exact Or.inr (copyFitOK_sound hCopy)

def arrayEqOK (widths : ArrWidthCtx) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun (dst, src) => widths.arrayBits dst == widths.arrayBits src

theorem arrayEqOK_sound {widths : ArrWidthCtx} {pairs : List (Nat × Nat)}
    (h : arrayEqOK widths pairs = true) :
    ∀ (dst src : Nat), (dst, src) ∈ pairs → ∀ bits,
      widths.arrayBits dst = some bits → widths.arrayBits src = some bits := by
  intro dst src hMem bits hWidth
  have hEntry := List.all_eq_true.mp h (dst, src) hMem
  simp only [beq_iff_eq] at hEntry
  rw [← hEntry]
  exact hWidth

def arrayWidthsOK (widths : ArrWidthCtx) (dst src : Nat) : Bool :=
  match widths.arrayBits dst, widths.arrayBits src with
  | some b1, some b2 => b1 == b2
  | _, _ => false

theorem arrayWidthsOK_sound {widths : ArrWidthCtx} {dst src : Nat}
    (h : arrayWidthsOK widths dst src = true) :
    ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits := by
  cases hDst : widths.arrayBits dst with
  | none => simp [arrayWidthsOK, hDst] at h
  | some b1 =>
    cases hSrc : widths.arrayBits src with
    | none => simp [arrayWidthsOK, hDst, hSrc] at h
    | some b2 =>
      simp only [arrayWidthsOK, hDst, hSrc, beq_iff_eq] at h
      subst b2
      exact ⟨b1, rfl, rfl⟩

def readWidthsOK (widths : ArrWidthCtx) (dst arr : Nat) : Bool :=
  match widths.scalarBits dst, widths.arrayBits arr with
  | some b1, some b2 => b1 == b2
  | _, _ => false

theorem readWidthsOK_sound {widths : ArrWidthCtx} {dst arr : Nat}
    (h : readWidthsOK widths dst arr = true) :
    ∃ bits, widths.scalarBits dst = some bits ∧ widths.arrayBits arr = some bits := by
  cases hDst : widths.scalarBits dst with
  | none => simp [readWidthsOK, hDst] at h
  | some b1 =>
    cases hArr : widths.arrayBits arr with
    | none => simp [readWidthsOK, hDst, hArr] at h
    | some b2 =>
      simp only [readWidthsOK, hDst, hArr, beq_iff_eq] at h
      subst b2
      exact ⟨b1, rfl, rfl⟩

def loopScalarFitOK (widths : ArrWidthCtx) (outBody : Option (List ArrProp))
    (updates : List (Nat × ArrExpr)) : Bool :=
  updates.all fun (id, e) =>
    match widths.scalarBits id with
    | none => true
    | some bits => copyFitOK widths bits e ||
        (match outBody with
         | some outB => decide (ArrProp.lt e (.const (2 ^ bits)) ∈ outB)
         | none => false)

theorem loopScalarFitOK_sound {widths : ArrWidthCtx} {outBody : Option (List ArrProp)}
    {updates : List (Nat × ArrExpr)} (h : loopScalarFitOK widths outBody updates = true) :
    ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ updates → ∀ bits,
      widths.scalarBits id = some bits →
      (∃ outB, outBody = some outB ∧ ArrProp.lt e (.const (2 ^ bits)) ∈ outB) ∨
      (∃ src, e = .var src ∧ widths.scalarBits src = some bits) := by
  intro id e hMem bits hWidth
  have hEntry := List.all_eq_true.mp h (id, e) hMem
  simp only [hWidth, Bool.or_eq_true] at hEntry
  rcases hEntry with hCopy | hLt
  · exact Or.inr (copyFitOK_sound hCopy)
  · cases outBody with
    | none =>
      simp only [Bool.false_eq_true] at hLt
    | some outB =>
      simp only [decide_eq_true_eq] at hLt
      exact Or.inl ⟨outB, rfl, hLt⟩

def idxFitOK (widths : ArrWidthCtx) (facts : List ArrProp) (idx : Nat)
    (lo : ArrExpr) : Bool :=
  match widths.scalarBits idx with
  | none => true
  | some bits => decide (ArrProp.lt lo (.const (2 ^ bits)) ∈ facts) ||
      copyFitOK widths bits lo

theorem idxFitOK_sound {widths : ArrWidthCtx} {facts : List ArrProp} {idx : Nat}
    {lo : ArrExpr} (h : idxFitOK widths facts idx lo = true) :
    ∀ bits, widths.scalarBits idx = some bits →
      (ArrProp.lt lo (.const (2 ^ bits)) ∈ facts ∨
        ∃ src, lo = .var src ∧ widths.scalarBits src = some bits) := by
  intro bits hWidth
  simp only [idxFitOK, hWidth, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hLt | hCopy
  · exact Or.inl hLt
  · exact Or.inr (copyFitOK_sound hCopy)

/-- Boolean shape guard for a call node against a callee certificate,
    mirroring the checks `checkBlockWith` performs. Soundness
    (`callShapeOK_sound`) extracts proposition-level facts. -/
def callShapeOK (cert : ArrFunctionCertificate) (scalarArgs : List (Nat × ArrExpr))
    (arrayArgs : List (Nat × Nat)) (resultId : Nat) (outputs : List (Nat × Nat))
    (pres posts : List ArrProp) (body : ArrFlow) (facts : List ArrProp) : Bool :=
  (cert.flow == body) && (cert.out == none) &&
    cert.flow.returnsThroughVar cert.resultId &&
    (pres == instantiateArrCallFacts scalarArgs arrayArgs cert.facts) &&
    (posts == instantiateArrCallPosts cert.resultId resultId scalarArgs arrayArgs
      outputs cert.postconditions) &&
    arrCallPreSubstSafe scalarArgs arrayArgs cert.facts &&
    arrCallPreFrameSafe scalarArgs arrayArgs pres &&
    arrCallArgsSafe scalarArgs arrayArgs &&
    arrCallArgsStable scalarArgs arrayArgs resultId outputs body &&
    arrCallScalarParamsSafe scalarArgs resultId body &&
    arrCallArrayParamsSafe arrayArgs outputs body &&
    arrCallOutputTargetsSafe outputs body &&
    arrCallOutputAliasesSafe outputs &&
    arrCallPostFrameSafe resultId outputs cert.postconditions &&
    arrCallPostSafe cert.resultId resultId scalarArgs arrayArgs outputs
      cert.postconditions &&
    pres.all (proveArrPoint facts)

/-- Input-fact transfer for a call against a certified callee, under the
    checked shape conditions. Adapted from the proof inside
    `checkBlockWith`. -/
theorem callInputState_facts_of_shape {cert : ArrFunctionCertificate}
    {scalarArgs : List (Nat × ArrExpr)} {arrayArgs : List (Nat × Nat)}
    {pres : List ArrProp} {facts : List ArrProp} {facts₁ : List ArrProp}
    (hSub : ∀ p ∈ facts₁, p ∈ facts)
    (hPreEq : pres = instantiateArrCallFacts scalarArgs arrayArgs cert.facts)
    (hPreSafe : arrCallPreSubstSafe scalarArgs arrayArgs cert.facts = true)
    (hPreFrame : arrCallPreFrameSafe scalarArgs arrayArgs pres = true)
    (hArgsSafe : arrCallArgsSafe scalarArgs arrayArgs = true)
    (hPre : pres.all (proveArrPoint facts₁) = true) :
    ∀ st, (∀ f ∈ facts, f.Holds st) →
      ∀ f ∈ cert.facts, f.Holds (arrCallInputState scalarArgs arrayArgs st) := by
  intro st hValid
  have hPreFrameAll : ∀ p ∈ pres,
      (scalarArgs.map Prod.fst).all p.avoidsVar = true ∧
        (arrayArgs.map Prod.fst).all p.avoidsArr = true := by
    intro p hp
    have hh := List.all_eq_true.mp hPreFrame p hp
    simpa [arrCallPreFrameSafe, Bool.and_eq_true] using hh
  have hPreSafeAll : ∀ f ∈ cert.facts,
      arrCallScalarSubstSafe scalarArgs (instantiateArrCallArrayArgs arrayArgs f) = true := by
    intro f hf
    have hh := List.all_eq_true.mp hPreSafe f hf
    simpa [arrCallPreSubstSafe] using hh
  have hArgsParts :
      decide ((scalarArgs.map Prod.fst).Nodup ∧ (arrayArgs.map Prod.fst).Nodup) = true ∧
        arrCallActualsSafe scalarArgs arrayArgs = true := by
    simpa [arrCallArgsSafe] using hArgsSafe
  have hIdsNodup : (scalarArgs.map Prod.fst).Nodup ∧ (arrayArgs.map Prod.fst).Nodup :=
    of_decide_eq_true hArgsParts.1
  have hScalarNodup := hIdsNodup.1
  have hArrayNodup := hIdsNodup.2
  have hActualSafe :
      (scalarArgs.all (fun (_, e) =>
        (scalarArgs.map Prod.fst).all e.avoidsVar &&
        (arrayArgs.map Prod.fst).all e.avoidsArr) = true) ∧
      (arrayArgs.all (fun (formal, actual) =>
        decide (actual = formal ∨ actual ∉ arrayArgs.map Prod.fst)) = true) := by
    simpa [arrCallActualsSafe, Bool.and_eq_true] using hArgsParts.2
  have hInputScalarEq : ∀ formal actual, (formal, actual) ∈ scalarArgs →
      (arrCallInputState scalarArgs arrayArgs st).1 formal =
        actual.eval (arrCallInputState scalarArgs arrayArgs st) := by
    intro formal actual hMem
    have hBound := arrCallInputState_scalar_arg scalarArgs arrayArgs st
      formal actual hScalarNodup hMem
    have hActual : actual.eval (arrCallInputState scalarArgs arrayArgs st) =
        actual.eval st :=
      eval_expr_congr_list
        (vars := scalarArgs.map Prod.fst) (arrs := arrayArgs.map Prod.fst)
        (by
          intro v hv
          have hAll := List.all_eq_true.mp hActualSafe.1
          have hEntry := hAll (formal, actual) hMem
          have hEntryParts :
              (scalarArgs.map Prod.fst).all actual.avoidsVar = true ∧
                (arrayArgs.map Prod.fst).all actual.avoidsArr = true := by
            simpa only [Bool.and_eq_true] using hEntry
          exact List.all_eq_true.mp hEntryParts.1 v hv)
        (by
          intro a ha
          have hAll := List.all_eq_true.mp hActualSafe.1
          have hEntry := hAll (formal, actual) hMem
          have hEntryParts :
              (scalarArgs.map Prod.fst).all actual.avoidsVar = true ∧
                (arrayArgs.map Prod.fst).all actual.avoidsArr = true := by
            simpa only [Bool.and_eq_true] using hEntry
          exact List.all_eq_true.mp hEntryParts.2 a ha)
        (fun v hv => (arrCallInputState_var scalarArgs arrayArgs st v hv).symm)
        (fun a ha => (arrCallInputState_arr scalarArgs arrayArgs st a ha).symm)
    exact hBound.trans hActual.symm
  have hInputActualEq : ∀ formal actual, (formal, actual) ∈ arrayArgs →
      (arrCallInputState scalarArgs arrayArgs st).2 actual = st.2 actual := by
    intro formal actual hMem
    have hFormal := arrCallInputState_array_arg scalarArgs arrayArgs st
      formal actual hArrayNodup hMem
    by_cases hSame : actual = formal
    · subst actual
      simpa using hFormal
    · have hNoActual : actual ∉ arrayArgs.map Prod.fst := by
        intro hMemActual
        have hSafe := List.all_eq_true.mp hActualSafe.2 (formal, actual) hMem
        rcases of_decide_eq_true hSafe with hSameFormal | hNoPair
        · exact hSame hSameFormal
        · exact hNoPair hMemActual
      simpa using arrCallInputState_arr scalarArgs arrayArgs st actual hNoActual
  have hInputArrayEq : ∀ formal actual, (formal, actual) ∈ arrayArgs →
      (arrCallInputState scalarArgs arrayArgs st).2 actual =
        (arrCallInputState scalarArgs arrayArgs st).2 formal := by
    intro formal actual hMem
    have hFormal := arrCallInputState_array_arg scalarArgs arrayArgs st
      formal actual hArrayNodup hMem
    have hFormalInput : (arrCallInputState scalarArgs arrayArgs st).2 formal =
        st.2 actual := by
      simpa using hFormal
    exact (hInputActualEq formal actual hMem).trans hFormalInput.symm
  intro f hMem
  have hInstMem : instantiateArrCallProp scalarArgs arrayArgs f ∈ pres := by
    rw [hPreEq]
    exact List.mem_map.mpr ⟨f, hMem, rfl⟩
  have hInst : (instantiateArrCallProp scalarArgs arrayArgs f).Holds st :=
    proveArrPoint_sound facts₁ _ st (List.all_eq_true.mp hPre _ hInstMem)
      (fun p hp => hValid p (hSub p hp))
  have hInstFrame := hPreFrameAll (instantiateArrCallProp scalarArgs arrayArgs f) hInstMem
  have hInputInst := arrCallInputState_preserves_prop
    (instantiateArrCallProp scalarArgs arrayArgs f) st scalarArgs arrayArgs
    (fun id hid => List.all_eq_true.mp hInstFrame.1 id hid)
    (fun a ha => List.all_eq_true.mp hInstFrame.2 a ha)
    hInst
  have hSafeF := hPreSafeAll f hMem
  exact (instantiateArrCallProp_holds scalarArgs arrayArgs f
    (arrCallInputState scalarArgs arrayArgs st) hSafeF
    hInputScalarEq hInputArrayEq).mp hInputInst




theorem filterArrAvoidsVars_subset {vars : List Nat} {l₁ l₂ : List ArrProp}
    (hSub : ∀ p ∈ l₁, p ∈ l₂) : ∀ p ∈ filterArrAvoidsVars vars l₁,
      p ∈ filterArrAvoidsVars vars l₂ := by
  intro p hp
  simp only [filterArrAvoidsVars, List.mem_filter] at hp ⊢
  exact ⟨hSub p hp.1, hp.2⟩

theorem filterArrAvoidsArrs_subset {arrs : List Nat} {l₁ l₂ : List ArrProp}
    (hSub : ∀ p ∈ l₁, p ∈ l₂) : ∀ p ∈ filterArrAvoidsArrs arrs l₁,
      p ∈ filterArrAvoidsArrs arrs l₂ := by
  intro p hp
  simp only [filterArrAvoidsArrs, List.mem_filter] at hp ⊢
  exact ⟨hSub p hp.1, hp.2⟩

/-- Facts avoiding a flow's assigned vars/arrs survive to its output
    facts. -/
theorem mem_out_of_avoids {retEnsures : ArrExpr → List ArrProp} :
    ∀ {facts : List ArrProp} {flow : ArrFlow} {out : Option (List ArrProp)}
      (_h : ArrAccepted retEnsures facts flow out) {fy : List ArrProp}
      (_hOut : out = some fy) (p : ArrProp) (_hp : p ∈ facts)
      (_hV : ∀ v ∈ flow.assignedVars, p.avoidsVar v = true)
      (_hA : ∀ a ∈ flow.assignedArrs, p.avoidsArr a = true), p ∈ fy := by
  intro facts flow out h
  induction h with
  | ret _ =>
    intro fy hOut
    cases hOut
  | cont =>
    intro fy hOut p hp _ _
    cases hOut
    exact hp
  | unreachable _ =>
    intro fy hOut
    cases hOut
  | @bind facts id value next out hNext ih =>
    intro fy hOut p hp hV hA
    have hid : p.avoidsVar id = true := hV id (by simp [ArrFlow.assignedVars])
    have hp' : p ∈ (if value.avoidsVar id then [.eq (.var id) value] else []) ++
        filterArrAvoidsVars [id] facts :=
      List.mem_append_right _ (List.mem_filter.mpr ⟨hp, List.all_eq_true.mpr (fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          exact hid)⟩)
    exact ih hOut p hp' (fun v hv => hV v (List.mem_cons_of_mem _ hv)) hA
  | branch _ _ _ _ _ =>
    intro fy hOut
    cases hOut
  | @ifJoin facts guard yes no next outY outN out hDec hYes hNo hNext ihY ihN ihNext =>
    intro fy hOut p hp hV hA
    have hpF : p ∈ filterArrAvoidsArrs (yes.assignedArrs ++ no.assignedArrs)
        (filterArrAvoidsVars (yes.assignedVars ++ no.assignedVars) facts) := by
      simp only [filterArrAvoidsArrs, filterArrAvoidsVars, List.mem_filter,
        List.all_eq_true]
      refine ⟨⟨hp, fun v hv => ?_⟩, fun a ha => ?_⟩
      · cases List.mem_append.mp hv with
        | inl hvY =>
          exact hV v (by
            simp only [ArrFlow.assignedVars, List.mem_append]
            exact Or.inl (Or.inl hvY))
        | inr hvN =>
          exact hV v (by
            simp only [ArrFlow.assignedVars, List.mem_append]
            exact Or.inl (Or.inr hvN))
      · cases List.mem_append.mp ha with
        | inl haY =>
          exact hA a (by
            simp only [ArrFlow.assignedArrs, List.mem_append]
            exact Or.inl (Or.inl haY))
        | inr haN =>
          exact hA a (by
            simp only [ArrFlow.assignedArrs, List.mem_append]
            exact Or.inl (Or.inr haN))
    have hpJoin : p ∈ joinArrFacts facts yes no outY outN := by
      cases outY with
      | none =>
        cases outN with
        | none => exact hpF
        | some fn =>
          simp only [joinArrFacts]
          exact ihN rfl p (List.mem_cons_of_mem _ hp)
            (fun v hv => hV v (by
              simp only [ArrFlow.assignedVars, List.mem_append]
              exact Or.inl (Or.inr hv)))
            (fun a ha => hA a (by
              simp only [ArrFlow.assignedArrs, List.mem_append]
              exact Or.inl (Or.inr ha)))
      | some fy' =>
        cases outN with
        | none =>
          simp only [joinArrFacts]
          exact ihY rfl p (List.mem_cons_of_mem _ hp)
            (fun v hv => hV v (by
              simp only [ArrFlow.assignedVars, List.mem_append]
              exact Or.inl (Or.inl hv)))
            (fun a ha => hA a (by
              simp only [ArrFlow.assignedArrs, List.mem_append]
              exact Or.inl (Or.inl ha)))
        | some fn =>
          simp only [joinArrFacts]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ hpF)
    exact ihNext hOut p hpJoin
      (fun v hv => hV v (by
        simp only [ArrFlow.assignedVars, List.mem_append]
        exact Or.inr hv))
      (fun a ha => hA a (by
        simp only [ArrFlow.assignedArrs, List.mem_append]
        exact Or.inr ha))
  | obligations _ _ ih =>
    intro fy hOut p hp hV hA
    exact ih hOut p (List.mem_append_right _ hp) hV hA
  | assert _ _ ih =>
    intro fy hOut p hp hV hA
    exact ih hOut p (List.mem_append_right _ hp) hV hA
  | @arrayInit facts arrId elems next out hAv hNext ih =>
    intro fy hOut p hp hV hA
    have ha : p.avoidsArr arrId = true := hA arrId (by simp [ArrFlow.assignedArrs])
    have hp' : p ∈ (.eq (.arrLen arrId) (.const elems.length) ::
        (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
        filterArrAvoidsArrs [arrId] facts) :=
      List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_filter.mpr ⟨hp, List.all_eq_true.mpr (fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          exact ha)⟩))
    exact ih hOut p hp' hV (fun a ha' => hA a (List.mem_cons_of_mem _ ha'))
  | @arrayRead facts dstId arrId idx next out hBound hNext ih =>
    intro fy hOut p hp hV hA
    have hv : p.avoidsVar dstId = true := hV dstId (by simp [ArrFlow.assignedVars])
    have hp' : p ∈ ((if idx.avoidsVar dstId then
        [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
        filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)) :=
      List.mem_append_right _ (List.mem_filter.mpr
        ⟨List.mem_cons_of_mem _ hp, List.all_eq_true.mpr (fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          exact hv)⟩)
    exact ih hOut p hp' (fun v hv' => hV v (List.mem_cons_of_mem _ hv')) hA
  | @arrayWrite facts dst src idx value next out hNe hAvIdx hAvVal hBound hNext ih =>
    intro fy hOut p hp hV hA
    have ha : p.avoidsArr dst = true := hA dst (by simp [ArrFlow.assignedArrs])
    have hp' : p ∈ (.eq (.arrLen dst) (.arrLen src) ::
        .eq (.select (.var dst) idx) value ::
        disjointWriteFacts dst src idx facts ++
        writePreservesForall dst src idx facts ++
        filterArrAvoidsArrs [dst] (.lt idx (.arrLen src) :: facts)) :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_filter.mpr
          ⟨List.mem_cons_of_mem _ hp, List.all_eq_true.mpr (fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          exact ha)⟩)))
    exact ih hOut p hp' hV (fun a ha' => hA a (List.mem_cons_of_mem _ ha'))
  | @arraySwap facts dst src i j next out hNe hAvI hAvJ hBoundI hBoundJ hNext ih =>
    intro fy hOut p hp hV hA
    have ha : p.avoidsArr dst = true := hA dst (by simp [ArrFlow.assignedArrs])
    have hp' : p ∈ (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
        .eq (.select (.var dst) i) (.select (.var src) j) ::
        .eq (.select (.var dst) j) (.select (.var src) i) ::
        disjointSwapFacts dst src i j facts ++
        filterArrAvoidsArrs [dst] (.lt i (.arrLen src) :: .lt j (.arrLen src) :: facts)) :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_filter.mpr
            ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp), List.all_eq_true.mpr (fun x hx => by
            simp only [List.mem_singleton] at hx
            subst hx
            exact ha)⟩)))))
    exact ih hOut p hp' hV (fun a ha' => hA a (List.mem_cons_of_mem _ ha'))
  | @arrayCopy facts dst src next out hNe hNext ih =>
    intro fy hOut p hp hV hA
    have ha : p.avoidsArr dst = true := hA dst (by simp [ArrFlow.assignedArrs])
    have hp' : p ∈ (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
        ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
        filterArrAvoidsArrs [dst] facts) :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_filter.mpr ⟨hp, List.all_eq_true.mpr (fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          exact ha)⟩)))
    exact ih hOut p hp' hV (fun a ha' => hA a (List.mem_cons_of_mem _ ha'))
  | @call facts callee scalarArgs arrayArgs resultId outputs pres posts body next out hCall hNext ih =>
    intro fy hOut p hp hV hA
    have hpFilter : p ∈ filterArrAvoidsArrs
        (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
        (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars))
          facts) := by
      simp only [filterArrAvoidsArrs, filterArrAvoidsVars, List.mem_filter,
        List.all_eq_true]
      refine ⟨⟨hp, fun v hv => ?_⟩, fun a ha => ?_⟩
      · cases List.mem_cons.mp hv with
        | inl hvEq =>
          subst v
          exact hV resultId (by simp [ArrFlow.assignedVars])
        | inr hvApp =>
          cases List.mem_append.mp hvApp with
          | inl hvS =>
            exact hV v (by
              simp only [ArrFlow.assignedVars, List.mem_cons, List.mem_append]
              exact Or.inr (Or.inl (Or.inl hvS)))
          | inr hvB =>
            exact hV v (by
              simp only [ArrFlow.assignedVars, List.mem_cons, List.mem_append]
              exact Or.inr (Or.inl (Or.inr hvB)))
      · cases List.mem_append.mp ha with
        | inr haO =>
          exact hA a (by
            simp only [ArrFlow.assignedArrs, List.mem_append]
            exact Or.inl (Or.inr haO))
        | inl ha2 =>
          cases List.mem_append.mp ha2 with
          | inl haA =>
            exact hA a (by
              simp only [ArrFlow.assignedArrs, List.mem_append]
              exact Or.inl (Or.inl (Or.inl haA)))
          | inr haB =>
            exact hA a (by
              simp only [ArrFlow.assignedArrs, List.mem_append]
              exact Or.inl (Or.inl (Or.inr haB)))
    have hp' : p ∈ posts ++ filterArrAvoidsArrs
        (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
        (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars))
          facts) :=
      List.mem_append_right _ hpFilter
    exact ih hOut p hp'
      (fun v hv => hV v (by
        simp only [ArrFlow.assignedVars, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr hv)))
      (fun a ha => hA a (by
        simp only [ArrFlow.assignedArrs, List.mem_append]
        exact Or.inr ha))
  | @whileLoop facts guard invs measure body updates arrUpdates next outBody out hDec hMeasV hMeasA hSafe hInit hBody hPres hNext ihB ihNext =>
    intro fy hOut p hp hV hA
    have hpFilter : p ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
        (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts) := by
      simp only [filterArrAvoidsArrs, filterArrAvoidsVars, List.mem_filter,
        List.all_eq_true]
      refine ⟨⟨hp, fun v hv => ?_⟩, fun a ha => ?_⟩
      · cases List.mem_append.mp hv with
        | inl hvB =>
          exact hV v (by
            simp only [ArrFlow.assignedVars, List.mem_append]
            exact Or.inl (Or.inl hvB))
        | inr hvU =>
          exact hV v (by
            simp only [ArrFlow.assignedVars, List.mem_append]
            exact Or.inl (Or.inr hvU))
      · cases List.mem_append.mp ha with
        | inl haB =>
          exact hA a (by
            simp only [ArrFlow.assignedArrs, List.mem_append]
            exact Or.inl (Or.inl haB))
        | inr haU =>
          exact hA a (by
            simp only [ArrFlow.assignedArrs, List.mem_append]
            exact Or.inl (Or.inr haU))
    have hp' : p ∈ (.not guard :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) :=
      List.mem_cons_of_mem _ (List.mem_append_right _ hpFilter)
    exact ihNext hOut p hp'
      (fun v hv => hV v (by
        simp only [ArrFlow.assignedVars, List.mem_append]
        exact Or.inr hv))
      (fun a ha => hA a (by
        simp only [ArrFlow.assignedArrs, List.mem_append]
        exact Or.inr ha))
  | @forRange facts idx lo hi invs body updates arrUpdates next outBody out hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs hHiAvArrs hSafeInvs hEntry hInit hBody hPres hNext ihB ihNext =>
    intro fy hOut p hp hV hA
    have hpFilter : p ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
        (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts) := by
      simp only [filterArrAvoidsArrs, filterArrAvoidsVars, List.mem_filter,
        List.all_eq_true]
      refine ⟨⟨hp, fun v hv => ?_⟩, fun a ha => ?_⟩
      · cases List.mem_cons.mp hv with
        | inl hvEq =>
          subst v
          exact hV idx (by simp [ArrFlow.assignedVars])
        | inr hvApp =>
          cases List.mem_append.mp hvApp with
          | inl hvB =>
            exact hV v (by
              simp only [ArrFlow.assignedVars, List.mem_cons, List.mem_append]
              exact Or.inl (Or.inl (Or.inr hvB)))
          | inr hvU =>
            exact hV v (by
              simp only [ArrFlow.assignedVars, List.mem_cons, List.mem_append]
              exact Or.inl (Or.inr hvU))
      · cases List.mem_append.mp ha with
        | inl haB =>
          exact hA a (by
            simp only [ArrFlow.assignedArrs, List.mem_append]
            exact Or.inl (Or.inl haB))
        | inr haU =>
          exact hA a (by
            simp only [ArrFlow.assignedArrs, List.mem_append]
            exact Or.inl (Or.inr haU))
    have hp' : p ∈ (.eq (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)) :=
      List.mem_cons_of_mem _ (List.mem_append_right _ hpFilter)
    exact ihNext hOut p hp'
      (fun v hv => hV v (by
        simp only [ArrFlow.assignedVars, List.mem_cons, List.mem_append]
        exact Or.inr hv))
      (fun a ha => hA a (by
        simp only [ArrFlow.assignedArrs, List.mem_append]
        exact Or.inr ha))

/-- Framed facts are included in the join facts of an if-join. -/
theorem framed_subset_joinArrFacts {retEnsures : ArrExpr → List ArrProp}
    {facts : List ArrProp} {guard : ArrProp} {yes no : ArrFlow}
    {outY outN : Option (List ArrProp)}
    (hYes : ArrAccepted retEnsures (guard :: facts) yes outY)
    (hNo : ArrAccepted retEnsures (.not guard :: facts) no outN) :
    ∀ p ∈ filterArrAvoidsArrs (yes.assignedArrs ++ no.assignedArrs)
        (filterArrAvoidsVars (yes.assignedVars ++ no.assignedVars) facts),
      p ∈ joinArrFacts facts yes no outY outN := by
  intro p hp
  simp only [filterArrAvoidsArrs, filterArrAvoidsVars, List.mem_filter,
    List.all_eq_true] at hp
  obtain ⟨⟨hpFacts, hVall⟩, hAall⟩ := hp
  cases outY with
  | none =>
    cases outN with
    | none =>
      simp only [joinArrFacts, filterArrAvoidsArrs, filterArrAvoidsVars,
        List.mem_filter, List.all_eq_true]
      exact ⟨⟨hpFacts, hVall⟩, hAall⟩
    | some fn =>
      simp only [joinArrFacts]
      exact mem_out_of_avoids hNo rfl p (List.mem_cons_of_mem _ hpFacts)
        (fun v hv => hVall v (List.mem_append_right _ hv))
        (fun a ha => hAall a (List.mem_append_right _ ha))
  | some fy =>
    cases outN with
    | none =>
      simp only [joinArrFacts]
      exact mem_out_of_avoids hYes rfl p (List.mem_cons_of_mem _ hpFacts)
        (fun v hv => hVall v (List.mem_append_left _ hv))
        (fun a ha => hAall a (List.mem_append_left _ ha))
    | some fn =>
      simp only [joinArrFacts]
      refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      simp only [filterArrAvoidsArrs, filterArrAvoidsVars, List.mem_filter,
        List.all_eq_true]
      exact ⟨⟨hpFacts, hVall⟩, hAall⟩


/-- Thread an available-goals list through a flow exactly as facts are
    threaded by accepted derivations (without the added equations).
    Used to name the available goals at a loop-body exit. -/
def threadAvail (avail : List ArrProp) : ArrFlow → List ArrProp
  | .ret _ | .cont | .unreachable => avail
  | .bind id _ next => threadAvail (filterArrAvoidsVars [id] avail) next
  | .branch _ yes _ => threadAvail avail yes
  | .ifJoin _ yes no next =>
    threadAvail (filterArrAvoidsArrs (yes.assignedArrs ++ no.assignedArrs)
      (filterArrAvoidsVars (yes.assignedVars ++ no.assignedVars) avail)) next
  | .obligations goals next => threadAvail (goals ++ avail) next
  | .assert _ next => threadAvail avail next
  | .arrayInit arrId _ next => threadAvail (filterArrAvoidsArrs [arrId] avail) next
  | .arrayRead dst _ _ next => threadAvail (filterArrAvoidsVars [dst] avail) next
  | .arrayWrite dst _ _ _ next => threadAvail (filterArrAvoidsArrs [dst] avail) next
  | .arraySwap dst _ _ _ next => threadAvail (filterArrAvoidsArrs [dst] avail) next
  | .arrayCopy dst _ next => threadAvail (filterArrAvoidsArrs [dst] avail) next
  | .whileLoop _ _ _ body updates arrUpdates next =>
    threadAvail (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
      (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) avail)) next
  | .forRange idx _ _ _ body updates arrUpdates next =>
    threadAvail (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
      (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) avail)) next
  | .call _ scalarArgs arrayArgs resultId outputs _ _ body next =>
    threadAvail (filterArrAvoidsArrs
      (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
      (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars))
        avail)) next


theorem threadAvail_subset_out {retEnsures : ArrExpr → List ArrProp} :
    ∀ {facts : List ArrProp} {flow : ArrFlow} {out : Option (List ArrProp)}
      (_h : ArrAccepted retEnsures facts flow out) {fy : List ArrProp}
      (_hOut : out = some fy) (avail : List ArrProp)
      (_hSub : ∀ p ∈ avail, p ∈ facts), ∀ p ∈ threadAvail avail flow, p ∈ fy := by
  intro facts flow out h
  induction h with
  | ret _ =>
    intro fy hOut
    cases hOut
  | cont =>
    intro fy hOut avail hSub
    cases hOut
    simp only [threadAvail]
    exact hSub
  | unreachable _ =>
    intro fy hOut
    cases hOut
  | @bind facts id value next out hNext ih =>
    intro fy hOut avail hSub
    exact ih hOut _
      (fun p hp => List.mem_append_right _
        (filterArrAvoidsVars_subset hSub p hp))
  | branch _ _ _ _ _ =>
    intro fy hOut
    cases hOut
  | @ifJoin facts guard yes no next outY outN out hDec hYes hNo hNext ihY ihN ihNext =>
    intro fy hOut avail hSub
    refine ihNext hOut _
      (fun p hp => framed_subset_joinArrFacts hYes hNo p
        (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSub) p hp))
  | obligations _ _ ih =>
    intro fy hOut avail hSub
    refine ih hOut _ (fun p hp => ?_)
    cases List.mem_append.mp hp with
    | inl hpG => exact List.mem_append_left _ hpG
    | inr hpA => exact List.mem_append_right _ (hSub p hpA)
  | assert _ _ ih =>
    intro fy hOut avail hSub
    exact ih hOut _ (fun p hp => List.mem_append_right _ (hSub p hp))
  | @arrayInit facts arrId elems next out hAv hNext ih =>
    intro fy hOut avail hSub
    exact ih hOut _ (fun p hp => List.mem_cons_of_mem _
      (List.mem_append_right _ (filterArrAvoidsArrs_subset hSub p hp)))
  | @arrayRead facts dstId arrId idx next out hBound hNext ih =>
    intro fy hOut avail hSub
    exact ih hOut _ (fun p hp => List.mem_append_right _
      (filterArrAvoidsVars_subset (fun q hq => List.mem_cons_of_mem _ (hSub q hq)) p hp))
  | @arrayWrite facts dst src idx value next out hNe hAvIdx hAvVal hBound hNext ih =>
    intro fy hOut avail hSub
    exact ih hOut _ (fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _
        (filterArrAvoidsArrs_subset (fun q hq => List.mem_cons_of_mem _ (hSub q hq)) p hp))))
  | @arraySwap facts dst src i j next out hNe hAvI hAvJ hBoundI hBoundJ hNext ih =>
    intro fy hOut avail hSub
    exact ih hOut _ (fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (filterArrAvoidsArrs_subset
          (fun q hq => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hSub q hq))) p hp))))))
  | @arrayCopy facts dst src next out hNe hNext ih =>
    intro fy hOut avail hSub
    exact ih hOut _ (fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (filterArrAvoidsArrs_subset hSub p hp))))
  | @call facts callee scalarArgs arrayArgs resultId outputs pres posts body next out hCall hNext ih =>
    intro fy hOut avail hSub
    exact ih hOut _ (fun p hp => List.mem_append_right _
      (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSub) p hp))
  | @whileLoop facts guard invs measure body updates arrUpdates next outBody out hDec hMeasV hMeasA hSafe hInit hBody hPres hNext ihB ihNext =>
    intro fy hOut avail hSub
    exact ihNext hOut _ (fun p hp => List.mem_cons_of_mem _ (List.mem_append_right _
      (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSub) p hp)))
  | @forRange facts idx lo hi invs body updates arrUpdates next outBody out hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs hHiAvArrs hSafeInvs hEntry hInit hBody hPres hNext ihB ihNext =>
    intro fy hOut avail hSub
    exact ihNext hOut _ (fun p hp => List.mem_cons_of_mem _ (List.mem_append_right _
      (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSub) p hp)))




/-- Flow-level width-ok conditions. Two fact lists are threaded:
    `facts` (mirroring the accepted-derivation transformations, with
    write/swap disjoint components omitted and if-join continuations
    framed) and `avail` (fit propositions accumulated from
    `.obligations` goals, filtered like facts). Every fit condition is
    a decidable `*OK` Bool check against `avail`; call nodes additionally
    require a matching earlier certificate (by name and width entries)
    satisfying the shape guard against `facts`. -/
def FlowOKs (artifact : ArrWidthArtifact) (certs : List ArrFunctionCertificate)
    (pnames : List String) (pwidths : List Nat) (retEnsures : ArrExpr → List ArrProp)
    (facts avail : List ArrProp) : ArrFlow → Prop
  | .ret _ => True
  | .cont => True
  | .unreachable => True
  | .bind id e next => scalarFitOK artifact.toCtx avail id e = true ∧
      FlowOKs artifact certs pnames pwidths retEnsures
        ((if e.avoidsVar id then [.eq (.var id) e] else []) ++
          filterArrAvoidsVars [id] facts)
        (filterArrAvoidsVars [id] avail) next
  | .branch guard yes no =>
      FlowOKs artifact certs pnames pwidths retEnsures (guard :: facts) avail yes ∧
      FlowOKs artifact certs pnames pwidths retEnsures (.not guard :: facts) avail no
  | .ifJoin guard yes no next =>
      FlowOKs artifact certs pnames pwidths retEnsures (guard :: facts) avail yes ∧
      FlowOKs artifact certs pnames pwidths retEnsures (.not guard :: facts) avail no ∧
      FlowOKs artifact certs pnames pwidths retEnsures
        (filterArrAvoidsArrs (yes.assignedArrs ++ no.assignedArrs)
          (filterArrAvoidsVars (yes.assignedVars ++ no.assignedVars) facts))
        (filterArrAvoidsArrs (yes.assignedArrs ++ no.assignedArrs)
          (filterArrAvoidsVars (yes.assignedVars ++ no.assignedVars) avail)) next
  | .obligations goals next =>
      FlowOKs artifact certs pnames pwidths retEnsures (goals ++ facts)
        (goals ++ avail) next
  | .assert clauses next =>
      FlowOKs artifact certs pnames pwidths retEnsures (clauses ++ facts) avail next
  | .arrayInit arrId elems next => arrayInitFitOK artifact.toCtx avail arrId elems = true ∧
      FlowOKs artifact certs pnames pwidths retEnsures
        (.eq (.arrLen arrId) (.const elems.length) ::
          (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
          filterArrAvoidsArrs [arrId] facts)
        (filterArrAvoidsArrs [arrId] avail) next
  | .arrayRead dstId arrId idx next => readWidthsOK artifact.toCtx dstId arrId = true ∧
      FlowOKs artifact certs pnames pwidths retEnsures
        ((if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
          filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts))
        (filterArrAvoidsVars [dstId] avail) next
  | .arrayWrite dst src idx value next =>
      arrayWidthsOK artifact.toCtx dst src = true ∧
      arrayWriteFitOK artifact.toCtx avail dst value = true ∧
      FlowOKs artifact certs pnames pwidths retEnsures
        (.eq (.arrLen dst) (.arrLen src) ::
          .eq (.select (.var dst) idx) value ::
          filterArrAvoidsArrs [dst] (.lt idx (.arrLen src) :: facts))
        (filterArrAvoidsArrs [dst] avail) next
  | .arraySwap dst src i j next =>
      arrayWidthsOK artifact.toCtx dst src = true ∧
      FlowOKs artifact certs pnames pwidths retEnsures
        (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
          .eq (.select (.var dst) i) (.select (.var src) j) ::
          .eq (.select (.var dst) j) (.select (.var src) i) ::
          filterArrAvoidsArrs [dst] (.lt i (.arrLen src) :: .lt j (.arrLen src) :: facts))
        (filterArrAvoidsArrs [dst] avail) next
  | .arrayCopy dst src next =>
      arrayWidthsOK artifact.toCtx dst src = true ∧
      FlowOKs artifact certs pnames pwidths retEnsures
        (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
          ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
          filterArrAvoidsArrs [dst] facts)
        (filterArrAvoidsArrs [dst] avail) next
  | .whileLoop guard invs _measure body updates arrUpdates next =>
      loopScalarFitOK artifact.toCtx
        (some (threadAvail
          (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) avail)) body))
        updates = true ∧
      arrayEqOK artifact.toCtx arrUpdates = true ∧
      FlowOKs artifact certs pnames pwidths retEnsures
        (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts))
        (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) avail)) body ∧
      FlowOKs artifact certs pnames pwidths retEnsures
        (.not guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts))
        (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) avail)) next
  | .forRange idx lo hi invs body updates arrUpdates next =>
      idxFitOK artifact.toCtx avail idx lo = true ∧
      loopScalarFitOK artifact.toCtx
        (some (threadAvail
          (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) avail)) body))
        ((idx, .add (.var idx) (.const 1)) :: updates) = true ∧
      arrayEqOK artifact.toCtx arrUpdates = true ∧
      FlowOKs artifact certs pnames pwidths retEnsures
        (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) avail)) body ∧
      FlowOKs artifact certs pnames pwidths retEnsures
        (.eq (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) avail)) next
  | .call callee scalarArgs arrayArgs resultId outputs pres posts body next =>
      (match certs.find? (fun c => c.name == callee &&
          c.widths.scalarEntries == artifact.scalarEntries &&
          c.widths.arrayEntries == artifact.arrayEntries) with
       | none => False
       | some cert => callShapeOK cert scalarArgs arrayArgs resultId outputs pres
             posts body facts = true ∧
           listScalarFitOK artifact.toCtx avail scalarArgs = true ∧
           arrayEqOK artifact.toCtx arrayArgs = true ∧
           arrayEqOK artifact.toCtx outputs = true ∧
           (artifact.toCtx.scalarBits resultId ==
             artifact.toCtx.scalarBits cert.resultId) = true ∧
           (match artifact.toCtx.scalarBits cert.resultId with
            | none => False
            | some rb => ArrProp.lt (.var cert.resultId) (.const (2 ^ rb)) ∈
                cert.postconditions) ∧
           FlowOKs artifact certs pnames pwidths retEnsures
             (posts ++ filterArrAvoidsArrs
               (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
               (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++
                 body.assignedVars)) facts))
             (filterArrAvoidsArrs
               (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
               (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++
                 body.assignedVars)) avail)) next)




/-- The call-node body-preservation premise, discharged from a callee
    certificate with width contracts, given typed/fact-valid copy-in. -/
theorem callBodyPres_of_calleeCertificate {cert : ArrFunctionCertificate}
    {widths : ArrWidthCtx} {body : ArrFlow} {scalarArgs : List (Nat × ArrExpr)}
    {arrayArgs : List (Nat × Nat)} {facts : List ArrProp}
    (hWidthsEq : widths = cert.widths.toCtx)
    (hContracts : ArrAccepted.WidthContracts cert.widths.toCtx cert.accepted)
    (hFlowEq : body = cert.flow)
    (hScalarFit : ∀ st, (∀ f ∈ facts, f.Holds st) →
      WellTypedArrState widths st →
      ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ scalarArgs → ∀ bits,
        widths.scalarBits id = some bits → e.fitsOn widths st bits)
    (hArrayEq : ∀ (id src : Nat), (id, src) ∈ arrayArgs → ∀ bits,
      widths.arrayBits id = some bits → widths.arrayBits src = some bits)
    (hInputFacts : ∀ st, (∀ f ∈ facts, f.Holds st) →
      ∀ f ∈ cert.facts, f.Holds (arrCallInputState scalarArgs arrayArgs st)) :
    ∀ (fuel : Nat) (st st' : ArrState) (result : Option Nat),
      (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
      body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) =
        some (st', result) → WellTypedArrState widths st' := by
  subst hWidthsEq
  intro fuel st st' result hv ht hr
  have hInputTyped : WellTypedArrState cert.widths.toCtx
      (arrCallInputState scalarArgs arrayArgs st) :=
    arrCallInputState_preserves_wellTyped cert.widths.toCtx scalarArgs arrayArgs st ht
      (fun id e hMem bits hW => hScalarFit st hv ht id e hMem bits hW) hArrayEq
  rw [hFlowEq] at hr
  exact ArrFlow.runAux_preserves_wellTyped_of_derivation cert.accepted hContracts
    fuel _ st' result hInputTyped (hInputFacts st hv) hr

/-- The call-node result-fit premise, discharged from a callee certificate
    whose result slot carries the result value and whose postconditions
    include the result-width bound. -/
theorem callResultFit_of_calleeCertificate {cert : ArrFunctionCertificate}
    {widths : ArrWidthCtx} {body : ArrFlow} {scalarArgs : List (Nat × ArrExpr)}
    {arrayArgs : List (Nat × Nat)} {resultId : Nat} {facts : List ArrProp}
    (hWidthsEq : widths = cert.widths.toCtx)
    (hFlowEq : body = cert.flow)
    (hReturns : ∀ (fuel : Nat) (st st' : ArrState) (r : Nat),
      cert.flow.runAux fuel st = some (st', some r) → st'.1 cert.resultId = r)
    (hResultWidth : ∀ bits, widths.scalarBits resultId = some bits →
      widths.scalarBits cert.resultId = some bits)
    (hResultPost : ∀ bits, widths.scalarBits cert.resultId = some bits →
      ArrProp.lt (.var cert.resultId) (.const (2 ^ bits)) ∈ cert.postconditions)
    (hInputFacts : ∀ st, (∀ f ∈ facts, f.Holds st) →
      ∀ f ∈ cert.facts, f.Holds (arrCallInputState scalarArgs arrayArgs st)) :
    ∀ (fuel : Nat) (st st' : ArrState) (result : Nat),
      (∀ f ∈ facts, f.Holds st) →
      body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) =
        some (st', some result) →
      ∀ bits, widths.scalarBits resultId = some bits →
        fitsWidth bits result := by
  subst hWidthsEq
  intro fuel st st' result hv hr bits hWidth
  rw [hFlowEq] at hr
  have hResEq := hReturns fuel _ st' result hr
  have hPost := cert.returnPosts fuel _ st' result (hInputFacts st hv) hr _
    (hResultPost bits (hResultWidth bits hWidth))
  simp only [ArrProp.Holds, ArrExpr.eval] at hPost
  rw [hResEq] at hPost
  exact hPost

/-- Conversion: flow-level `FlowOKs` conditions (with two threaded fact
    lists `facts₁ ⊆ facts` and `avail ⊆ facts`) produce width contracts
    for any accepted derivation. Callee contracts for earlier
    certificates are supplied by `hCertsOK`. -/
theorem buildWidthMetadata {artifact : ArrWidthArtifact}
    {certs : List ArrFunctionCertificate} {pnames : List String} {pwidths : List Nat}
    (hCertsOK : ∀ c ∈ certs, ArrAccepted.WidthMetadata c.widths.toCtx c.accepted) :
    ∀ {retEnsures : ArrExpr → List ArrProp} {facts : List ArrProp} {flow : ArrFlow}
      {out : Option (List ArrProp)} (h : ArrAccepted retEnsures facts flow out)
      (facts₁ avail : List ArrProp),
      (∀ p ∈ facts₁, p ∈ facts) → (∀ p ∈ avail, p ∈ facts) →
      FlowOKs artifact certs pnames pwidths retEnsures facts₁ avail flow →
      ArrAccepted.WidthMetadata artifact.toCtx h := by
  intro retEnsures facts flow out h
  induction h with
  | ret hRet =>
    intro _ _ _ _ _
    exact .ret hRet
  | cont =>
    intro _ _ _ _ _
    exact .cont
  | unreachable hRef =>
    intro _ _ _ _ _
    exact .unreachable hRef
  | @bind facts id value next out hNext ih =>
    intro facts₁ avail hSub₁ hSubA hOK
    obtain ⟨hFitOK, hOKnext⟩ := hOK
    obtain ⟨bits, hW, hOr⟩ := scalarFitOK_sound hFitOK
    have hFit : ∃ bits, artifact.toCtx.scalarBits id = some bits ∧
        (ArrProp.lt value (.const (2 ^ bits)) ∈ facts ∨
          ∃ src, value = .var src ∧ artifact.toCtx.scalarBits src = some bits) :=
      ⟨bits, hW, by
        rcases hOr with hLt | hCopy
        · exact Or.inl (hSubA _ hLt)
        · exact Or.inr hCopy⟩
    refine .bind hFit (ih _ _ ?_ ?_ hOKnext)
    · intro p hp
      cases List.mem_append.mp hp with
      | inl hpEq => exact List.mem_append_left _ hpEq
      | inr hpF => exact List.mem_append_right _ (filterArrAvoidsVars_subset hSub₁ p hpF)
    · intro p hp
      exact List.mem_append_right _ (filterArrAvoidsVars_subset hSubA p hp)
  | @branch facts guard yes no hDec hYes hNo ihY ihN =>
    intro facts₁ avail hSub₁ hSubA hOK
    obtain ⟨hOKY, hOKN⟩ := hOK
    refine .branch (hDec := hDec)
      (ihY _ _ (fun p hp => ?_) (fun p hp => List.mem_cons_of_mem _ (hSubA p hp)) hOKY)
      (ihN _ _ (fun p hp => ?_) (fun p hp => List.mem_cons_of_mem _ (hSubA p hp)) hOKN)
    · cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp' => exact List.mem_cons_of_mem _ (hSub₁ p hp')
    · cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp' => exact List.mem_cons_of_mem _ (hSub₁ p hp')
  | @ifJoin facts guard yes no next outY outN out hDec hYes hNo hNext ihY ihN ihNext =>
    intro facts₁ avail hSub₁ hSubA hOK
    obtain ⟨hOKY, hOKN, hOKnext⟩ := hOK
    have hFramed₁ : ∀ p ∈ filterArrAvoidsArrs (yes.assignedArrs ++ no.assignedArrs)
        (filterArrAvoidsVars (yes.assignedVars ++ no.assignedVars) facts₁),
        p ∈ joinArrFacts facts yes no outY outN :=
      fun p hp => framed_subset_joinArrFacts hYes hNo p
        (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSub₁) p hp)
    have hFramedA : ∀ p ∈ filterArrAvoidsArrs (yes.assignedArrs ++ no.assignedArrs)
        (filterArrAvoidsVars (yes.assignedVars ++ no.assignedVars) avail),
        p ∈ joinArrFacts facts yes no outY outN :=
      fun p hp => framed_subset_joinArrFacts hYes hNo p
        (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSubA) p hp)
    refine .ifJoin (hDec := hDec)
      (ihY _ _ (fun p hp => ?_) (fun p hp => List.mem_cons_of_mem _ (hSubA p hp)) hOKY)
      (ihN _ _ (fun p hp => ?_) (fun p hp => List.mem_cons_of_mem _ (hSubA p hp)) hOKN)
      (ihNext _ _ hFramed₁ hFramedA hOKnext)
    · cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp' => exact List.mem_cons_of_mem _ (hSub₁ p hp')
    · cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp' => exact List.mem_cons_of_mem _ (hSub₁ p hp')
  | @obligations facts goals next out hGoals hNext ih =>
    intro facts₁ avail hSub₁ hSubA hOK
    refine .obligations (hGoals := hGoals) (ih _ _ ?_ ?_ hOK)
    · intro p hp
      cases List.mem_append.mp hp with
      | inl hpG => exact List.mem_append_left _ hpG
      | inr hpF => exact List.mem_append_right _ (hSub₁ p hpF)
    · intro p hp
      cases List.mem_append.mp hp with
      | inl hpG => exact List.mem_append_left _ hpG
      | inr hpA => exact List.mem_append_right _ (hSubA p hpA)
  | @assert facts clauses next out hClauses hNext ih =>
    intro facts₁ avail hSub₁ hSubA hOK
    refine .assert (hGoals := hClauses) (ih _ _ ?_ ?_ hOK)
    · intro p hp
      cases List.mem_append.mp hp with
      | inl hpC => exact List.mem_append_left _ hpC
      | inr hpF => exact List.mem_append_right _ (hSub₁ p hpF)
    · intro p hp
      exact List.mem_append_right _ (hSubA p hp)
  | @arrayInit facts arrId elems next out hAv hNext ih =>
    intro facts₁ avail hSub₁ hSubA hOK
    obtain ⟨hFitOK, hOKnext⟩ := hOK
    obtain ⟨bits, hW, hAll⟩ := arrayInitFitOK_sound hFitOK
    have hFits : ∃ bits, artifact.toCtx.arrayBits arrId = some bits ∧
        ∀ e ∈ elems,
          (ArrProp.lt e (.const (2 ^ bits)) ∈ facts ∨
            ∃ src, e = .var src ∧ artifact.toCtx.scalarBits src = some bits) :=
      ⟨bits, hW, fun e he => by
        rcases hAll e he with hLt | hCopy
        · exact Or.inl (hSubA _ hLt)
        · exact Or.inr hCopy⟩
    refine .arrayInit (hAv := hAv) hFits (ih _ _ ?_ ?_ hOKnext)
    · intro p hp
      cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp' =>
        cases List.mem_append.mp hp' with
        | inl hpE => exact List.mem_cons_of_mem _ (List.mem_append_left _ hpE)
        | inr hpF =>
          exact List.mem_cons_of_mem _ (List.mem_append_right _
            (filterArrAvoidsArrs_subset hSub₁ p hpF))
    · intro p hp
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (filterArrAvoidsArrs_subset hSubA p hp))
  | @arrayRead facts dstId arrId idx next out hBound hNext ih =>
    intro facts₁ avail hSub₁ hSubA hOK
    obtain ⟨hW, hOKnext⟩ := hOK
    refine .arrayRead (hBound := hBound) (readWidthsOK_sound hW) (ih _ _ ?_ ?_ hOKnext)
    · intro p hp
      cases List.mem_append.mp hp with
      | inl hpEq => exact List.mem_append_left _ hpEq
      | inr hpF =>
        exact List.mem_append_right _ (filterArrAvoidsVars_subset
          (fun q hq => by
            cases List.mem_cons.mp hq with
            | inl hEq => subst hEq; exact List.mem_cons_self
            | inr hq' => exact List.mem_cons_of_mem _ (hSub₁ q hq')) p hpF)
    · intro p hp
      exact List.mem_append_right _ (filterArrAvoidsVars_subset
        (fun q hq => List.mem_cons_of_mem _ (hSubA q hq)) p hp)
  | @arrayWrite facts dst src idx value next out hNe hAvIdx hAvVal hBound hNext ih =>
    intro facts₁ avail hSub₁ hSubA hOK
    obtain ⟨hW, hFitOK, hOKnext⟩ := hOK
    obtain ⟨bits, hW2, hOr⟩ := arrayWriteFitOK_sound hFitOK
    have hFit : ∃ bits, artifact.toCtx.arrayBits dst = some bits ∧
        (ArrProp.lt value (.const (2 ^ bits)) ∈ facts ∨
          ∃ srcId, value = .var srcId ∧
            artifact.toCtx.scalarBits srcId = some bits) :=
      ⟨bits, hW2, by
        rcases hOr with hLt | hCopy
        · exact Or.inl (hSubA _ hLt)
        · exact Or.inr hCopy⟩
    refine .arrayWrite (hNe := hNe) (hAvIdx := hAvIdx) (hAvVal := hAvVal)
      (hBound := hBound) (arrayWidthsOK_sound hW) hFit (ih _ _ ?_ ?_ hOKnext)
    · intro p hp
      cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp1 =>
        cases List.mem_cons.mp hp1 with
        | inl hEq => subst hEq; exact List.mem_cons_of_mem _ (List.mem_cons_self)
        | inr hpF =>
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _
              (filterArrAvoidsArrs_subset
                (fun q hq => by
                  cases List.mem_cons.mp hq with
                  | inl hEq => subst hEq; exact List.mem_cons_self
                  | inr hq' => exact List.mem_cons_of_mem _ (hSub₁ q hq')) p hpF)))
    · intro p hp
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _
          (filterArrAvoidsArrs_subset
            (fun q hq => List.mem_cons_of_mem _ (hSubA q hq)) p hp)))
  | @arraySwap facts dst src i j next out hNe hAvI hAvJ hBoundI hBoundJ hNext ih =>
    intro facts₁ avail hSub₁ hSubA hOK
    obtain ⟨hW, hOKnext⟩ := hOK
    refine .arraySwap (hNe := hNe) (hAvI := hAvI) (hAvJ := hAvJ)
      (hBoundI := hBoundI) (hBoundJ := hBoundJ) (arrayWidthsOK_sound hW)
      (ih _ _ ?_ ?_ hOKnext)
    · intro p hp
      cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp1 =>
        cases List.mem_cons.mp hp1 with
        | inl hEq => subst hEq; exact List.mem_cons_of_mem _ (List.mem_cons_self)
        | inr hp2 =>
          cases List.mem_cons.mp hp2 with
          | inl hEq => subst hEq; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))
          | inr hp3 =>
            cases List.mem_cons.mp hp3 with
            | inl hEq => subst hEq; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
            | inr hpF =>
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (filterArrAvoidsArrs_subset
                    (fun q hq => by
                        cases List.mem_cons.mp hq with
                        | inl hEq => subst hEq; exact List.mem_cons_self
                        | inr hq1 =>
                          cases List.mem_cons.mp hq1 with
                          | inl hEq => subst hEq; exact List.mem_cons_of_mem _ List.mem_cons_self
                          | inr hq2 => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hSub₁ q hq2))) p hpF)))))
    · intro p hp
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (filterArrAvoidsArrs_subset
            (fun q hq => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (hSubA q hq))) p hp)))))
  | @arrayCopy facts dst src next out hNe hNext ih =>
    intro facts₁ avail hSub₁ hSubA hOK
    obtain ⟨hW, hOKnext⟩ := hOK
    refine .arrayCopy (hNe := hNe) (arrayWidthsOK_sound hW) (ih _ _ ?_ ?_ hOKnext)
    · intro p hp
      cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp1 =>
        cases List.mem_cons.mp hp1 with
        | inl hEq => subst hEq; exact List.mem_cons_of_mem _ (List.mem_cons_self)
        | inr hp2 =>
          cases List.mem_append.mp hp2 with
          | inl hpM =>
            obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hpM
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_map.mpr
                ⟨orig, filterArrAvoidsArrs_subset hSub₁ orig horig, rfl⟩)))
          | inr hpF =>
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (filterArrAvoidsArrs_subset hSub₁ p hpF)))
    · intro p hp
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (filterArrAvoidsArrs_subset hSubA p hp)))
  | @call facts callee scalarArgs arrayArgs resultId outputs pres posts body next out hCall hNext ih =>
    intro facts₁ avail hSub₁ hSubA hOK
    cases hFind : certs.find? (fun c => c.name == callee &&
        c.widths.scalarEntries == artifact.scalarEntries &&
        c.widths.arrayEntries == artifact.arrayEntries) with
    | none =>
      simp only [FlowOKs, hFind] at hOK
    | some cert =>
      have hFindP := List.find?_some hFind
      simp only [Bool.and_eq_true, beq_iff_eq] at hFindP
      have hScalarEntriesEq : cert.widths.scalarEntries = artifact.scalarEntries :=
        hFindP.1.2
      have hArrayEntriesEq : cert.widths.arrayEntries = artifact.arrayEntries :=
        hFindP.2
      have hWidthsEq : artifact.toCtx = cert.widths.toCtx :=
        (ArrWidthArtifact.toCtx_eq_of_entries_eq hScalarEntriesEq hArrayEntriesEq).symm
      have hCertMem : cert ∈ certs := List.mem_of_find?_eq_some hFind
      simp only [FlowOKs, hFind] at hOK
      obtain ⟨hShapeOK, hScalarOK, hArrOK, hOutOK, hResW, hResPost, hOKnext⟩ := hOK
      have hShape' := hShapeOK
      simp only [callShapeOK, Bool.and_eq_true, beq_iff_eq] at hShape'
      have hFlowEq : body = cert.flow :=
        hShape'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.symm
      have hReturns : cert.flow.returnsThroughVar cert.resultId = true :=
        hShape'.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hPreEq : pres = instantiateArrCallFacts scalarArgs arrayArgs cert.facts :=
        hShape'.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hPreSafe : arrCallPreSubstSafe scalarArgs arrayArgs cert.facts = true :=
        hShape'.1.1.1.1.1.1.1.1.1.1.2
      have hPreFrame : arrCallPreFrameSafe scalarArgs arrayArgs pres = true :=
        hShape'.1.1.1.1.1.1.1.1.1.2
      have hArgsSafe : arrCallArgsSafe scalarArgs arrayArgs = true :=
        hShape'.1.1.1.1.1.1.1.1.2
      have hPre : pres.all (proveArrPoint facts₁) = true := hShape'.2
      have hInputFacts := callInputState_facts_of_shape (cert := cert)
        hSub₁ hPreEq hPreSafe hPreFrame hArgsSafe hPre
      have hScalarMetaP : ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ scalarArgs → ∀ bits,
          artifact.toCtx.scalarBits id = some bits →
          (ArrProp.lt e (.const (2 ^ bits)) ∈ facts ∨
            ∃ src, e = .var src ∧ artifact.toCtx.scalarBits src = some bits) := by
        intro id e hMem bits hW
        rcases listScalarFitOK_sound hScalarOK id e hMem bits hW with hLt | hCopy
        · exact Or.inl (hSubA _ hLt)
        · exact Or.inr hCopy
      have hBodyPresP : ∀ (fuel : Nat) (st st' : ArrState) (result : Option Nat),
          (∀ f ∈ facts, f.Holds st) → WellTypedArrState artifact.toCtx st →
          body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) =
            some (st', result) → WellTypedArrState artifact.toCtx st' :=
        callBodyPres_of_calleeCertificate hWidthsEq
          (ArrAccepted.WidthContracts.of_metadata (hCertsOK cert hCertMem)) hFlowEq
          (fun st hv ht id e hMem bits hW => by
            rcases listScalarFitOK_sound hScalarOK id e hMem bits hW with
              hLt | ⟨src, rfl, hSrcW⟩
            · exact hv _ (hSubA _ hLt)
            · exact ht.1 src bits hSrcW)
          (arrayEqOK_sound hArrOK) hInputFacts
      have hResEq : artifact.toCtx.scalarBits resultId =
          artifact.toCtx.scalarBits cert.resultId := beq_iff_eq.mp hResW
      have hResultFitP : ∀ (fuel : Nat) (st st' : ArrState) (result : Nat),
          (∀ f ∈ facts, f.Holds st) →
          body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) =
            some (st', some result) →
          ∀ bits, artifact.toCtx.scalarBits resultId = some bits →
            fitsWidth bits result :=
        callResultFit_of_calleeCertificate hWidthsEq hFlowEq
          (fun fuel st st' r hr =>
            ArrFlow.runAux_return_through_var cert.resultId hReturns fuel st st' r hr)
          (fun bits hW => by rw [← hResEq]; exact hW)
          (fun bits hW => by
            cases hResBits : artifact.toCtx.scalarBits cert.resultId with
            | none => simp [hResBits] at hW
            | some rb =>
              have hBits : bits = rb :=
                (Option.some.inj (hResBits.symm.trans hW)).symm
              subst bits
              rw [hResBits] at hResPost
              exact hResPost)
          hInputFacts
      refine .call (hCall := hCall) (hNext := hNext) hScalarMetaP
        (arrayEqOK_sound hArrOK) (arrayEqOK_sound hOutOK) hBodyPresP hResultFitP
        (ih _ _ ?_ ?_ hOKnext)
      · intro p hp
        cases List.mem_append.mp hp with
        | inl hpP => exact List.mem_append_left _ hpP
        | inr hpF =>
          exact List.mem_append_right _
            (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSub₁) p hpF)
      · intro p hp
        exact List.mem_append_right _
          (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSubA) p hp)
  | @whileLoop facts guard invs measure body updates arrUpdates next outBody out hDec hMeasV hMeasA hSafe hInit hBody hPres hNext ihB ihNext =>
    intro facts₁ avail hSub₁ hSubA hOK
    obtain ⟨hScalarOK, hArrOK, hOKbody, hOKnext⟩ := hOK
    have hSubBody : ∀ p ∈ (guard :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts₁)),
        p ∈ (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) := by
      intro p hp
      cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp' =>
        cases List.mem_append.mp hp' with
        | inl hpI => exact List.mem_cons_of_mem _ (List.mem_append_left _ hpI)
        | inr hpF =>
          exact List.mem_cons_of_mem _ (List.mem_append_right _
            (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSub₁) p hpF))
    have hSubBodyA : ∀ p ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
        (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) avail),
        p ∈ (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) :=
      fun p hp => List.mem_cons_of_mem _ (List.mem_append_right _
        (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSubA) p hp))
    have hScalarMetaP : ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ updates → ∀ bits,
          artifact.toCtx.scalarBits id = some bits →
          (∃ src, e = .var src ∧ artifact.toCtx.scalarBits src = some bits) ∨
            ∀ outB, outBody = some outB →
              ArrProp.lt e (.const (2 ^ bits)) ∈ outB := by
      intro id e hMem bits hW
      rcases loopScalarFitOK_sound hScalarOK id e hMem bits hW with
        ⟨outB, hOutB, hLt⟩ | hCopy
      · refine Or.inr (fun outB' hOB => ?_)
        have hOutEq : outB = threadAvail
            (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) avail)) body :=
          (Option.some.inj hOutB).symm
        subst hOutEq
        exact threadAvail_subset_out hBody hOB _ hSubBodyA _ hLt
      · exact Or.inl hCopy
    have hSubNext₁ : ∀ p ∈ (.not guard :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts₁)),
        p ∈ (.not guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) := by
      intro p hp
      cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp' =>
        cases List.mem_append.mp hp' with
        | inl hpI => exact List.mem_cons_of_mem _ (List.mem_append_left _ hpI)
        | inr hpF =>
          exact List.mem_cons_of_mem _ (List.mem_append_right _
            (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSub₁) p hpF))
    have hSubNextA : ∀ p ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
        (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) avail),
        p ∈ (.not guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) :=
      fun p hp => List.mem_cons_of_mem _ (List.mem_append_right _
        (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSubA) p hp))
    exact .whileLoop (hDec := hDec) (hMeasV := hMeasV) (hMeasA := hMeasA)
      (hSafe := hSafe) (hInit := hInit) (hBody := hBody) (hPres := hPres)
      (hNext := hNext) hScalarMetaP (arrayEqOK_sound hArrOK)
      (ihB _ _ hSubBody hSubBodyA hOKbody) (ihNext _ _ hSubNext₁ hSubNextA hOKnext)
  | @forRange facts idx lo hi invs body updates arrUpdates next outBody out hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs hHiAvArrs hSafeInvs hEntry hInit hBody hPres hNext ihB ihNext =>
    intro facts₁ avail hSub₁ hSubA hOK
    obtain ⟨hIdxOK, hScalarOK, hArrOK, hOKbody, hOKnext⟩ := hOK
    have hSubBody : ∀ p ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts₁)),
        p ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)) := by
      intro p hp
      cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp1 =>
        cases List.mem_cons.mp hp1 with
        | inl hEq => subst hEq; exact List.mem_cons_of_mem _ List.mem_cons_self
        | inr hp' =>
          cases List.mem_append.mp hp' with
          | inl hpI => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ hpI))
          | inr hpF =>
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _
                (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSub₁) p hpF)))
    have hSubBodyA : ∀ p ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
        (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) avail),
        p ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)) :=
      fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _
          (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSubA) p hp)))
    have hIdxMetaP : ∀ bits, artifact.toCtx.scalarBits idx = some bits →
        (ArrProp.lt lo (.const (2 ^ bits)) ∈ facts ∨
          ∃ src, lo = .var src ∧ artifact.toCtx.scalarBits src = some bits) := by
      intro bits hW
      rcases idxFitOK_sound hIdxOK bits hW with hLt | hCopy
      · exact Or.inl (hSubA _ hLt)
      · exact Or.inr hCopy
    have hScalarMetaP : ∀ (id : Nat) (e : ArrExpr),
          (id, e) ∈ ((idx, .add (.var idx) (.const 1)) :: updates) → ∀ bits,
          artifact.toCtx.scalarBits id = some bits →
          (∃ src, e = .var src ∧ artifact.toCtx.scalarBits src = some bits) ∨
            ∀ outB, outBody = some outB →
              ArrProp.lt e (.const (2 ^ bits)) ∈ outB := by
      intro id e hMem bits hW
      rcases loopScalarFitOK_sound hScalarOK id e hMem bits hW with
        ⟨outB, hOutB, hLt⟩ | hCopy
      · refine Or.inr (fun outB' hOB => ?_)
        have hOutEq : outB = threadAvail
            (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) avail)) body :=
          (Option.some.inj hOutB).symm
        subst hOutEq
        exact threadAvail_subset_out hBody hOB _ hSubBodyA _ hLt
      · exact Or.inl hCopy
    have hSubNext₁ : ∀ p ∈ (.eq (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts₁)),
        p ∈ (.eq (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)) := by
      intro p hp
      cases List.mem_cons.mp hp with
      | inl hEq => subst hEq; exact List.mem_cons_self
      | inr hp' =>
        cases List.mem_append.mp hp' with
        | inl hpI => exact List.mem_cons_of_mem _ (List.mem_append_left _ hpI)
        | inr hpF =>
          exact List.mem_cons_of_mem _ (List.mem_append_right _
            (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSub₁) p hpF))
    have hSubNextA : ∀ p ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
        (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) avail),
        p ∈ (.eq (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)) :=
      fun p hp => List.mem_cons_of_mem _ (List.mem_append_right _
        (filterArrAvoidsArrs_subset (filterArrAvoidsVars_subset hSubA) p hp))
    exact .forRange (hIdxNotInBody := hIdxNotInBody) (hIdxNotInUpd := hIdxNotInUpd)
      (hLoAvVars := hLoAvVars) (hHiAvVars := hHiAvVars) (hLoAvArrs := hLoAvArrs)
      (hHiAvArrs := hHiAvArrs) (hSafeInvs := hSafeInvs) (hEntry := hEntry)
      (hInit := hInit) (hBody := hBody) (hPres := hPres) (hNext := hNext)
      hIdxMetaP hScalarMetaP (arrayEqOK_sound hArrOK)
      (ihB _ _ hSubBody hSubBodyA hOKbody) (ihNext _ _ hSubNext₁ hSubNextA hOKnext)

theorem ArrAccepted.bounds_and_asserts_safe
    {retEnsures : ArrExpr → List ArrProp} {facts : List ArrProp} {flow : ArrFlow}
    {out : Option (List ArrProp)} (acc : ArrAccepted retEnsures facts flow out)
    (fuel : Nat) (st : ArrState) (hValid : ∀ f ∈ facts, f.Holds st) :
    flow.runAux fuel st ≠ none :=
  (acc.safe_and_cont fuel st hValid).1

set_option maxHeartbeats 800000 in
theorem ArrAccepted.return_posts
    {posts : List ArrProp} {facts : List ArrProp} {flow : ArrFlow}
    {out : Option (List ArrProp)}
    (acc : ArrAccepted (fun _ => posts) facts flow out)
    (fuel : Nat) (st st' : ArrState) (result : Nat)
    (hValid : ∀ f ∈ facts, f.Holds st)
    (hRun : flow.runAux fuel st = some (st', some result)) :
    ∀ p ∈ posts, p.Holds st' := by
  induction acc generalizing fuel st st' result with
  | ret hRet =>
    simp only [ArrFlow.runAux] at hRun
    cases hRun
    intro p hp
    exact hRet p hp st hValid
  | cont => simp [ArrFlow.runAux] at hRun
  | unreachable hRef => exact False.elim (refuteArrFacts_sound _ st hRef hValid)
  | @bind facts id value next out hNext ih =>
    have hNextValid : ∀ f ∈
        (if value.avoidsVar id then [.eq (.var id) value] else []) ++ filterArrAvoidsVars [id] facts,
        f.Holds (updateEnv st.1 id (value.eval st), st.2) := by
      intro f hf
      rcases List.mem_append.mp hf with hEq | hFr
      · by_cases hAv : value.avoidsVar id = true
        · simp [hAv] at hEq
          rcases hEq with rfl
          simp only [ArrProp.Holds, ArrExpr.eval, updateEnv, ↓reduceIte]
          exact (ArrTerm.eval_congr_var.eval_congr_var_expr hAv
            (fun k hk => by simp [updateEnv, hk])).symm
        · simp [hAv] at hEq
      · exact filterArrAvoidsVars_holds hValid
          (fun k hk => by
            have hNe : k ≠ id := by simpa using hk
            simp only [updateEnv]; split <;> first | contradiction | rfl) f hFr
    have hRunNext : next.runAux fuel (updateEnv st.1 id (value.eval st), st.2) =
        some (st', some result) := by simpa [ArrFlow.runAux] using hRun
    exact ih fuel (updateEnv st.1 id (value.eval st), st.2) st' result hNextValid hRunNext
  | @branch facts guard yes no hDec hYes hNo ihY ihN =>
    simp only [ArrFlow.runAux] at hRun
    by_cases hG : guard.evalBool st = true
    · simp only [hG, ↓reduceIte] at hRun
      have hGuard : guard.Holds st := (ArrProp.evalBool_eq_true_iff guard st hDec).mp hG
      exact ihY fuel st st' result
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hGuard
          · exact hValid f hf) hRun
    · simp only [hG, Bool.false_eq_true, ↓reduceIte] at hRun
      have hGuard : (ArrProp.not guard).Holds st := by
        intro hH
        exact hG ((ArrProp.evalBool_eq_true_iff guard st hDec).mpr hH)
      exact ihN fuel st st' result
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hGuard
          · exact hValid f hf) hRun
  | @ifJoin facts guard yes no next outY outN out hDec hYes hNo hNext ihY ihN ihNext =>
    simp only [ArrFlow.runAux] at hRun
    by_cases hG : guard.evalBool st = true
    · simp only [hG, ↓reduceIte] at hRun
      have hGuard : guard.Holds st := (ArrProp.evalBool_eq_true_iff guard st hDec).mp hG
      have hYValid : ∀ f ∈ guard :: facts, f.Holds st := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hGuard
        · exact hValid f hf
      cases hRunY : yes.runAux fuel st with
      | none => simp [hRunY] at hRun
      | some p =>
        rcases p with ⟨stY, retY⟩
        cases retY with
        | some y =>
          have hYesRun : yes.runAux fuel st = some (stY, some y) := hRunY
          have hEq : (stY, some y) = (st', some result) := by
            simpa [hRunY] using hRun
          have hState : stY = st' := congrArg Prod.fst hEq
          intro p hp
          rw [← hState]
          exact ihY fuel st stY y hYValid hYesRun p hp
        | none =>
          have hSafeY := hYes.safe_and_cont fuel st hYValid
          obtain ⟨factsY, hOY, hFactsY⟩ := hSafeY.2 stY hRunY
          have ⟨hVarsY, hArrsY⟩ := ArrFlow.runAux_preserves_unassigned fuel st stY none yes hRunY
          have hRunNext : next.runAux fuel stY = some (st', some result) := by
            simpa [hRunY] using hRun
          have hNextValid : ∀ f ∈ joinArrFacts facts yes no outY outN, f.Holds stY :=
            joinArrFacts_holds_yes (outY := outY) (outN := outN) (fy := factsY)
              hOY hValid hFactsY hVarsY hArrsY
          exact ihNext fuel stY st' result hNextValid hRunNext
    · simp only [hG, Bool.false_eq_true, ↓reduceIte] at hRun
      have hGuard : (ArrProp.not guard).Holds st := by
        intro hH
        exact hG ((ArrProp.evalBool_eq_true_iff guard st hDec).mpr hH)
      have hNValid : ∀ f ∈ ArrProp.not guard :: facts, f.Holds st := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hGuard
        · exact hValid f hf
      cases hRunN : no.runAux fuel st with
      | none => simp [hRunN] at hRun
      | some p =>
        rcases p with ⟨stN, retN⟩
        cases retN with
        | some y =>
          have hNoRun : no.runAux fuel st = some (stN, some y) := hRunN
          have hEq : (stN, some y) = (st', some result) := by
            simpa [hRunN] using hRun
          have hState : stN = st' := congrArg Prod.fst hEq
          intro p hp
          rw [← hState]
          exact ihN fuel st stN y hNValid hNoRun p hp
        | none =>
          have hSafeN := hNo.safe_and_cont fuel st hNValid
          obtain ⟨factsN, hON, hFactsN⟩ := hSafeN.2 stN hRunN
          have ⟨hVarsN, hArrsN⟩ := ArrFlow.runAux_preserves_unassigned fuel st stN none no hRunN
          have hRunNext : next.runAux fuel stN = some (st', some result) := by
            simpa [hRunN] using hRun
          have hNextValid : ∀ f ∈ joinArrFacts facts yes no outY outN, f.Holds stN :=
            joinArrFacts_holds_no (outY := outY) (outN := outN) (fn_ := factsN)
              hON hValid hFactsN hVarsN hArrsN
          exact ihNext fuel stN st' result hNextValid hRunNext
  | @obligations facts goals next out hGoals hNext ih =>
    have hNextValid : ∀ f ∈ goals ++ facts, f.Holds st := by
      intro f hf
      rcases List.mem_append.mp hf with hG | hF
      · exact hGoals f hG st hValid
      · exact hValid f hF
    have hRunNext : next.runAux fuel st = some (st', some result) := by
      simpa [ArrFlow.runAux] using hRun
    exact ih fuel st st' result hNextValid hRunNext
  | @assert facts clauses next out hClauses hNext ih =>
    have hNextValid : ∀ f ∈ clauses ++ facts, f.Holds st := by
      intro f hf
      rcases List.mem_append.mp hf with hC | hF
      · exact proveArrPoint_sound _ _ st (hClauses f hC) hValid
      · exact hValid f hF
    have hRunNext : next.runAux fuel st = some (st', some result) := by
      simpa [ArrFlow.runAux] using hRun
    exact ih fuel st st' result hNextValid hRunNext
  | @arrayInit facts arrId elems next out hAv hNext ih =>
    simp only [ArrFlow.runAux] at hRun
    let vals := elems.map (·.eval st)
    let av : ArrVal := { len := vals.length, data := fun k => vals[k]?.getD 0 }
    let st'Init := (st.1, updateArrEnv st.2 arrId av)
    have hNextValid : ∀ f ∈ (.eq (.arrLen arrId) (.const elems.length) ::
        (elems.zipIdx.map fun (e, i) => ArrProp.eq (.select (.var arrId) (.const i)) e) ++
        filterArrAvoidsArrs [arrId] facts), f.Holds st'Init := by
      intro f hf
      rcases List.mem_cons.mp hf with hLen | hTail
      · subst f
        simp [ArrProp.Holds, ArrExpr.eval, st'Init, updateArrEnv, av, vals]
      · rcases List.mem_append.mp hTail with hElem | hFrame
        · obtain ⟨pair, hPair, hEq⟩ := List.mem_map.mp hElem
          rcases pair with ⟨e, i⟩
          cases hEq
          obtain ⟨hi, heq⟩ := List.mem_zipIdx' hPair
          have hElem : e ∈ elems := by rw [heq]; exact List.getElem_mem hi
          have hGet : av.data i = e.eval st := by simp [av, vals, hi, heq]
          have hExprAv := hAv e hElem
          have hEval : e.eval st'Init = e.eval st := by
            exact ArrTerm.eval_congr_arr.eval_congr_arr_expr hExprAv
              (fun a ha => by
                simp [updateArrEnv, ha])
          simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval]
          have hArr : (st'Init.2 arrId).data i = av.data i := by
            simp [st'Init, updateArrEnv]
          rw [hArr, hGet, hEval.symm]
        · exact filterArrAvoidsArrs_holds (facts := facts) (arrs := [arrId])
            (env := st.1) (ae1 := st.2) (ae2 := st'Init.2) hValid
            (fun a ha => by
              have hNe : a ≠ arrId := fun h => ha (by simp [h])
              simp [st'Init, updateArrEnv, hNe]) f hFrame
    have hRunNext : next.runAux fuel st'Init = some (st', some result) := by
      simpa [ArrFlow.runAux, st'Init, vals, av] using hRun
    exact ih fuel st'Init st' result hNextValid hRunNext
  | @arrayRead facts dstId arrId idx next out hBound hNext ih =>
    have hLt : idx.eval st < (st.2 arrId).len := proveArrPoint_sound _ _ st hBound hValid
    simp only [ArrFlow.runAux, hLt, ↓reduceIte] at hRun
    let stRead := (updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)), st.2)
    have hNextValid : ∀ f ∈
        ((if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
          filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)), f.Holds stRead := by
      intro f hf
      rcases List.mem_append.mp hf with hEq | hRest
      · by_cases hAv : idx.avoidsVar dstId = true
        · simp [hAv] at hEq
          rcases hEq with rfl
          have hIdx : idx.eval stRead = idx.eval st := by
            exact ArrTerm.eval_congr_var.eval_congr_var_expr hAv
              (fun k hk => by simp [updateEnv, hk])
          simp [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, stRead, updateEnv, hIdx]
        · simp [hAv] at hEq
      · exact filterArrAvoidsVars_holds (vars := [dstId])
          (env1 := st.1) (env2 := stRead.1) (aenv := st.2)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hF
            · exact hLt
            · exact hValid f hF)
          (fun k hk => by
            have hNe : k ≠ dstId := by simpa using hk
            simp [stRead, updateEnv, hNe]) f hRest
    have hRunNext : next.runAux fuel stRead = some (st', some result) := by
      simpa [ArrFlow.runAux, hLt, stRead] using hRun
    exact ih fuel stRead st' result hNextValid hRunNext
  | @arrayWrite facts dstArrId srcArrId idx val next out hNe hAvIdx hAvVal hBound hNext ih =>
    have hLt : idx.eval st < (st.2 srcArrId).len := proveArrPoint_sound _ _ st hBound hValid
    simp only [ArrFlow.runAux, hLt, ↓reduceIte] at hRun
    let stWrite := (st.1, updateArrEnv st.2 dstArrId ((st.2 srcArrId).write (idx.eval st) (val.eval st)))
    have hNextValid := arrayWrite_facts_holds hNe hAvIdx hAvVal hLt hValid
    have hRunNext : next.runAux fuel stWrite = some (st', some result) := by
      simpa [ArrFlow.runAux, hLt, stWrite] using hRun
    exact ih fuel stWrite st' result hNextValid hRunNext
  | @arraySwap facts dstArrId srcArrId i j next out hNe hAvI hAvJ hBoundI hBoundJ hNext ih =>
    have hLtI : i.eval st < (st.2 srcArrId).len := proveArrPoint_sound _ _ st hBoundI hValid
    have hLtJ : j.eval st < (st.2 srcArrId).len := proveArrPoint_sound _ _ st hBoundJ hValid
    simp only [ArrFlow.runAux, hLtI, hLtJ, Bool.and_self] at hRun
    let stSwap := (st.1, updateArrEnv st.2 dstArrId ((st.2 srcArrId).swap (i.eval st) (j.eval st)))
    have hNextValid := arraySwap_facts_holds hNe hAvI hAvJ hLtI hLtJ hValid
    have hRunNext : next.runAux fuel stSwap = some (st', some result) := by
      simpa [ArrFlow.runAux, hLtI, hLtJ, stSwap] using hRun
    exact ih fuel stSwap st' result hNextValid hRunNext
  | @arrayCopy facts dstArrId srcArrId next out hNe hNext ih =>
    simp only [ArrFlow.runAux] at hRun
    let aenv' := updateArrEnv st.2 dstArrId (st.2 srcArrId)
    let stCopy := (st.1, aenv')
    have hEqDst : aenv' dstArrId = aenv' srcArrId := by simp [aenv', updateArrEnv, hNe.symm]
    have hOther : ∀ k, k ∉ [dstArrId] → st.2 k = aenv' k := by
      intro k hk
      have hNe' : k ≠ dstArrId := fun h => hk (by simp [h])
      simp [aenv', updateArrEnv, hNe']
    have hNextValid : ∀ f ∈ (.perm dstArrId srcArrId ::
        .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
        ((filterArrAvoidsArrs [dstArrId] facts).map (substArrId srcArrId dstArrId)) ++
        filterArrAvoidsArrs [dstArrId] facts), f.Holds stCopy := by
      intro f hf
      rcases List.mem_cons.mp hf with hPerm | hTail
      · subst f
        simp only [ArrProp.Holds, stCopy, aenv', updateArrEnv, ↓reduceIte, hNe.symm]
        exact Array.Perm.refl _
      · rcases List.mem_cons.mp hTail with hLen | hTail'
        · subst f
          simp [ArrProp.Holds, ArrExpr.eval, stCopy, aenv', updateArrEnv, hNe.symm]
        · rcases List.mem_append.mp hTail' with hSub | hFr
          · obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hSub
            have hOrigH := filterArrAvoidsArrs_holds (arrs := [dstArrId])
              (env := st.1) (ae1 := st.2) (ae2 := aenv') hValid hOther orig hOrig
            exact (substArrId_holds srcArrId dstArrId orig stCopy hEqDst).mpr hOrigH
          · exact filterArrAvoidsArrs_holds (arrs := [dstArrId])
              (env := st.1) (ae1 := st.2) (ae2 := aenv') hValid hOther f hFr
    have hRunNext : next.runAux fuel stCopy = some (st', some result) := by
      simpa [ArrFlow.runAux, stCopy, aenv'] using hRun
    exact ih fuel stCopy st' result hNextValid hRunNext
  | @call facts callee scalarArgs arrayArgs resultId outputs pres posts body next out hCall hNext ih =>
    obtain ⟨callSt, hCallRun, hPost, hFrame⟩ := hCall fuel st hValid
    rw [ArrFlow.runAux_call, hCallRun] at hRun
    have hNextValid : ∀ f ∈ posts ++
        filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
          (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts),
        f.Holds callSt := by
      intro f hf
      rcases List.mem_append.mp hf with hPostMem | hFrameMem
      · exact hPost f hPostMem
      · exact hFrame f hFrameMem
    exact ih fuel callSt st' result hNextValid hRun
  | @whileLoop facts guard invs measure body updates arrUpdates next outBody out
      hDec hMeasV hMeasA hSafe hInit hBody hPres hNext ihB ihNext =>
    have hBodySafe : ∀ fuel st,
        (∀ f ∈ (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)), f.Holds st) →
        body.runAux fuel st ≠ none ∧
          (∀ st', body.runAux fuel st = some (st', none) →
            ∃ outFacts, outBody = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st') := by
      intro fuel st hV
      exact hBody.safe_and_cont fuel st hV
    have hNextSafe : ∀ fuel st,
        (∀ f ∈ (.not guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)), f.Holds st) →
        next.runAux fuel st ≠ none ∧
          (∀ st', next.runAux fuel st = some (st', none) →
            ∃ outFacts, out = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st') := by
      intro fuel st hV
      exact hNext.safe_and_cont fuel st hV
    have hLoop := whileLoop_safe_and_cont (fuel := fuel) (st := st)
      hDec hMeasV hMeasA hSafe hInit hPres hBodySafe hNextSafe hValid
    have hRunWhile : runArrWhile guard (body.runAux fuel) updates arrUpdates (measure.eval st + 1) st =
        some (st', some result) ∨ ∃ stEnd, runArrWhile guard (body.runAux fuel) updates arrUpdates
          (measure.eval st + 1) st = some (stEnd, none) ∧ next.runAux fuel stEnd = some (st', some result) := by
      simp only [ArrFlow.runAux] at hRun
      cases hW : runArrWhile guard (body.runAux fuel) updates arrUpdates (measure.eval st + 1) st with
      | none => simp [hW] at hRun
      | some p =>
        rcases p with ⟨stEnd, rEnd⟩
        cases rEnd with
        | some r => exact Or.inl (by simpa [hW] using hRun)
        | none => exact Or.inr ⟨stEnd, rfl, by simpa [hW] using hRun⟩
    rcases hRunWhile with hRet | ⟨stEnd, hExitRun, hRunNext⟩
    · rcases runArrWhile_return_inv hDec hMeasV hMeasA hSafe hInit hPres hBodySafe hValid hRet
        with ⟨stBody, hBodyRun, hBodyValid⟩
      exact ihB fuel stBody st' result hBodyValid hBodyRun
    · have hExit := hLoop.2.2 stEnd hExitRun
      have hNextValid : ∀ f ∈ .not guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts), f.Holds stEnd := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf1
        · exact hExit.1
        · rcases List.mem_append.mp hf1 with hI | hF
          · exact hExit.2.1 f hI
          · exact hExit.2.2 f hF
      exact ihNext fuel stEnd st' result hNextValid hRunNext
  | @forRange facts idx lo hi invs body updates arrUpdates next outBody out
      hIdxNotIn hIdxNotUpd hLoV hHiV hLoA hHiA hSafe hEntry hInit hBody hPres hNext ihB ihNext =>
    have hBodySafe : ∀ fuel st,
        (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)), f.Holds st) →
        body.runAux fuel st ≠ none ∧
          (∀ st', body.runAux fuel st = some (st', none) →
            ∃ outFacts, outBody = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st') := by
      intro fuel st hV
      exact hBody.safe_and_cont fuel st hV
    have hNextSafe : ∀ fuel st,
        (∀ f ∈ (.eq (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)), f.Holds st) →
        next.runAux fuel st ≠ none ∧
          (∀ st', next.runAux fuel st = some (st', none) →
            ∃ outFacts, out = some outFacts ∧ ∀ f ∈ outFacts, f.Holds st') := by
      intro fuel st hV
      exact hNext.safe_and_cont fuel st hV
    have hFor := forRange_safe_and_cont (fuel := fuel) (st := st)
      hIdxNotIn hIdxNotUpd hLoV hHiV hLoA hHiA hSafe hEntry hInit hPres hBodySafe hNextSafe hValid
    have hRunFor : runArrFor idx (body.runAux fuel) updates arrUpdates (hi.eval st - lo.eval st)
        (updateEnv st.1 idx (lo.eval st), st.2) = some (st', some result) ∨
      ∃ stEnd, runArrFor idx (body.runAux fuel) updates arrUpdates (hi.eval st - lo.eval st)
        (updateEnv st.1 idx (lo.eval st), st.2) = some (stEnd, none) ∧ next.runAux fuel stEnd = some (st', some result) := by
      simp only [ArrFlow.runAux] at hRun
      cases hF : runArrFor idx (body.runAux fuel) updates arrUpdates (hi.eval st - lo.eval st)
          (updateEnv st.1 idx (lo.eval st), st.2) with
      | none => simp [hF] at hRun
      | some p =>
        rcases p with ⟨stEnd, rEnd⟩
        cases rEnd with
        | some r => exact Or.inl (by simpa [hF] using hRun)
        | none => exact Or.inr ⟨stEnd, rfl, by simpa [hF] using hRun⟩
    rcases hRunFor with hRet | ⟨stEnd, hExitRun, hRunNext⟩
    · rcases runArrFor_return_inv hIdxNotIn hLoV hHiV hLoA hHiA hSafe hEntry hInit hPres
        hBodySafe hValid hRet with ⟨stBody, hBodyRun, hBodyValid⟩
      exact ihB fuel stBody st' result hBodyValid hBodyRun
    · have hExit := hFor.2.2 stEnd hExitRun
      have hNextValid : ∀ f ∈ .eq (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts), f.Holds stEnd := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf1
        · simp only [ArrProp.Holds, ArrExpr.eval]
          rw [hExit.1, hExit.2.1]
        · rcases List.mem_append.mp hf1 with hI | hF
          · exact hExit.2.2.1 f hI
          · exact hExit.2.2.2 f hF
      exact ihNext fuel stEnd st' result hNextValid hRunNext

end Aethel.PointCollections

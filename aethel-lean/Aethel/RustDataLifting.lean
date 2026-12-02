import Aethel.ProcMacroInterop

namespace Aethel.RustDataLifting

open Aethel Aethel.Core Aethel.RustFFI Aethel.RustComplexABI Aethel.ProcMacroInterop

/-!
## Observation-Driven Rust Data-Structure Lifting

Formalizes transparent Rust data-structure importing and layout lifting:
1. **Observation Classifier & Automatic Strategy Selection** (`RustObs`,
   `LiftStrategy`, `selectLiftStrategy_sound`): classifies how Rust code
   observes an imported struct (`closedOpaque`, `traitOnly`, `fieldProjected`,
   `cAbiPinned`) and selects the tightest sound representation (`bitPackedIso`,
   `permutedZeroPad`, `flatPinned`).
2. **Canonical Representation Isomorphism (`RepIso`)**: proves that bit-packed
   representations are bijective to logical Rust types and preserve `Eq`, `Hash`,
   and `Serialize`/`Deserialize` stream invariants, with an explicit
   counterexample showing why raw padded flat byte comparison breaks `Eq`.
3. **Alignment-Descending Permutation & Zero-Pad `Pod` Rescue**: proves
   `sortFieldsDescAlign` preserves field membership/count and witnesses a
   5-field struct rescued from 16 padding bytes (32B -> 16B) into `PodRecordValid`.
4. **Scoped Copy-In / Copy-Out Lens Simulation & Collection Interop**: proves
   that stack-allocated unpacked Lens shims simulate logical operations, preserve
   disjoint sibling fields, and route SoA/AoSoA collections via iterator adapters.
-/

/-! ## Part A: Observation Classifier & Strategy Selection -/

inductive RustObs where
  | closedOpaque
  | traitOnly
  | fieldProjected
  | cAbiPinned
  deriving Repr, DecidableEq

inductive LiftStrategy where
  | bitPackedIso
  | permutedZeroPad
  | flatPinned
  deriving Repr, DecidableEq

def selectLiftStrategy (obs : RustObs) (supportsPacked : Bool) : LiftStrategy :=
  match obs with
  | .closedOpaque | .traitOnly =>
    if supportsPacked then .bitPackedIso else .permutedZeroPad
  | .fieldProjected => .permutedZeroPad
  | .cAbiPinned => .flatPinned

def StrategyValidForObs : LiftStrategy → RustObs → Prop
  | .bitPackedIso, .closedOpaque => True
  | .bitPackedIso, .traitOnly => True
  | .bitPackedIso, .fieldProjected => False
  | .bitPackedIso, .cAbiPinned => False
  | .permutedZeroPad, .closedOpaque => True
  | .permutedZeroPad, .traitOnly => True
  | .permutedZeroPad, .fieldProjected => True
  | .permutedZeroPad, .cAbiPinned => False
  | .flatPinned, _ => True

theorem selectLiftStrategy_sound (obs : RustObs) (supportsPacked : Bool) :
    StrategyValidForObs (selectLiftStrategy obs supportsPacked) obs := by
  cases obs <;> cases supportsPacked <;> simp [selectLiftStrategy, StrategyValidForObs]

/-! ## Part B: Canonical Representation Isomorphism (`RepIso`) -/

structure RepIso (L R : Type) where
  toRep : L → R
  fromRep : R → L
  left_inv : ∀ x, fromRep (toRep x) = x
  right_inv : ∀ y, toRep (fromRep y) = y

def rustBoolIsoU1 : RepIso Bool (BitVec 1) where
  toRep b := if b then 1#1 else 0#1
  fromRep v := v == 1#1
  left_inv b := by cases b <;> decide
  right_inv v := by
    rcases v with ⟨n, hn⟩
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> decide +revert

abbrev CanonicalOptBoolBits := { v : BitVec 2 // v ≠ 3#2 }

def rustOptionBoolIsoU2 : RepIso (Option Bool) CanonicalOptBoolBits where
  toRep
    | none => ⟨0#2, by decide⟩
    | some false => ⟨1#2, by decide⟩
    | some true => ⟨2#2, by decide⟩
  fromRep v :=
    if v.1 == 1#2 then some false
    else if v.1 == 2#2 then some true
    else none
  left_inv x := by
    cases x with
    | none => decide
    | some b => cases b <;> decide
  right_inv v := by
    rcases v with ⟨⟨n, hn⟩, hne⟩
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · decide +revert
    · decide +revert
    · decide +revert
    · exact absurd rfl hne

def rustEnumIsoBitVec (w : Nat) : RepIso (Fin (2 ^ w)) (BitVec w) where
  toRep f := BitVec.ofNat w f.val
  fromRep b := ⟨b.toNat, b.isLt⟩
  left_inv f := by
    ext
    simp
  right_inv b := by
    apply BitVec.eq_of_toNat_eq
    simp

def RepIso.prod {L₁ R₁ L₂ R₂ : Type} (i₁ : RepIso L₁ R₁) (i₂ : RepIso L₂ R₂) :
    RepIso (L₁ × L₂) (R₁ × R₂) where
  toRep p := (i₁.toRep p.1, i₂.toRep p.2)
  fromRep q := (i₁.fromRep q.1, i₂.fromRep q.2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp [i₁.left_inv, i₂.left_inv]
  right_inv q := by
    rcases q with ⟨a, b⟩
    simp [i₁.right_inv, i₂.right_inv]

theorem canonical_eq_iff {L R : Type} (iso : RepIso L R) (a b : L) :
    iso.toRep a = iso.toRep b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg iso.fromRep h
    simpa [iso.left_inv] using h'
  · intro h
    subst h
    rfl

theorem canonical_hash_coherent {L R H : Type} (iso : RepIso L R) (hashL : L → H) (a b : L) :
    (fun r => hashL (iso.fromRep r)) (iso.toRep a) =
      (fun r => hashL (iso.fromRep r)) (iso.toRep b) ↔
    hashL a = hashL b := by
  simp [iso.left_inv]

theorem serde_stream_invariant {L R S : Type} (iso : RepIso L R)
    (encL : L → S) (decL : S → Option L)
    (hRound : ∀ x, decL (encL x) = some x) :
    ∀ r : R, Option.map iso.toRep (decL (encL (iso.fromRep r))) = some r := by
  intro r
  rw [hRound (iso.fromRep r)]
  simp [iso.right_inv]

structure PaddedFlatBytes where
  tag : UInt8
  pad : UInt8
  val : UInt16
  deriving Repr, DecidableEq

def paddedLogical (p : PaddedFlatBytes) : UInt8 × UInt16 := (p.tag, p.val)

theorem padded_flat_raw_eq_counterexample :
    ∃ a b : PaddedFlatBytes, paddedLogical a = paddedLogical b ∧ a ≠ b := by
  refine ⟨⟨1, 0, 42⟩, ⟨1, 0xff, 42⟩, rfl, ?_⟩
  decide

/-! ## Part C: Alignment-Descending Permutation & Zero-Pad `Pod` Rescue -/

structure NamedFlatField where
  name : String
  spec : FlatFieldSpec
  deriving Repr

def insertDescAlign (f : NamedFlatField) : List NamedFlatField → List NamedFlatField
  | [] => [f]
  | g :: rest =>
    if f.spec.alignment ≥ g.spec.alignment then f :: g :: rest
    else g :: insertDescAlign f rest

def sortFieldsDescAlign : List NamedFlatField → List NamedFlatField
  | [] => []
  | f :: rest => insertDescAlign f (sortFieldsDescAlign rest)

private theorem insertDescAlign_length (f : NamedFlatField) (xs : List NamedFlatField) :
    (insertDescAlign f xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons g rest ih =>
    simp only [insertDescAlign]
    split <;> simp [ih]

theorem sortFieldsDescAlign_length (xs : List NamedFlatField) :
    (sortFieldsDescAlign xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons f rest ih =>
    simp [sortFieldsDescAlign, insertDescAlign_length, ih]

private theorem mem_insertDescAlign_iff (f x : NamedFlatField) (xs : List NamedFlatField) :
    x ∈ insertDescAlign f xs ↔ x = f ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertDescAlign]
  | cons g rest ih =>
    simp only [insertDescAlign]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      simp only [or_left_comm]

theorem sortFieldsDescAlign_mem_iff (x : NamedFlatField) (xs : List NamedFlatField) :
    x ∈ sortFieldsDescAlign xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortFieldsDescAlign]
  | cons f rest ih =>
    simp [sortFieldsDescAlign, mem_insertDescAlign_iff, ih]

private def mkSpec (sz al : Nat) (hSz : 0 < sz) (hAl : 0 < al)
    (hPow : al.isPowerOfTwo) (hMod : sz % al = 0) : FlatFieldSpec :=
  ⟨sz, al, hSz, hAl, hPow, hMod⟩

private def fU8a : NamedFlatField :=
  ⟨"a", mkSpec 1 1 (by decide) (by decide) (by decide) (by decide)⟩
private def fU64b : NamedFlatField :=
  ⟨"b", mkSpec 8 8 (by decide) (by decide) (by decide) (by decide)⟩
private def fU8c : NamedFlatField :=
  ⟨"c", mkSpec 1 1 (by decide) (by decide) (by decide) (by decide)⟩
private def fU32d : NamedFlatField :=
  ⟨"d", mkSpec 4 4 (by decide) (by decide) (by decide) (by decide)⟩
private def fU16e : NamedFlatField :=
  ⟨"e", mkSpec 2 2 (by decide) (by decide) (by decide) (by decide)⟩

private def unalignedFiveFields : List NamedFlatField :=
  [fU8a, fU64b, fU8c, fU32d, fU16e]

theorem pod_rescue_witness :
    let orig := unalignedFiveFields.map (·.spec)
    let sorted := (sortFieldsDescAlign unalignedFiveFields).map (·.spec)
    (planFlatStruct orig).size = 32 ∧
    (planFlatStruct sorted).size = 16 ∧
    ¬ PodRecordValid orig true ∧
    PodRecordValid sorted true := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro h
    rcases h with ⟨_, _, hEq⟩
    revert hEq
    decide
  · exact ⟨by decide, by decide, by decide⟩

theorem cAbiPinned_forbids_permutation_counterexample :
    ¬ StrategyValidForObs .permutedZeroPad .cAbiPinned := by
  simp [StrategyValidForObs]

/-! ## Part D: Scoped Copy-In / Copy-Out Lens Simulation & Collection Interop -/

structure Lens (S A : Type) where
  get : S → A
  put : S → A → S
  put_get : ∀ s a, get (put s a) = a
  get_put : ∀ s, put s (get s) = s
  put_put : ∀ s a₁ a₂, put (put s a₁) a₂ = put s a₂

def runLensBracket {S A : Type} (L : Lens S A) (f : A → A) (s : S) : S :=
  L.put s (f (L.get s))

theorem lensBracket_simulates_logical {S A B : Type}
    (L : Lens S A) (iso : RepIso A B)
    (f : A → A) (g : B → B)
    (hSim : ∀ a, iso.toRep (f a) = g (iso.toRep a))
    (s : S) :
    iso.toRep (L.get (runLensBracket L f s)) = g (iso.toRep (L.get s)) := by
  simp [runLensBracket, L.put_get, hSim]

def DisjointLenses {S A₁ A₂ : Type} (L₁ : Lens S A₁) (L₂ : Lens S A₂) : Prop :=
  (∀ s a₁, L₂.get (L₁.put s a₁) = L₂.get s) ∧
  (∀ s a₂, L₁.get (L₂.put s a₂) = L₁.get s)

theorem lensBracket_preserves_disjoint_leaf {S A₁ A₂ : Type}
    (L₁ : Lens S A₁) (L₂ : Lens S A₂)
    (hDisj : DisjointLenses L₁ L₂) (f : A₁ → A₁) (s : S) :
    L₂.get (runLensBracket L₁ f s) = L₂.get s := by
  exact hDisj.1 s (f (L₁.get s))

inductive CollectionInteropLayout where
  | packedSlice
  | soaIter
  | aosoaTileIter
  deriving Repr, DecidableEq

def selectCollectionInteropLayout (isSoA isAoSoA : Bool) (_strategy : LiftStrategy) :
    CollectionInteropLayout :=
  if isAoSoA then .aosoaTileIter
  else if isSoA then .soaIter
  else .packedSlice

def CollectionInteropValid (isSoA isAoSoA : Bool) : CollectionInteropLayout → Prop
  | .packedSlice => isSoA = false ∧ isAoSoA = false
  | .soaIter => isSoA = true ∧ isAoSoA = false
  | .aosoaTileIter => isAoSoA = true

theorem selectCollectionInteropLayout_valid (isSoA isAoSoA : Bool) (strategy : LiftStrategy) :
    CollectionInteropValid isSoA isAoSoA (selectCollectionInteropLayout isSoA isAoSoA strategy) := by
  cases isAoSoA <;> cases isSoA <;> simp [selectCollectionInteropLayout, CollectionInteropValid]

end Aethel.RustDataLifting

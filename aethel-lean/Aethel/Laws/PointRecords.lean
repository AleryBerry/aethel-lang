import Aethel.Laws.PointScalars
import Aethel.Source.SourceLaws
import Aethel.Layout.RecordInvariant

namespace Aethel.PointRecords

open PointLaws LawAutoProver

/-- A checked observation of a logical byte field. Stored padding and field
    offsets do not enter the predicate semantics. -/
structure Field (row : RecordInvariant.Record) where
  name : String
  value : UInt8
  reads : row.lookup name = some value

/-- Compare two fields, which may come from different record versions. -/
def checkComparison (op : PointLaws.Comparison) {before after : RecordInvariant.Record}
    (left : Field before) (right : Field after) : Bool :=
  let lhs : Scalar .u8 := .literal (BitVec.ofNat 8 left.value.toNat)
  let rhs : Scalar .u8 := .literal (BitVec.ofNat 8 right.value.toNat)
  PointLaws.checkComparison op lhs rhs []

theorem checkComparison_sound (op : PointLaws.Comparison) {before after : RecordInvariant.Record}
    (left : Field before) (right : Field after)
    (accepted : checkComparison op left right = true) :
    ∃ l r, before.lookup left.name = some l ∧ after.lookup right.name = some r ∧
      op.Holds l.toNat r.toNat := by
  let env : ScalarEnv .u8 := fun _ => 0
  obtain ⟨l, r, el, er, holds⟩ :=
    PointLaws.checkComparison_sound op
      (.literal (BitVec.ofNat 8 left.value.toNat) : Scalar .u8)
      (.literal (BitVec.ofNat 8 right.value.toNat)) [] env accepted (by simp)
  simp only [Scalar.eval] at el er
  have el' := Option.some.inj el
  have er' := Option.some.inj er
  subst l
  subst r
  refine ⟨left.value, right.value, left.reads, right.reads, ?_⟩
  change op.Holds (left.value.toNat % 256) (right.value.toNat % 256) at holds
  rw [Nat.mod_eq_of_lt left.value.toNat_lt, Nat.mod_eq_of_lt right.value.toNat_lt] at holds
  exact holds

open SourceVerification

/-- Compare values obtained through the existing byte-machine accessors.
    The two snapshots are read independently. Proof checks discard the
    observation states and therefore do not execute runtime reads. -/
def checkByteOperands (op : PointLaws.Comparison) (left right : ByteOperand Place)
    (depth : Nat) (before after : Core.State) : Bool :=
  match left.read depth before, right.read depth after with
  | some (l, _), some (r, _) =>
    (op.symbolic (.const l.toNat) (.const r.toNat)).evalBool (fun _ => 0)
  | _, _ => false

theorem checkByteOperands_sound (op : PointLaws.Comparison) (left right : ByteOperand Place)
    (depth : Nat) (before after : Core.State)
    (accepted : checkByteOperands op left right depth before after = true) :
    ∃ l r leftSteps rightSteps leftFinal rightFinal,
      ByteOperand.Observes depth left before l leftSteps leftFinal ∧
      ByteOperand.Observes depth right after r rightSteps rightFinal ∧
      op.Holds l.toNat r.toNat := by
  unfold checkByteOperands at accepted
  split at accepted
  · rename_i l lFinal r rFinal hL hR
    obtain ⟨lSteps, lRead⟩ := ByteOperand.read_correct.mp hL
    obtain ⟨rSteps, rRead⟩ := ByteOperand.read_correct.mp hR
    refine ⟨l, r, lSteps, rSteps, lFinal, rFinal, lRead, rRead, ?_⟩
    exact (op.symbolic_holds _ _ _).mp ((LawProp.evalBool_eq_true_iff _ _).mp accepted)
  · contradiction

/-- A comparison retains the source paths and evidence that each resolves to
    its declared slot in the admitted record MIR. -/
structure BoundComparison (mir : SourceMIR) (root : String) where
  operation : PointLaws.Comparison
  leftPath : FieldPath
  rightPath : FieldPath
  left : BoundLawField mir root leftPath
  right : BoundLawField mir root rightPath

def bindComparison {input : String} (verified : Verified input)
    (operation : PointLaws.Comparison) (left right : FieldPath) :
    Except ReturnLawError (BoundComparison verified.mir verified.source.currentRoot) := do
  let l ← bindLawField verified verified.source.currentRoot left
  let r ← bindLawField verified verified.source.currentRoot right
  return ⟨operation, left, right, l, r⟩

def BoundComparison.check {mir : SourceMIR} {root : String}
    (comparison : BoundComparison mir root) (before after : Core.State) : Bool :=
  checkByteOperands comparison.operation (.place (.field comparison.left.index))
    (.place (.field comparison.right.index)) 0 before after

theorem BoundComparison.check_sound {mir : SourceMIR} {root : String}
    (comparison : BoundComparison mir root) (before after : Core.State)
    (accepted : comparison.check before after = true) :
    ∃ l r leftSteps rightSteps leftFinal rightFinal,
      ByteOperand.Observes 0 (.place (.field comparison.left.index)) before l leftSteps leftFinal ∧
      ByteOperand.Observes 0 (.place (.field comparison.right.index)) after r rightSteps rightFinal ∧
      comparison.operation.Holds l.toNat r.toNat :=
  checkByteOperands_sound comparison.operation _ _ 0 before after accepted

inductive SnapshotAt where
  | entry
  | current

def SnapshotAt.select (entry current : Core.State) : SnapshotAt → Core.State
  | .entry => entry
  | .current => current

/-- Proof sites between record operations. Runtime operations come from the
    existing record MIR. A proof site selects which record version to read. -/
inductive RecordFlow (mir : SourceMIR) (root : String) where
  | done
  | write (target : Place) (value : UInt8) (next : RecordFlow mir root)
  | runtime (operation : Operations) (next : RecordFlow mir root)
  | assertion (comparison : BoundComparison mir root) (left right : SnapshotAt)
      (next : RecordFlow mir root)

def RecordFlow.erase : RecordFlow mir root → Operations
  | .done => .done
  | .write target value next => .assign target value next.erase
  | .runtime operation next => .sequence operation next.erase
  | .assertion _ _ _ next => next.erase

/-- The state at each site comes from the actual prefix, independent of the
    comparison checker. -/
def RecordFlow.Holds (entry current : Core.State) : RecordFlow mir root → Prop
  | .done => True
  | .write target value next =>
    ∃ after, target.runWrite 0 current value = some after ∧ next.Holds entry after
  | .runtime operation next =>
    ∃ after, operation.run 0 current = some after ∧ next.Holds entry after
  | .assertion comparison left right next =>
    (∃ l r leftSteps rightSteps leftFinal rightFinal,
      ByteOperand.Observes 0 (.place (.field comparison.left.index))
        (left.select entry current) l leftSteps leftFinal ∧
      ByteOperand.Observes 0 (.place (.field comparison.right.index))
        (right.select entry current) r rightSteps rightFinal ∧
      comparison.operation.Holds l.toNat r.toNat) ∧ next.Holds entry current

def RecordFlow.check (entry current : Core.State) : RecordFlow mir root → Option Core.State
  | .done => some current
  | .write target value next => do
    let after ← target.runWrite 0 current value
    next.check entry after
  | .runtime operation next => do
    let after ← operation.run 0 current
    next.check entry after
  | .assertion comparison left right next =>
    if comparison.check (left.select entry current) (right.select entry current) then
      next.check entry current
    else none

theorem RecordFlow.check_sound (flow : RecordFlow mir root) (entry current final : Core.State)
    (accepted : flow.check entry current = some final) :
    flow.Holds entry current ∧ flow.erase.run 0 current = some final := by
  induction flow generalizing current with
  | done => exact ⟨trivial, accepted⟩
  | write target value next ih =>
    obtain ⟨after, stepped, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨holds, erased⟩ := ih after rest
    refine ⟨⟨after, stepped, holds⟩, ?_⟩
    simp [RecordFlow.erase, Operations.run, stepped, erased]
  | runtime operation next ih =>
    obtain ⟨after, stepped, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨holds, erased⟩ := ih after rest
    refine ⟨⟨after, stepped, holds⟩, ?_⟩
    simp [RecordFlow.erase, Operations.run, stepped, erased]
  | assertion comparison left right next ih =>
    unfold RecordFlow.check at accepted
    split at accepted
    · rename_i checked
      obtain ⟨holds, erased⟩ := ih current accepted
      exact ⟨⟨comparison.check_sound _ _ checked, holds⟩, erased⟩
    · contradiction

/-- The assertion-annotated flow must erase to the same body that the
    record checker admitted. Initialization comes from that same MIR. -/
structure CheckedRecordFlow {input : String} (verified : Verified input)
    (flow : RecordFlow verified.mir verified.source.currentRoot) where
  matchesBody : flow.erase = verified.mir.body
  entry : Core.State
  final : Core.State
  initialized : Core.run {} verified.mir.entry = some entry
  accepted : flow.check entry entry = some final

def checkRecordFlow {input : String} (verified : Verified input)
    (flow : RecordFlow verified.mir verified.source.currentRoot) :
    Except String (CheckedRecordFlow verified flow) := do
  if matched : flow.erase = verified.mir.body then
    match initialized : Core.run {} verified.mir.entry with
    | none => throw "record initialization failed"
    | some entry =>
      match accepted : flow.check entry entry with
      | none => throw "record operation or proof assertion failed"
      | some final => return ⟨matched, entry, final, initialized, accepted⟩
  else throw "erased proof flow differs from admitted record MIR"

theorem CheckedRecordFlow.sound {input : String} {verified : Verified input}
    {flow : RecordFlow verified.mir verified.source.currentRoot}
    (checked : CheckedRecordFlow verified flow) :
    flow.Holds checked.entry checked.entry ∧
      verified.mir.body.run 0 checked.entry = some checked.final := by
  obtain ⟨holds, executed⟩ := flow.check_sound checked.entry checked.entry checked.final checked.accepted
  exact ⟨holds, checked.matchesBody ▸ executed⟩

private def checksWrite (value : UInt8) : Bool := Id.run do
  let text := "type Unit { hp: u8, } fn main() -> u8 { let mut unit = Unit { hp: 10, }; unit.hp = 5; unit.hp }"
  let .ok verified := verify text | return false
  let path : FieldPath := ⟨"unit", "hp"⟩
  let .ok bound := bindComparison verified .le path path | return false
  let flow := RecordFlow.write (.field 0) value (.assertion bound .current .entry .done)
  return (checkRecordFlow verified flow).isOk

#guard checksWrite 5
#guard !checksWrite 6

end Aethel.PointRecords

import Aethel.Source.SourceTraitResolution
import Aethel.Source.SourceSyntax

namespace Aethel.TraitResolution

open Lean
open SourceVerification (Comparison)

def eqTrait : Nat := 0
def ordTrait : Nat := 1

def comparisonSupers : Superclasses := [(ordTrait, eqTrait)]

def comparisonKinds : Kinds where
  constructorKind := fun _ => none
  traitKinds := fun id =>
    if id == eqTrait || id == ordTrait then some [.type] else none
  variableKind := fun id => if id == 0 then some .type else none

/-- Two-parameter, rank-one comparison fragment. Slots refer to source parameter order. -/
structure ComparisonOperation where
  function : String
  comparison : Comparison
  leftSlot : Nat
  rightSlot : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

structure ComparisonSource where
  operation : ComparisonOperation
  application : Application
  deriving Repr

structure ComparisonArtifact where
  operation : ComparisonOperation
  dictionaries : SelectionArtifact
  deriving Repr, ToJson, FromJson

private def parseComparison : String → Except String Comparison
  | "==" => .ok .equal
  | "!=" => .ok .unequal
  | "<" => .ok .less
  | "<=" => .ok .lessEqual
  | ">" => .ok .greater
  | ">=" => .ok .greaterEqual
  | _ => .error "expected comparison operator"

private def requiredTrait : Comparison → Nat
  | .equal | .unequal => eqTrait
  | _ => ordTrait

private def typeParameter (name : String) : Bool :=
  match name.toList with
  | [letter] => 'a' ≤ letter && letter ≤ 'z'
  | _ => false

private def parameterSlot (first second name : String) : Except String Nat :=
  if name == first then .ok 0 else
    if name == second then .ok 1 else .error "comparison operand is not a parameter"

def elaborateComparison (source : String) : Except String ComparisonSource := do
  let ["fn", name, "(", first, ":", firstType, ",", second, ":", secondType, ")",
    "->", "bool", "with", constraint, "(", constraintType, ")", "{", left, op, right, "}"] :=
    SourceVerification.tokens source
    | throw "expected a generic function with one comparison and one constraint"
  unless [name, first, second].all (fun id => (SourceVerification.readName false [id]).isOk) &&
      first != second do
    throw "invalid comparison function or parameter names"
  unless typeParameter firstType && firstType == secondType && firstType == constraintType do
    throw "comparison parameters and constraint must use the same type variable"
  let givenTrait ← match constraint with
    | "Eq" => pure eqTrait
    | "Ord" => pure ordTrait
    | _ => throw "expected Eq or Ord constraint"
  let comparison ← parseComparison op
  let operation : ComparisonOperation :=
    ⟨name, comparison, ← parameterSlot first second left, ← parameterSlot first second right⟩
  let localGoal : Goal := ⟨givenTrait, [.variable 0]⟩
  let goal : Goal := ⟨requiredTrait comparison, [.variable 0]⟩
  return ⟨operation, ⟨0, goal, [localGoal], []⟩⟩

structure AdmittedComparison (source : String) where
  elaborated : ComparisonSource
  artifact : ComparisonArtifact
  selection : Selection
  sourceChecked : elaborateComparison source = .ok elaborated
  operationChecked : artifact.operation = elaborated.operation
  singleton : artifact.dictionaries.selections = [selection]
  dictionariesChecked : checkSelections comparisonKinds [] comparisonSupers
    [elaborated.application] artifact.dictionaries = true

private def admitComparison (source : String) (artifact : ComparisonArtifact) :
    Except String (AdmittedComparison source) := do
  match parsed : elaborateComparison source with
  | .error msg => throw msg
  | .ok elaborated =>
    if operation : artifact.operation = elaborated.operation then
      match singleton : artifact.dictionaries.selections with
      | [selection] =>
        if accepted : checkSelections comparisonKinds [] comparisonSupers
            [elaborated.application] artifact.dictionaries = true then
          return ⟨elaborated, artifact, selection, parsed, operation, singleton, accepted⟩
        else throw "comparison dictionary does not agree with source resolution"
      | _ => throw "expected exactly one comparison dictionary"
    else throw "comparison operation does not agree with source"

def checkComparisonText (source text : String) : Except String (AdmittedComparison source) := do
  admitComparison source (← (Json.parse text).bind fromJson?)

def comparisonArtifact (source : String) (evidence : Evidence) : Except String String := do
  let elaborated ← elaborateComparison source
  let artifact : ComparisonArtifact :=
    ⟨elaborated.operation, ⟨selectionVersion, [⟨elaborated.application.site, evidence⟩]⟩⟩
  let _ ← admitComparison source artifact
  return (toJson artifact).compress

def emitComparisonArtifact (source : String) : Except String String := do
  let elaborated ← elaborateComparison source
  let call := elaborated.application
  let some evidence := resolveKinded comparisonKinds [] call.locals call.scopes call.goal
    (superclasses := comparisonSupers) | throw "no comparison dictionary is available"
  return (toJson (ComparisonArtifact.mk elaborated.operation
    ⟨selectionVersion, [⟨call.site, evidence⟩]⟩)).compress

theorem AdmittedComparison.dictionaryDerives (admitted : AdmittedComparison source) :
    Derives [] admitted.elaborated.application.locals comparisonSupers
      admitted.elaborated.application.goal admitted.selection.evidence := by
  apply checkSelections_sound admitted.dictionariesChecked
  rw [admitted.singleton]
  exact List.mem_cons_self

end Aethel.TraitResolution

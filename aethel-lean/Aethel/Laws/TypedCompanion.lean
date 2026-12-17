import Aethel.Laws.TypedExpression
import Lean.Util.CollectAxioms

namespace Aethel.Laws.TypedExpression

open Aethel.PointPackage
open Aethel
open Aethel.Laws.TypedValues
open Aethel.StrictFloat

/-- A typed companion theorem remains attached to the exact source snapshot
and the goal reconstructed from that source. The snapshot string is part of
the evidence type, so a proof generated for another file cannot be reused. -/
structure FromTypedSource (source : String) (goal : TypedLawGoal) : Prop where
  proof : TypedLawGoal.Proof goal

/-- A source-bound proof and the admitted function produced from that same
goal travel together, so consumers cannot accidentally drop the source key. -/
structure TypedFunctionEvidence (source : String) where
  goal : TypedLawGoal
  sourceProof : FromTypedSource source goal
  admitted : AdmittedFunction

def TypedFunctionEvidence.consume (source : String) (goal : TypedLawGoal)
    (evidence : FromTypedSource source goal) : TypedFunctionEvidence source :=
  ⟨goal, evidence, admitTypedLaw goal evidence.proof⟩

/-- Consume only evidence indexed by the exact expected source key. -/
def consumeTypedFunctionEvidence (source : String)
    (evidence : List (TypedFunctionEvidence source)) : List AdmittedFunction :=
  evidence.map fun item => item.admitted

private def typedSnapshotKey (source : String) : String :=
  (Lean.toJson ({ version := 1, entry := "typed", modules := [({ key := "typed", source } : Source)] } : Snapshot)).compress

def checkedTypedLawGoals (source : Source) : Except String (List TypedLawGoal) := do
  let declarations ← source.typedDeclarations
  unless declarations.any (fun declaration =>
      match declaration with
      | .function _ => true
      | .record _ => false) do
    throw "typed proof source contains no function declarations"
  source.unresolvedTypedLawGoals

private def tyTerm : Ty → String
  | .bool => "Aethel.Laws.TypedValues.Ty.bool"
  | .integer (.unsigned width) =>
      s!"Aethel.Laws.TypedValues.Ty.integer (Aethel.IntegerType.unsigned ⟨{width.bits}, by decide, by decide⟩)"
  | .integer (.signed width) =>
      s!"Aethel.Laws.TypedValues.Ty.integer (Aethel.IntegerType.signed ⟨{width.bits}, by decide, by decide⟩)"
  | .strictFloat .f32 => "Aethel.Laws.TypedValues.Ty.strictFloat Aethel.StrictFloat.Kind.f32"
  | .strictFloat .f64 => "Aethel.Laws.TypedValues.Ty.strictFloat Aethel.StrictFloat.Kind.f64"
  | .record fields =>
      s!"Aethel.Laws.TypedValues.Ty.record [{String.intercalate ", " (fields.map tyTerm)}]"
  | .option element => s!"Aethel.Laws.TypedValues.Ty.option ({tyTerm element})"
  | .result ok error => s!"Aethel.Laws.TypedValues.Ty.result ({tyTerm ok}) ({tyTerm error})"
  | .array element => s!"Aethel.Laws.TypedValues.Ty.array ({tyTerm element})"
  | .slice element => s!"Aethel.Laws.TypedValues.Ty.slice ({tyTerm element})"

private def rawTerm : RawValue → String
  | .bool value => s!"Aethel.Laws.TypedValues.RawValue.bool {value}"
  | .integer (.unsigned width) value =>
      s!"Aethel.Laws.TypedValues.RawValue.integer (Aethel.IntegerType.unsigned ⟨{width.bits}, by decide, by decide⟩) {reprStr value}"
  | .integer (.signed width) value =>
      s!"Aethel.Laws.TypedValues.RawValue.integer (Aethel.IntegerType.signed ⟨{width.bits}, by decide, by decide⟩) {reprStr value}"
  | .strictFloat kind bits =>
      let kindTerm := if kind == .f32 then "Aethel.StrictFloat.Kind.f32" else "Aethel.StrictFloat.Kind.f64"
      s!"Aethel.Laws.TypedValues.RawValue.strictFloat {kindTerm} (BitVec.ofNat ({kindTerm}.format.numBits) {bits.toNat})"
  | .record fields =>
      s!"Aethel.Laws.TypedValues.RawValue.record [{String.intercalate ", " (fields.map rawTerm)}]"
  | .none => "Aethel.Laws.TypedValues.RawValue.none"
  | .some value => s!"Aethel.Laws.TypedValues.RawValue.some ({rawTerm value})"
  | .ok value => s!"Aethel.Laws.TypedValues.RawValue.ok ({rawTerm value})"
  | .error value => s!"Aethel.Laws.TypedValues.RawValue.error ({rawTerm value})"
  | .array values =>
      s!"Aethel.Laws.TypedValues.RawValue.array [{String.intercalate ", " (values.map rawTerm)}]"
  | .slice values =>
      s!"Aethel.Laws.TypedValues.RawValue.slice [{String.intercalate ", " (values.map rawTerm)}]"

private partial def exprTerm {ty : Ty} : Expr ty → String
  | .variable variableType name =>
      s!"Aethel.Laws.TypedExpression.Expr.variable ({tyTerm variableType}) {reprStr name}"
  | @Expr.value valueType value =>
      let valueTypeTerm := tyTerm valueType
      let raw := rawTerm value.val
      s!"Aethel.Laws.TypedExpression.Expr.value (show Aethel.Laws.TypedValues.Value ({valueTypeTerm}) from ⟨{raw}, Aethel.Laws.TypedValues.validateFuel_sound ({valueTypeTerm}.depth + 1) ({valueTypeTerm}) ({raw}) (by decide)⟩)"
  | .none element => s!"Aethel.Laws.TypedExpression.Expr.none ({tyTerm element})"
  | .some inner => s!"Aethel.Laws.TypedExpression.Expr.some ({exprTerm inner})"
  | .ok inner => s!"Aethel.Laws.TypedExpression.Expr.ok ({exprTerm inner})"
  | .error inner => s!"Aethel.Laws.TypedExpression.Expr.error ({exprTerm inner})"
  | .boolNot inner => s!"Aethel.Laws.TypedExpression.Expr.boolNot ({exprTerm inner})"
  | @Expr.project fields index _ inner =>
      s!"Aethel.Laws.TypedExpression.Expr.project {index} (by decide) ({exprTerm inner})"
  | .optionCase scrutinee noneBranch someBranch =>
      s!"Aethel.Laws.TypedExpression.Expr.optionCase ({exprTerm scrutinee}) ({exprTerm noneBranch}) ({exprTerm someBranch})"
  | .resultCase scrutinee okBranch errorBranch =>
      s!"Aethel.Laws.TypedExpression.Expr.resultCase ({exprTerm scrutinee}) ({exprTerm okBranch}) ({exprTerm errorBranch})"

private def signatureTerm (signature : TypedSignature) : String :=
  let parameters := String.intercalate ", " (signature.parameters.map fun parameter =>
    s!"⟨{reprStr parameter.name}, {tyTerm parameter.type}⟩")
  let body := String.intercalate ", " (signature.body.map reprStr)
  let laws := String.intercalate ", " (signature.laws.map reprStr)
  s!"⟨{reprStr signature.name}, [{parameters}], {tyTerm signature.result}, [{body}], [{laws}]⟩"

private def goalTerm (goal : TypedLawGoal) : String :=
  s!"(⟨{signatureTerm goal.signature}, {exprTerm goal.body}, {exprTerm goal.law}, by decide, by decide⟩ : Aethel.Laws.TypedExpression.TypedLawGoal)"

private def emitGoalDeclarations (stem : String) (goals : List TypedLawGoal) : String := Id.run do
  let mut code := ""
  for (goal, index) in goals.zipIdx do
    code := code ++ s!"private def {stem}_{index} : Aethel.Laws.TypedExpression.TypedLawGoal := {goalTerm goal}\n"
  return code ++ "\n"

private def goalName (index : Nat) := s!"typed_law_{index}"

private def goalReference (listName : String) (index : Nat) : String :=
  s!"{listName}_{index}"

private def theoremType (listName : String) (index : Nat) : String :=
  goalReference listName index

private def sourceBoundType (source listName : String) (index : Nat) : String :=
  s!"Aethel.Laws.TypedExpression.FromTypedSource {reprStr (typedSnapshotKey source)} " ++
    theoremType listName index

private def auditTerm (name : String) : String :=
  "run_cmd do\n  for dep in ← Lean.collectAxioms ``" ++ name ++ " do\n" ++
  "    unless [``propext, ``Quot.sound, ``Classical.choice].contains dep do\n" ++
  "      throwError \"unexpected proof dependency {dep}\"\n"

private def emitTypedProof (source : String) (goals : List TypedLawGoal) : String := Id.run do
  let mut code := "import Aethel.Laws.TypedCompanion\nimport Lean.Elab.Command\nimport Lean.Util.CollectAxioms\n\n"
  code := code ++ emitGoalDeclarations "typed_companion_goal" goals
  code := code ++ "private def typed_companion_goals : List Aethel.Laws.TypedExpression.TypedLawGoal := [" ++
    String.intercalate ", " (goals.zipIdx.map fun (_, index) => s!"typed_companion_goal_{index}") ++ "]\n\n"
  let boundSource := reprStr (typedSnapshotKey source)
  code := code ++ s!"def typed_companion_snapshot_key : String := {boundSource}\n\n"
  for (_, index) in goals.zipIdx do
    let name := goalName index
    let bound := sourceBoundType source "typed_companion_goal" index
    code := code ++ s!"theorem {name} : {bound} := by\n  constructor\n  done\n\n"
    code := code ++ s!"private theorem checked_{name} : {bound} := {name}\n"
    code := code ++ auditTerm s!"checked_{name}" ++ "\n"
  code := code ++ s!"def typed_companion_evidence : List (Aethel.Laws.TypedExpression.TypedFunctionEvidence {boundSource}) := [\n"
  for (_, index) in goals.zipIdx do
    if index > 0 then code := code ++ ",\n"
    let reference := goalReference "typed_companion_goal" index
    code := code ++ s!"  Aethel.Laws.TypedExpression.TypedFunctionEvidence.consume\n    {reprStr (typedSnapshotKey source)} ({reference}) checked_typed_law_{index}"
  code := code ++ "\n]\n\ndef typed_companion_admitted :=\n" ++
    s!"  Aethel.Laws.TypedExpression.consumeTypedFunctionEvidence {reprStr (typedSnapshotKey source)} typed_companion_evidence\n"
  return code

/-- Produce obligations for typed function laws that the automatic admission
path cannot prove. The source and parsed goals are embedded in the generated
Lean module. -/
def emitTypedLawGoals (source : Source) : Except String String := do
  let goals ← checkedTypedLawGoals source
  return emitTypedProof source.source goals

/-- Regenerate the obligations from the current source, then consume the
separate candidate declarations against those exact source-indexed types. -/
def typedProofDriver (source : Source) (candidate : String) : Except String String := do
  let goals ← checkedTypedLawGoals source
  let key := typedSnapshotKey source.source
  let mut code := "import Aethel.Laws.TypedCompanion\n" ++
    "import Lean.Elab.Command\nimport Lean.Util.CollectAxioms\n\n" ++
    candidate ++ "\n\n" ++
    "namespace AethelTypedCompanionDriver\n\n" ++
    emitGoalDeclarations "rechecked_goal" goals
  code := code ++ s!"private theorem source_snapshot_matches : _root_.typed_companion_snapshot_key = {reprStr key} := by rfl\n\n"
  for (_, index) in goals.zipIdx do
    let ref := goalReference "rechecked_goal" index
    code := code ++ s!"private def checked_typed_law_{index} : Aethel.Laws.TypedExpression.TypedFunctionEvidence {reprStr key} :=\n" ++
      s!"  Aethel.Laws.TypedExpression.TypedFunctionEvidence.consume {reprStr key} ({ref}) _root_.typed_law_{index}\n"
    code := code ++ auditTerm s!"checked_typed_law_{index}" ++ "\n"
  code := code ++ "def admitted_functions : List Aethel.Laws.TypedExpression.AdmittedFunction := [\n"
  for (_, index) in goals.zipIdx do
    if index > 0 then code := code ++ ",\n"
    code := code ++ s!"  checked_typed_law_{index}.admitted"
  code := code ++ "\n]\n\ndef main : IO Unit := do\n" ++
    "  IO.println \"[PROVED] Typed companion proofs verified against the current source\"\n\n" ++
    "end AethelTypedCompanionDriver\n\ndef main := AethelTypedCompanionDriver.main\n"
  return code

end Aethel.Laws.TypedExpression

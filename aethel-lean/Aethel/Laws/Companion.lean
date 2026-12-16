import Aethel.Laws.PointMIR
import Aethel.Laws.CompanionGoals

namespace Aethel.PointPackage
open PointLaws LawAutoProver
open Aethel.PointCollections

structure NamedGoal where
  name : String
  widths : List Nat
  clause : Declaration

private def exprSource : LawExpr → String
  | .var id => s!"Aethel.LawAutoProver.LawExpr.var {id}"
  | .const n => s!"Aethel.LawAutoProver.LawExpr.const {n}"
  | .add a b => s!"Aethel.LawAutoProver.LawExpr.add ({exprSource a}) ({exprSource b})"
  | .sub a b => s!"Aethel.LawAutoProver.LawExpr.sub ({exprSource a}) ({exprSource b})"
  | .mulConst c e => s!"Aethel.LawAutoProver.LawExpr.mulConst {c} ({exprSource e})"
  | .mul a b => s!"Aethel.LawAutoProver.LawExpr.mul ({exprSource a}) ({exprSource b})"
  | .div a b => s!"Aethel.LawAutoProver.LawExpr.div ({exprSource a}) ({exprSource b})"
  | .mod a b => s!"Aethel.LawAutoProver.LawExpr.mod ({exprSource a}) ({exprSource b})"
  | .bitAnd a b => s!"Aethel.LawAutoProver.LawExpr.bitAnd ({exprSource a}) ({exprSource b})"
  | .bitOr a b => s!"Aethel.LawAutoProver.LawExpr.bitOr ({exprSource a}) ({exprSource b})"
  | .bitXor a b => s!"Aethel.LawAutoProver.LawExpr.bitXor ({exprSource a}) ({exprSource b})"
  | .shiftLeft a b => s!"Aethel.LawAutoProver.LawExpr.shiftLeft ({exprSource a}) ({exprSource b})"
  | .shiftRight a b => s!"Aethel.LawAutoProver.LawExpr.shiftRight ({exprSource a}) ({exprSource b})"
  | .wrap bits e => s!"Aethel.LawAutoProver.LawExpr.wrap {bits} ({exprSource e})"
  | .min a b => s!"Aethel.LawAutoProver.LawExpr.min ({exprSource a}) ({exprSource b})"
  | .max a b => s!"Aethel.LawAutoProver.LawExpr.max ({exprSource a}) ({exprSource b})"

private def propSource : LawProp → String
  | .tt => "Aethel.LawAutoProver.LawProp.tt"
  | .ff => "Aethel.LawAutoProver.LawProp.ff"
  | .eq a b => s!"Aethel.LawAutoProver.LawProp.eq ({exprSource a}) ({exprSource b})"
  | .ne a b => s!"Aethel.LawAutoProver.LawProp.ne ({exprSource a}) ({exprSource b})"
  | .le a b => s!"Aethel.LawAutoProver.LawProp.le ({exprSource a}) ({exprSource b})"
  | .lt a b => s!"Aethel.LawAutoProver.LawProp.lt ({exprSource a}) ({exprSource b})"
  | .not p => s!"Aethel.LawAutoProver.LawProp.not ({propSource p})"
  | .and p q => s!"Aethel.LawAutoProver.LawProp.and ({propSource p}) ({propSource q})"
  | .or p q => s!"Aethel.LawAutoProver.LawProp.or ({propSource p}) ({propSource q})"
  | .imp p q => s!"Aethel.LawAutoProver.LawProp.imp ({propSource p}) ({propSource q})"

mutual
private partial def arrTermSource : ArrTerm → String
  | .var id => s!"Aethel.PointCollections.ArrTerm.var {id}"
  | .store base idx val => s!"Aethel.PointCollections.ArrTerm.store ({arrTermSource base}) ({arrExprSource idx}) ({arrExprSource val})"
  | .swapTerm base i j => s!"Aethel.PointCollections.ArrTerm.swapTerm ({arrTermSource base}) ({arrExprSource i}) ({arrExprSource j})"

private partial def arrExprSource : ArrExpr → String
  | .var id => s!"Aethel.PointCollections.ArrExpr.var {id}"
  | .const n => s!"Aethel.PointCollections.ArrExpr.const {n}"
  | .arrLen arr => s!"Aethel.PointCollections.ArrExpr.arrLen {arr}"
  | .select arr idx => s!"Aethel.PointCollections.ArrExpr.select ({arrTermSource arr}) ({arrExprSource idx})"
  | .add a b => s!"Aethel.PointCollections.ArrExpr.add ({arrExprSource a}) ({arrExprSource b})"
  | .sub a b => s!"Aethel.PointCollections.ArrExpr.sub ({arrExprSource a}) ({arrExprSource b})"
  | .mulConst c e => s!"Aethel.PointCollections.ArrExpr.mulConst {c} ({arrExprSource e})"
  | .min a b => s!"Aethel.PointCollections.ArrExpr.min ({arrExprSource a}) ({arrExprSource b})"
  | .max a b => s!"Aethel.PointCollections.ArrExpr.max ({arrExprSource a}) ({arrExprSource b})"
end

private partial def arrPropSource : ArrProp → String
  | .tt => "Aethel.PointCollections.ArrProp.tt"
  | .ff => "Aethel.PointCollections.ArrProp.ff"
  | .eq a b => s!"Aethel.PointCollections.ArrProp.eq ({arrExprSource a}) ({arrExprSource b})"
  | .ne a b => s!"Aethel.PointCollections.ArrProp.ne ({arrExprSource a}) ({arrExprSource b})"
  | .le a b => s!"Aethel.PointCollections.ArrProp.le ({arrExprSource a}) ({arrExprSource b})"
  | .lt a b => s!"Aethel.PointCollections.ArrProp.lt ({arrExprSource a}) ({arrExprSource b})"
  | .not p => s!"Aethel.PointCollections.ArrProp.not ({arrPropSource p})"
  | .and p q => s!"Aethel.PointCollections.ArrProp.and ({arrPropSource p}) ({arrPropSource q})"
  | .or p q => s!"Aethel.PointCollections.ArrProp.or ({arrPropSource p}) ({arrPropSource q})"
  | .imp p q => s!"Aethel.PointCollections.ArrProp.imp ({arrPropSource p}) ({arrPropSource q})"
  | .forallRange k lo hi body => s!"Aethel.PointCollections.ArrProp.forallRange {k} ({arrExprSource lo}) ({arrExprSource hi}) ({arrPropSource body})"
  | .perm a b => s!"Aethel.PointCollections.ArrProp.perm {a} {b}"

private def declarationSource (law : Declaration) : String :=
  let premises := String.intercalate ", " (law.premises.map propSource)
  s!"Aethel.PointLaws.Declaration.mk [{premises}] ({propSource law.conclusion})"

/-- Scan all files in the exact proof snapshot, including unused declarations. -/
def namedGoals (pkg : CheckedSnapshot) : Except String (List NamedGoal) := do
  let mut goals : List NamedGoal := []
  for (src, idx) in pkg.snapshot.modules.zipIdx do
    unless (proofTokens src.source).contains "law" do continue
    let laws ← src.laws
    unless (laws.map (·.name)).Nodup do throw "duplicate law declaration"
    for law in laws do
      let types ← pkg.visibleRecordTypes src.key
      let lawDef ← law.elaborateWithRecords types
      for (clause, i) in lawDef.clauses.zipIdx do
        goals := ⟨s!"law_{idx}_{law.name}_{i}", lawDef.parameters.map (·.width.bits), clause⟩ :: goals
  return goals.reverse

def checkNamedGoals (pkg : CheckedSnapshot) : Except String Unit := do
  for goal in ← namedGoals pkg do
    if (discharge pkg.evidence goal.widths goal.clause).isSome then continue
    let facts : List LawProp := .not goal.clause.conclusion :: goal.clause.premises
    if let some values := findReachableWitness goal.widths facts then
      throw s!"[FALSIFIED] {goal.name} counterexample: {values}"
    throw s!"[UNPROVED] unproved declaration {goal.name}: {repr goal.clause.conclusion}"

/-- The non-erased index in the proposition ties a proof file to every source
    module, including imported definitions that may have the same signature. -/
structure FromSnapshot (source : String) (statement : Prop) : Prop where
  proof : statement

deriving instance Repr for Scalar
deriving instance Repr for Argument
deriving instance Repr for Flow
deriving instance Repr for VerifiedFn

private def functionSource (f : VerifiedFn) : String :=
  -- Derived Repr prints proof fields as wildcards. Restore the two decidable
  -- bounds of arbitrary integer widths, then independently compare at admission.
  ((repr f).pretty 1000000).replace "pos := _, le_max := _" "pos := by decide, le_max := by decide"

private def siteSource (g : LawGoal) : String :=
  let facts := String.intercalate ", " (g.context.map propSource)
  s!"Aethel.PointPackage.LawGoal.mk {reprStr g.name} [{facts}] ({propSource g.conclusion})"

private def snapshotKey (pkg : CheckedSnapshot) := (Lean.toJson pkg.snapshot).compress

private def bound (pkg : CheckedSnapshot) (statement : String) : String :=
  s!"Aethel.PointPackage.FromSnapshot {reprStr (snapshotKey pkg)} ({statement})"

private def collectGoals (pkg : CheckedSnapshot) (all : Bool) :
    Except String (List NamedGoal × ScalarGoals × List ArrGoal) := do
  let laws ← namedGoals pkg
  let scalar ← if isCollectionSource pkg then pure {} else scalarGoals pkg all
  let arrays ← if isCollectionSource pkg then collectionGoals pkg all else pure []
  return (if all then laws else laws.filter fun g => (discharge [] g.widths g.clause).isNone,
    scalar, arrays)

/-- Emission and driver construction independently elaborate the snapshot. -/
private def renderGoals (pkg : CheckedSnapshot) (all : Bool) : Except String String := do
  let (laws, scalar, arrays) ← collectGoals pkg all
  let mut code := "import Aethel.Laws.Companion\nimport Lean.Elab.Command\nimport Lean.Util.CollectAxioms\n\n"
  for g in laws do
    let ty := bound pkg s!"Aethel.PointLaws.Declaration.Valid ({declarationSource g.clause})"
    code := code ++ s!"theorem {g.name} : {ty} := by\n  constructor\n" ++
      "  simp [Aethel.PointLaws.Declaration.Valid, Aethel.LawAutoProver.LawProp.Holds, " ++
      "Aethel.LawAutoProver.LawExpr.eval] <;> omega\n\n"
  for g in scalar.sites do
    let ty := bound pkg s!"Aethel.PointPackage.LawGoal.Valid ({siteSource g})"
    let tactic := if provePoint g.context g.conclusion then
        "  exact Aethel.PointPackage.proveWith_sound (proofs := []) (facts := (" ++
        siteSource g ++ ").context) (goal := (" ++ siteSource g ++ ").conclusion) (by decide +kernel)"
      else
        "  simp [Aethel.PointPackage.LawGoal.Valid, Aethel.LawAutoProver.LawProp.Holds, " ++
        "Aethel.LawAutoProver.LawExpr.eval] <;> omega"
    code := code ++ s!"theorem {g.name} : {ty} := by\n  constructor\n{tactic}\n\n"
  for g in arrays do
    let facts := String.intercalate ", " (g.context.map arrPropSource)
    let goal := s!"Aethel.PointPackage.ArrGoal.mk {reprStr g.name} [{facts}] ({arrPropSource g.conclusion})"
    let ty := bound pkg s!"Aethel.PointPackage.ArrGoal.Valid ({goal})"
    code := code ++ s!"theorem {g.name} : {ty} := by\n  constructor\n" ++
      "  simp [Aethel.PointPackage.ArrGoal.Valid, Aethel.PointCollections.ArrProp.Holds, " ++
      "Aethel.PointCollections.ArrExpr.eval] <;> omega\n\n"
  for (label, f) in scalar.functions do
    let ty := bound pkg s!"Aethel.PointPackage.Realizes ({functionSource f}) {label}_result"
    code := code ++ "-- Supply an executable result witness and prove that the exact body returns it.\n" ++
      s!"def {label}_result : Aethel.PointPackage.FnEnv → List Nat → Nat := fun _ _ => 0\n" ++
      s!"theorem {label}_total : {ty} := by\n  constructor\n  intro base args len pre\n  done\n\n"
  return code

def emitGoals (pkg : CheckedSnapshot) := renderGoals pkg false
def emitAllGoals (pkg : CheckedSnapshot) := renderGoals pkg true

def companionMain (expected : String) (evidence : PackageEvidence) (args : List String) : IO UInt32 := do
  let mode :: file :: rest := args | return 2
  let source ← IO.FS.readFile file
  let candidate ← rest.head?.mapM IO.FS.readFile
  let result : Except String String := do
    let pkg ← decode source
    unless snapshotKey pkg == expected do throw "companion source snapshot changed"
    let pkg := { pkg with evidence := evidence.lawEvidence }
    let proofs := evidence.scalar
    let arrEvidence := evidence.arrProvider
    checkNamedGoals pkg
    match mode, candidate with
    | "verify", none => return "[PROVED] " ++ (← admitAnyProofSource pkg proofs arrEvidence)
    | "emit", none => emitAnyProofMIR pkg true proofs arrEvidence
    | "lib", some mir => checkAndLowerAnyProofMIR pkg mir true true proofs arrEvidence
    | "lib-raw", some mir => checkAndLowerAnyProofMIR pkg mir false true proofs arrEvidence
    | "lower-raw", some mir => checkAndLowerAnyProofMIR pkg mir false false proofs arrEvidence
    | "lower", some mir => checkAndLowerAnyProofMIR pkg mir true false proofs arrEvidence
    | "lower", none =>
      checkAndLowerAnyProofMIR pkg (← emitAnyProofMIR pkg true proofs arrEvidence) true false proofs arrEvidence
    | _, _ => throw "invalid companion invocation"
  match result with
  | .error msg => IO.eprintln msg; return 1
  | .ok text => IO.println text; return 0

private def audit (name : String) : String :=
  "run_cmd do\n  for dep in ← Lean.collectAxioms ``" ++ name ++ " do\n" ++
  "    unless [``propext, ``Quot.sound, ``Classical.choice].contains dep do\n" ++
  "      throwError \"unexpected proof dependency {dep}\"\n"

/-- Audit the actual elaborated terms, including any implicit arguments
    inserted when checking against the independently generated type. -/
private def checkedTerm (pkg : CheckedSnapshot) (name ty : String) : String :=
  s!"private theorem checked_{name} : {ty} := (show {bound pkg ty} from {name}).proof\n" ++
  audit s!"checked_{name}"

def proofDriver (pkg : CheckedSnapshot) : Except String String := do
  let (laws, scalar, arrays) ← collectGoals pkg false
  let mut code := "\n"
  let mut items := #[]
  let mut sites := #[]
  let mut total := #[]
  let mut arrSites := #[]
  for g in laws do
    let clause := declarationSource g.clause
    code := code ++ checkedTerm pkg g.name s!"Aethel.PointLaws.Declaration.Valid ({clause})"
    items := items.push s!"⟨{clause}, checked_{g.name}⟩"
  for g in scalar.sites do
    let site := siteSource g
    code := code ++ checkedTerm pkg g.name s!"Aethel.PointPackage.LawGoal.Valid ({site})"
    sites := sites.push s!"⟨{site}, checked_{g.name}⟩"
  for g in arrays do
    let facts := String.intercalate ", " (g.context.map arrPropSource)
    let goal := s!"Aethel.PointPackage.ArrGoal.mk {reprStr g.name} [{facts}] ({arrPropSource g.conclusion})"
    code := code ++ checkedTerm pkg g.name s!"Aethel.PointPackage.ArrGoal.Valid ({goal})"
    arrSites := arrSites.push s!"⟨{goal}, checked_{g.name}⟩"
  for (label, f) in scalar.functions do
    let fn := functionSource f
    code := code ++ audit s!"{label}_result" ++ checkedTerm pkg s!"{label}_total"
      s!"Aethel.PointPackage.Realizes ({fn}) {label}_result"
    total := total.push s!"⟨{fn}, {label}_result, checked_{label}_total⟩"
  return code ++ "\ndef main := Aethel.PointPackage.companionMain " ++ reprStr (snapshotKey pkg) ++
    " { Aethel.PointPackage.PackageEvidence.empty with\n  lawEvidence := [" ++
    String.intercalate ",\n" items.toList ++ "]\n  lawGoalEvidence := [" ++
    String.intercalate ",\n" sites.toList ++ "]\n  totalEvidence := [" ++
    String.intercalate ",\n" total.toList ++ "]\n  arrGoalEvidence := [" ++
    String.intercalate ",\n" arrSites.toList ++ "] }\n"

end Aethel.PointPackage

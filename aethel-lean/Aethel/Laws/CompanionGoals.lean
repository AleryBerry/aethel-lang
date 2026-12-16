import Aethel.Laws.CompanionEvidence

namespace Aethel.PointPackage
open PointLaws LawAutoProver

private abbrev Collect := StateT (Array LawGoal) (Except String)

private def recordGoals (facts goals : List LawProp) : Collect Unit := do
  for goal in goals do
    modify (·.push ⟨"", facts, goal⟩)

/-- Enumerate propositions only. Admission independently reconstructs its
    indexed proof tree, so a missing goal cannot authorize an operation. -/
private def collectBlock (pkg : CheckedSnapshot) (prior : List CalleeSummary)
    (retEnsures : LawExpr → List LawProp) (facts : List LawProp) :
    Flow → Collect (Option (List LawProp))
  | .ret value => do recordGoals facts (retEnsures value); return none
  | .cont => return some facts
  | .unreachable _ => do recordGoals facts [.ff]; return none
  | .bind id value next =>
    collectBlock pkg prior retEnsures (bindingFacts id value ++ facts.map (filterAvoids id)) next
  | .castWidth id src dst value next => do
    if dst.bits < src.bits then recordGoals facts [.lt value (.const (2 ^ dst.bits))]
    collectBlock pkg prior retEnsures
      (castBindingFacts id src dst value facts ++ facts.map (filterAvoids id)) next
  | .floatBin id kind _ _ _ next =>
    collectBlock pkg prior retEnsures
      (.lt (.var id) (.const (2 ^ (Width.float kind).bits)) :: facts.map (filterAvoids id)) next
  | .callBind id callee args next => do
    let some s := prior.find? (·.name == callee) | throw s!"unknown verified callee '{callee}'"
    recordGoals facts (s.preconditions.map (substituteCallPre args))
    collectBlock pkg prior retEnsures (.lt (.var id) (.const (2 ^ s.resultWidth.bits)) ::
      s.postconditions.map (substituteCallPost args id) ++ facts.map (filterAvoids id)) next
  | .branch guard yes no => do
    let y ← collectBlock pkg prior retEnsures (guard :: facts) yes
    let n ← collectBlock pkg prior retEnsures (.not guard :: facts) no
    return joinFacts y n
  | .ifJoin guard yes no next => do
    let y ← collectBlock pkg prior retEnsures (guard :: facts) yes
    let n ← collectBlock pkg prior retEnsures (.not guard :: facts) no
    let some joined := joinFacts y n | return none
    collectBlock pkg prior retEnsures joined next
  | .obligations goals next => do
    recordGoals facts goals
    collectBlock pkg prior retEnsures (goals ++ facts) next
  | .assertion locals clauses next => do
    let (goals, true) ← inlineGoals locals (clauses.length + 1) [] clauses |
      throw "expected an inline law conclusion"
    recordGoals facts goals
    collectBlock pkg prior retEnsures (goals ++ facts) next
  | .application caller qualifier name args next => do
    let source ← pkg.resolveLaw caller qualifier name
    let law ← source.elaborateWithRecords (← pkg.visibleRecordTypes source.moduleKey)
    let goals := law.clauses.map fun c => substituteProp (argumentMap args) c.conclusion
    collectBlock pkg prior retEnsures (goals ++ facts) next
  | .whileLoop guard modified inv measure body updates next => do
    recordGoals facts inv
    let loopFacts := inv ++ facts.map (filterAvoidsMany modified)
    if let some back ← collectBlock pkg prior retEnsures (guard :: loopFacts) body then
      recordGoals back (inv.map (substituteProp (updatesSubst updates)))
      recordGoals back [.lt (substituteExpr (updatesSubst updates) measure) measure]
    collectBlock pkg prior retEnsures (.not guard :: loopFacts) next
  | .whileUnmeasured guard modified inv body updates next => do
    recordGoals facts inv
    let loopFacts := inv ++ facts.map (filterAvoidsMany modified)
    if let some back ← collectBlock pkg prior retEnsures (guard :: loopFacts) body then
      recordGoals back (inv.map (substituteProp (updatesSubst updates)))
    collectBlock pkg prior retEnsures (.not guard :: loopFacts) next
  | .forRange idx lo hi modified inv body updates next => do
    recordGoals facts [.le lo hi]
    recordGoals facts (inv.map (substituteProp (updatesSubst [(idx, lo)])))
    let loopFacts := inv ++ facts.map (filterAvoidsMany (idx :: modified))
    if let some back ← collectBlock pkg prior retEnsures
        (.lt (.var idx) hi :: .le lo (.var idx) :: loopFacts) body then
      let step := updatesSubst ((idx, .add (.var idx) (.const 1)) :: updates)
      recordGoals back (inv.map (substituteProp step))
    collectBlock pkg prior retEnsures (.eq (.var idx) hi :: loopFacts) next

structure ScalarGoals where
  sites : List LawGoal := []
  functions : List (String × VerifiedFn) := []

private def siteGoals (pkg : CheckedSnapshot) (label : String) (prior : List CalleeSummary)
    (retEnsures : LawExpr → List LawProp) (facts : List LawProp) (flow : Flow)
    (all : Bool) : Except String (List LawGoal) := do
  let (_, sites) ← (collectBlock pkg prior retEnsures facts flow).run #[]
  return sites.toList.zipIdx.filterMap fun (g, i) =>
    if all || !provePoint g.context g.conclusion then some {g with name := s!"{label}_site_{i}"}
    else none

def scalarGoals (pkg : CheckedSnapshot) (all : Bool) : Except String ScalarGoals := do
  let (entry, fns) ← elaborateModule pkg
  let moduleIdx := pkg.snapshot.modules.findIdx (·.key == pkg.snapshot.entry)
  let mut prior := []
  let mut goals : ScalarGoals := {}
  for (f, idx) in fns.zipIdx do
    let label := s!"fn_{moduleIdx}_{idx}_{f.name}"
    let retEnsures := fnRetEnsures f.params.length f.resultWidth f.postconditions
    if !f.flow.hasNoUnmeasured then
      if all || (admitProofSource pkg).toOption.isNone then
        goals := { goals with functions := goals.functions ++ [(label, f)] }
      else
        prior := f.summary :: prior
        continue
    let sites ← match f.measure, f.flow with
      | some m, .bind id _ inner =>
        siteGoals pkg label (f.summary :: prior) retEnsures
          (bindingFacts id m ++ f.preconditions.map (filterAvoids id)) inner all
      | _, _ => siteGoals pkg label prior retEnsures f.preconditions f.flow all
    goals := { goals with sites := goals.sites ++ sites }
    prior := f.summary :: prior
  let entrySites ← siteGoals pkg s!"entry_{moduleIdx}_{entry.name}" prior (fun _ => [])
    entry.entryFacts entry.flow all
  return { goals with sites := goals.sites ++ entrySites }

end Aethel.PointPackage

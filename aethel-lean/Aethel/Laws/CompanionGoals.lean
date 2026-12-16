import Aethel.Laws.CompanionEvidence
import Aethel.Laws.PointMIR

namespace Aethel.PointPackage
open PointLaws LawAutoProver
open Aethel.PointCollections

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

private abbrev ArrCollect := StateT (Array ArrGoal) (Except String)

/-- Compute the fact list at a normal continuation with the same transfers as
    `checkBlockWithEvidence`. It supplies the exact body exit context for loop
    preservation and decrease goals. -/
private partial def collectArrOutputFacts (facts : List ArrProp) : ArrFlow → Option (List ArrProp)
  | .ret _ | .unreachable => none
  | .cont => some facts
  | .bind id value next =>
      collectArrOutputFacts
        ((if value.avoidsVar id then [.eq (.var id) value] else []) ++
          filterArrAvoidsVars [id] facts) next
  | .branch _ _ _ => none
  | .ifJoin _ yes no next =>
      collectArrOutputFacts (joinArrFacts facts yes no
        (collectArrOutputFacts facts yes) (collectArrOutputFacts facts no)) next
  | .obligations goals next => collectArrOutputFacts (goals ++ facts) next
  | .assert clauses next => collectArrOutputFacts (clauses ++ facts) next
  | .arrayInit arrId elems next =>
      collectArrOutputFacts
        (.eq (.arrLen arrId) (.const elems.length) ::
          (elems.zipIdx.map fun (e, i) => ArrProp.eq (.select (.var arrId) (.const i)) e) ++
          filterArrAvoidsArrs [arrId] facts) next
  | .arrayRead dstId arrId idx next =>
      collectArrOutputFacts
        ((if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
          filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)) next
  | .arrayWrite dstArrId srcArrId idx val next =>
      collectArrOutputFacts
        (.eq (.arrLen dstArrId) (.arrLen srcArrId) ::
          .eq (.select (.var dstArrId) idx) val ::
          disjointWriteFacts dstArrId srcArrId idx facts ++
          writePreservesForall dstArrId srcArrId idx facts ++
          filterArrAvoidsArrs [dstArrId] (.lt idx (.arrLen srcArrId) :: facts)) next
  | .arraySwap dstArrId srcArrId i j next =>
      collectArrOutputFacts
        (.perm dstArrId srcArrId :: .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
          .eq (.select (.var dstArrId) i) (.select (.var srcArrId) j) ::
          .eq (.select (.var dstArrId) j) (.select (.var srcArrId) i) ::
          disjointSwapFacts dstArrId srcArrId i j facts ++
          filterArrAvoidsArrs [dstArrId]
            (.lt i (.arrLen srcArrId) :: .lt j (.arrLen srcArrId) :: facts)) next
  | .arrayCopy dstArrId srcArrId next =>
      let fr := filterArrAvoidsArrs [dstArrId] facts
      collectArrOutputFacts
        (.perm dstArrId srcArrId :: .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
          fr.map (substArrId srcArrId dstArrId) ++ fr) next
  | .call _ scalarArgs arrayArgs resultId outputs _ posts body next =>
      collectArrOutputFacts
        (posts ++ filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
          (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts)) next
  | .whileLoop guard invs _ body updates arrUpdates next =>
      let modVars := body.assignedVars ++ updates.map Prod.fst
      let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
      let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
      collectArrOutputFacts (.not guard :: invs ++ frameFacts) next
  | .forRange idx _ hi invs body updates arrUpdates next =>
      let modVars := idx :: (body.assignedVars ++ updates.map Prod.fst)
      let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
      let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
      collectArrOutputFacts (.eq (.var idx) hi :: invs ++ frameFacts) next

/-- Collect return and return-tail obligations from the parsed array flow.
    Admission reconstructs the flow and only accepts a proof matching the
    exact context and conclusion at the obligation site. -/
private partial def collectArrReturns : String → List ArrProp → List ArrProp → ArrFlow → ArrCollect Unit
  | label, ensures, facts, flow => do
  match flow with
  | .ret _ => do
      for (goal, i) in ensures.zipIdx do
        modify (·.push ⟨s!"{label}_return_{i}", facts, goal⟩)
  | .cont | .unreachable => pure ()
  | .bind id value next =>
      let facts' := (if value.avoidsVar id then [.eq (.var id) value] else []) ++
        filterArrAvoidsVars [id] facts
      collectArrReturns label ensures facts' next
  | .obligations goals next =>
      do
        for (goal, i) in goals.zipIdx do
          modify (·.push ⟨s!"{label}_obligation_{i}", facts, goal⟩)
        collectArrReturns (label ++ "_obligation") ensures (goals ++ facts) next
  | .assert clauses next =>
      collectArrReturns label ensures (clauses ++ facts) next
  | .branch guard yes no => do
      collectArrReturns (label ++ "_yes") ensures (guard :: facts) yes
      collectArrReturns (label ++ "_no") ensures (.not guard :: facts) no
  | .ifJoin guard yes no next => do
      collectArrReturns (label ++ "_yes") ensures (guard :: facts) yes
      collectArrReturns (label ++ "_no") ensures (.not guard :: facts) no
      collectArrReturns label ensures facts next
  | .arrayInit arrId elems next =>
      let facts' := .eq (.arrLen arrId) (.const elems.length) ::
        (elems.zipIdx.map fun (e, i) => ArrProp.eq (.select (.var arrId) (.const i)) e) ++
        filterArrAvoidsArrs [arrId] facts
      collectArrReturns label ensures facts' next
  | .arrayRead dstId arrId idx next =>
      let facts' := (if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
        filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)
      collectArrReturns label ensures facts' next
  | .arrayWrite dstArrId srcArrId idx val next =>
      let facts' := .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
        .eq (.select (.var dstArrId) idx) val ::
        disjointWriteFacts dstArrId srcArrId idx facts ++
        writePreservesForall dstArrId srcArrId idx facts ++
        filterArrAvoidsArrs [dstArrId] (.lt idx (.arrLen srcArrId) :: facts)
      collectArrReturns label ensures facts' next
  | .arraySwap dstArrId srcArrId i j next =>
      let facts' := .perm dstArrId srcArrId :: .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
        .eq (.select (.var dstArrId) i) (.select (.var srcArrId) j) ::
        .eq (.select (.var dstArrId) j) (.select (.var srcArrId) i) ::
        disjointSwapFacts dstArrId srcArrId i j facts ++
        filterArrAvoidsArrs [dstArrId] (.lt i (.arrLen srcArrId) :: .lt j (.arrLen srcArrId) :: facts)
      collectArrReturns label ensures facts' next
  | .arrayCopy dstArrId srcArrId next =>
      let fr := filterArrAvoidsArrs [dstArrId] facts
      let facts' := .perm dstArrId srcArrId :: .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
        fr.map (substArrId srcArrId dstArrId) ++ fr
      collectArrReturns label ensures facts' next
  | .call _ scalarArgs arrayArgs resultId outputs _ posts body next =>
      let frameVars := resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)
      let frameArrs := arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst
      let frameFacts := filterArrAvoidsArrs frameArrs (filterArrAvoidsVars frameVars facts)
      collectArrReturns label ensures (posts ++ frameFacts) next
  | .whileLoop guard invs measure body updates arrUpdates next => do
      let modVars := body.assignedVars ++ updates.map Prod.fst
      let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
      let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
      let bodyFacts := guard :: invs ++ frameFacts
      for (inv, i) in invs.zipIdx do
        modify (·.push ⟨s!"{label}_while_init_{i}", facts, inv⟩)
      if let some backFacts := collectArrOutputFacts bodyFacts body then
        for (inv, i) in invs.zipIdx do
          modify (·.push ⟨s!"{label}_while_preserve_{i}", backFacts,
            substLoopProp updates arrUpdates inv⟩)
        modify (·.push ⟨s!"{label}_while_decrease", backFacts,
          .lt (substLoopExpr updates arrUpdates measure) measure⟩)
      collectArrReturns (label ++ "_loop") ensures
        bodyFacts body
      collectArrReturns label ensures (.not guard :: invs ++ frameFacts) next
  | .forRange idx lo hi invs body updates arrUpdates next => do
      let modVars := idx :: (body.assignedVars ++ updates.map Prod.fst)
      let modArrs := body.assignedArrs ++ arrUpdates.map Prod.fst
      let frameFacts := filterArrAvoidsArrs modArrs (filterArrAvoidsVars modVars facts)
      modify (·.push ⟨s!"{label}_for_range", facts, .le lo hi⟩)
      let initFacts := .eq (.var idx) lo :: filterArrAvoidsVars [idx] facts
      for (inv, i) in invs.zipIdx do
        modify (·.push ⟨s!"{label}_for_init_{i}", initFacts,
          substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv⟩)
      let bodyFacts := .lt (.var idx) hi :: .le lo (.var idx) :: invs ++ frameFacts
      if let some backFacts := collectArrOutputFacts bodyFacts body then
        for (inv, i) in invs.zipIdx do
          modify (·.push ⟨s!"{label}_for_preserve_{i}", backFacts,
            substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv⟩)
      collectArrReturns (label ++ "_loop") ensures
        bodyFacts body
      collectArrReturns label ensures (.eq (.var idx) hi :: invs ++ frameFacts) next

def collectionGoals (pkg : CheckedSnapshot) (all : Bool) :
    Except String (List ArrGoal) := do
  let entrySrc := match pkg.snapshot.modules.find? (·.key == pkg.snapshot.entry) with
    | some m => m.source
    | none => ""
  let fns ← CollSource.parseFunctions (CollSource.tokenize entrySrc)
  if fns.isEmpty then throw "no functions found in collection proof source"
  let widthArtifact ← CollSource.mergeArrFnWidths fns
  if !fns.all (CollSource.widthMetadataSupported widthArtifact) then
    throw "unknown or incompatible function width metadata"
  let mut raw : Array ArrGoal := #[]
  for (f, idx) in fns.zipIdx do
    let scalarParams := f.params.filter (!·.isArray)
    let paramBounds := scalarParams.map fun p =>
      ArrProp.lt (.var p.id) (.const (2 ^ p.bits))
    let arrayLengthPosts := (f.params.filter (fun p => p.isArray && p.isMut)).map fun p =>
      let finalId := ((f.arrayParamResults.find? (·.1 == p.id)).map Prod.snd).getD p.id
      ArrProp.eq (.arrLen finalId) (.arrLen p.id)
    let ensures := f.postconditions ++ arrayLengthPosts ++
      [.lt (.var f.resultId) (.const (2 ^ f.resultBits))]
    let label := s!"arr_fn_{idx}_{f.name}"
    let (_, found) ← (collectArrReturns label ensures (paramBounds ++ f.preconditions) f.flow).run #[]
    raw := raw ++ found
  return raw.toList.filter fun goal => all || !proveArrPoint goal.context goal.conclusion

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

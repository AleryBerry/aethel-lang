import Aethel.Laws.PointPermutation.CollParser

namespace Aethel.PointCollections

open LawAutoProver PointLaws CacheLayout Core

namespace CollSource

/-- Computational builder for `FlowOKs` proofs: recurses over the flow
    threading facts/available goals exactly as `FlowOKs` prescribes,
    discharging each decidable condition by `by_cases` on the `*OK`
    Bool predicates (whose soundness lemmas produce the premises).
    Call nodes are discharged against the matching earlier certificate
    (by name and width entries) via the checked shape guard. -/
partial def buildFlowOKs (artifact : ArrWidthArtifact)
    (certs : List ArrFunctionCertificate) (pnames : List String)
    (pwidths : List Nat) (retEnsures : ArrExpr → List ArrProp)
    (facts avail : List ArrProp) : (flow : ArrFlow) →
    Except String (PLift (FlowOKs artifact certs pnames pwidths retEnsures
      facts avail flow))
  | .ret _ => .ok ⟨trivial⟩
  | .cont => .ok ⟨trivial⟩
  | .unreachable => .ok ⟨trivial⟩
  | .bind id e next => by
    by_cases hOK : scalarFitOK artifact.toCtx avail id e = true
    · exact do
        let m ← buildFlowOKs artifact certs pnames pwidths retEnsures
          ((if e.avoidsVar id then [.eq (.var id) e] else []) ++
            filterArrAvoidsVars [id] facts)
          (filterArrAvoidsVars [id] avail) next
        return ⟨hOK, m.down⟩
    · exact .error "bind width fit not found"
  | .branch guard yes no =>
    do
      let mY ← buildFlowOKs artifact certs pnames pwidths retEnsures
        (guard :: facts) avail yes
      let mN ← buildFlowOKs artifact certs pnames pwidths retEnsures
        (.not guard :: facts) avail no
      return ⟨mY.down, mN.down⟩
  | .ifJoin guard yes no next =>
    do
      let mY ← buildFlowOKs artifact certs pnames pwidths retEnsures
        (guard :: facts) avail yes
      let mN ← buildFlowOKs artifact certs pnames pwidths retEnsures
        (.not guard :: facts) avail no
      let mNext ← buildFlowOKs artifact certs pnames pwidths retEnsures
        (filterArrAvoidsArrs (yes.assignedArrs ++ no.assignedArrs)
          (filterArrAvoidsVars (yes.assignedVars ++ no.assignedVars) facts))
        (filterArrAvoidsArrs (yes.assignedArrs ++ no.assignedArrs)
          (filterArrAvoidsVars (yes.assignedVars ++ no.assignedVars) avail)) next
      return ⟨mY.down, mN.down, mNext.down⟩
  | .obligations goals next =>
    buildFlowOKs artifact certs pnames pwidths retEnsures
      (goals ++ facts) (goals ++ avail) next
  | .assert clauses next =>
    buildFlowOKs artifact certs pnames pwidths retEnsures
      (clauses ++ facts) avail next
  | .arrayInit arrId elems next => by
    by_cases hOK : arrayInitFitOK artifact.toCtx avail arrId elems = true
    · exact do
        let m ← buildFlowOKs artifact certs pnames pwidths retEnsures
          (.eq (.arrLen arrId) (.const elems.length) ::
            (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
            filterArrAvoidsArrs [arrId] facts)
          (filterArrAvoidsArrs [arrId] avail) next
        return ⟨hOK, m.down⟩
    · exact .error "arrayInit width fits not found"
  | .arrayRead dstId arrId idx next => by
    by_cases hOK : readWidthsOK artifact.toCtx dstId arrId = true
    · exact do
        let m ← buildFlowOKs artifact certs pnames pwidths retEnsures
          ((if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)]
            else []) ++
            filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts))
          (filterArrAvoidsVars [dstId] avail) next
        return ⟨hOK, m.down⟩
    · exact .error "arrayRead width equality not found"
  | .arrayWrite dst src idx value next => by
    by_cases hW : arrayWidthsOK artifact.toCtx dst src = true
    · by_cases hF : arrayWriteFitOK artifact.toCtx avail dst value = true
      · exact do
          let m ← buildFlowOKs artifact certs pnames pwidths retEnsures
            (.eq (.arrLen dst) (.arrLen src) ::
              .eq (.select (.var dst) idx) value ::
              filterArrAvoidsArrs [dst] (.lt idx (.arrLen src) :: facts))
            (filterArrAvoidsArrs [dst] avail) next
          return ⟨hW, hF, m.down⟩
      · exact .error "arrayWrite width fit not found"
    · exact .error "arrayWrite width equality not found"
  | .arraySwap dst src i j next => by
    by_cases hOK : arrayWidthsOK artifact.toCtx dst src = true
    · exact do
        let m ← buildFlowOKs artifact certs pnames pwidths retEnsures
          (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
            .eq (.select (.var dst) i) (.select (.var src) j) ::
            .eq (.select (.var dst) j) (.select (.var src) i) ::
            filterArrAvoidsArrs [dst] (.lt i (.arrLen src) :: .lt j (.arrLen src) :: facts))
          (filterArrAvoidsArrs [dst] avail) next
        return ⟨hOK, m.down⟩
    · exact .error "arraySwap width equality not found"
  | .arrayCopy dst src next => by
    by_cases hOK : arrayWidthsOK artifact.toCtx dst src = true
    · exact do
        let m ← buildFlowOKs artifact certs pnames pwidths retEnsures
          (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
            ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
            filterArrAvoidsArrs [dst] facts)
          (filterArrAvoidsArrs [dst] avail) next
        return ⟨hOK, m.down⟩
    · exact .error "arrayCopy width equality not found"
  | .call callee scalarArgs arrayArgs resultId outputs pres posts body next => by
    cases hFindEq : certs.find? (fun c => c.name == callee &&
        c.widths.scalarEntries == artifact.scalarEntries &&
        c.widths.arrayEntries == artifact.arrayEntries) with
    | none => exact .error s!"no certificate for callee '{callee}'"
    | some cert =>
      by_cases hShape : callShapeOK cert scalarArgs arrayArgs resultId outputs pres
          posts body facts = true
      · by_cases hScalar : listScalarFitOK artifact.toCtx avail scalarArgs = true
        · by_cases hArr : arrayEqOK artifact.toCtx arrayArgs = true
          · by_cases hOut : arrayEqOK artifact.toCtx outputs = true
            · by_cases hResW : (artifact.toCtx.scalarBits resultId ==
                artifact.toCtx.scalarBits cert.resultId) = true
              · cases hResBits : artifact.toCtx.scalarBits cert.resultId with
                | none => exact .error "callee result width not found"
                | some rb =>
                  by_cases hPost : ArrProp.lt (.var cert.resultId)
                      (.const (2 ^ rb)) ∈ cert.postconditions
                  · simp only [FlowOKs, hFindEq, hResBits]
                    exact do
                      let m ← buildFlowOKs artifact certs pnames pwidths retEnsures
                        (posts ++ filterArrAvoidsArrs
                          (arrayArgs.map Prod.fst ++ body.assignedArrs ++
                            outputs.map Prod.fst)
                          (filterArrAvoidsVars (resultId ::
                            (scalarArgs.map Prod.fst ++ body.assignedVars)) facts))
                        (filterArrAvoidsArrs
                          (arrayArgs.map Prod.fst ++ body.assignedArrs ++
                            outputs.map Prod.fst)
                          (filterArrAvoidsVars (resultId ::
                            (scalarArgs.map Prod.fst ++ body.assignedVars)) avail)) next
                      return ⟨hShape, hScalar, hArr, hOut, (by rw [← hResBits]; exact hResW), hPost, m.down⟩
                  · exact .error "callee result postcondition not found"
              · exact .error "call result width mismatch"
            · exact .error "call output width equality not found"
          · exact .error "call array argument width equality not found"
        · exact .error "call scalar argument width fit not found"
      · exact .error "call shape mismatch"
  | .whileLoop guard invs _measure body updates arrUpdates next => by
    by_cases h1 : loopScalarFitOK artifact.toCtx
        (some (threadAvail
          (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) avail)) body))
        updates = true
    · by_cases h2 : arrayEqOK artifact.toCtx arrUpdates = true
      · exact do
          let mB ← buildFlowOKs artifact certs pnames pwidths retEnsures
            (guard :: invs ++
              filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
                (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts))
            (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) avail)) body
          let mN ← buildFlowOKs artifact certs pnames pwidths retEnsures
            (.not guard :: invs ++
              filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
                (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts))
            (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) avail)) next
          return ⟨h1, h2, mB.down, mN.down⟩
      · exact .error "whileLoop array update width equality not found"
    · exact .error "whileLoop scalar update width fit not found"
  | .forRange idx lo hi invs body updates arrUpdates next => by
    by_cases h1 : idxFitOK artifact.toCtx avail idx lo = true
    · by_cases h2 : loopScalarFitOK artifact.toCtx
          (some (threadAvail
            (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) avail)) body))
          ((idx, .add (.var idx) (.const 1)) :: updates) = true
      · by_cases h3 : arrayEqOK artifact.toCtx arrUpdates = true
        · exact do
            let mB ← buildFlowOKs artifact certs pnames pwidths retEnsures
              (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
                filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
                  (filterArrAvoidsVars (idx :: (body.assignedVars ++
                    updates.map Prod.fst)) facts))
              (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
                (filterArrAvoidsVars (idx :: (body.assignedVars ++
                  updates.map Prod.fst)) avail)) body
            let mN ← buildFlowOKs artifact certs pnames pwidths retEnsures
              (.eq (.var idx) hi :: invs ++
                filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
                  (filterArrAvoidsVars (idx :: (body.assignedVars ++
                    updates.map Prod.fst)) facts))
              (filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
                (filterArrAvoidsVars (idx :: (body.assignedVars ++
                  updates.map Prod.fst)) avail)) next
            return ⟨h1, h2, h3, mB.down, mN.down⟩
        · exact .error "forRange array update width equality not found"
      · exact .error "forRange scalar update width fit not found"
    · exact .error "forRange index width fit not found"

/-! ## Task 5: exact-threading byte evidence

`buildExact` below is a proof-producing builder that threads the *actual*
accepted-derivation fact lists (including write/swap disjoint facts and
`joinArrFacts` outputs at if-joins, obtained from the checker itself), so a
call whose preconditions are provable only from joined/disjoint facts is not
rejected the way the framed `FlowOKs` threading could reject it. It returns,
for the checker-produced accepted derivation, both width metadata and
`ByteEvidence` (finite length bounds, loop-update nodup, and call-shape
evidence against the actual facts), consumed by the byte-contract builder in
`Aethel.NativeCollectionTrace`. -/

def maxArrInitLength : ArrFlow → Nat
  | .ret _ | .cont | .unreachable => 0
  | .bind _ _ next | .obligations _ next | .assert _ next => maxArrInitLength next
  | .branch _ yes no => max (maxArrInitLength yes) (maxArrInitLength no)
  | .ifJoin _ yes no next =>
      max (maxArrInitLength yes) (max (maxArrInitLength no) (maxArrInitLength next))
  | .whileLoop _ _ _ body _ _ next => max (maxArrInitLength body) (maxArrInitLength next)
  | .forRange _ _ _ _ body _ _ next => max (maxArrInitLength body) (maxArrInitLength next)
  | .call _ _ _ _ _ _ _ body next => max (maxArrInitLength body) (maxArrInitLength next)
  | .arrayInit _ elems next => max elems.length (maxArrInitLength next)
  | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next
  | .arrayCopy _ _ next => maxArrInitLength next

/-- Array IDs that must stay unmapped in the byte allocation plan: loop-carried
update destinations and call copy-in/copy-out destinations. (Task 4's
`ByteContracts` capacity fields for loops and calls quantify over all typed
states without a facts-validity hypothesis, so they are only dischargeable
vacuously, for unmapped destinations.) -/
def byteExcludedArrayIds : ArrFlow → List Nat
  | .ret _ | .cont | .unreachable => []
  | .bind _ _ next | .obligations _ next | .assert _ next
  | .arrayInit _ _ next | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next
  | .arraySwap _ _ _ _ next | .arrayCopy _ _ next => byteExcludedArrayIds next
  | .branch _ yes no => byteExcludedArrayIds yes ++ byteExcludedArrayIds no
  | .ifJoin _ yes no next =>
      byteExcludedArrayIds yes ++ byteExcludedArrayIds no ++ byteExcludedArrayIds next
  | .whileLoop _ _ _ body _ arrUpdates next =>
      arrUpdates.map Prod.fst ++ byteExcludedArrayIds body ++ byteExcludedArrayIds next
  | .forRange _ _ _ _ body _ arrUpdates next =>
      arrUpdates.map Prod.fst ++ byteExcludedArrayIds body ++ byteExcludedArrayIds next
  | .call _ _ arrayArgs _ outputs _ _ body next =>
      arrayArgs.map Prod.fst ++ outputs.map Prod.fst ++
        byteExcludedArrayIds body ++ byteExcludedArrayIds next

/-- The constant an `arrLen` fact bounds an array length by, if present. -/
def arrLenFactBound (facts : List ArrProp) (id : Nat) : Option Nat :=
  facts.findSome? fun f => match f with
    | .eq (.arrLen a) (.const n) => if a == id then some n else none
    | .eq (.const n) (.arrLen a) => if a == id then some n else none
    | .le (.arrLen a) (.const n) => if a == id then some n else none
    | .lt (.arrLen a) (.const n) => if a == id then some n else none
    | _ => none

theorem arrLenFactBound_sound {facts : List ArrProp} {id n : Nat} {st : ArrState}
    (h : arrLenFactBound facts id = some n) (hValid : ∀ f ∈ facts, f.Holds st) :
    (st.2 id).len ≤ n := by
  obtain ⟨l₁, a, l₂, rfl, hfSome, -⟩ := List.findSome?_eq_some_iff.mp h
  have hHold := hValid a (by simp)
  cases a with
  | eq e₁ e₂ =>
    cases e₁ with
    | arrLen a' =>
      cases e₂ with
      | const m =>
        dsimp only at hfSome
        obtain ⟨rfl, rfl⟩ : a' = id ∧ m = n := by
          by_cases h1 : a' = id
          · subst h1
            simp at hfSome
            exact ⟨rfl, hfSome⟩
          · simp [h1] at hfSome
        simp only [ArrProp.Holds, ArrExpr.eval] at hHold
        omega
      | _ => simp at hfSome
    | const m =>
      cases e₂ with
      | arrLen a' =>
        dsimp only at hfSome
        obtain ⟨rfl, rfl⟩ : a' = id ∧ m = n := by
          by_cases h1 : a' = id
          · subst h1
            simp at hfSome
            exact ⟨rfl, hfSome⟩
          · simp [h1] at hfSome
        simp only [ArrProp.Holds, ArrExpr.eval] at hHold
        omega
      | _ => simp at hfSome
    | _ => simp at hfSome
  | le e₁ e₂ =>
    cases e₁ with
    | arrLen a' =>
      cases e₂ with
      | const m =>
        dsimp only at hfSome
        obtain ⟨rfl, rfl⟩ : a' = id ∧ m = n := by
          by_cases h1 : a' = id
          · subst h1
            simp at hfSome
            exact ⟨rfl, hfSome⟩
          · simp [h1] at hfSome
        simp only [ArrProp.Holds, ArrExpr.eval] at hHold
        omega
      | _ => simp at hfSome
    | _ => simp at hfSome
  | lt e₁ e₂ =>
    cases e₁ with
    | arrLen a' =>
      cases e₂ with
      | const m =>
        dsimp only at hfSome
        obtain ⟨rfl, rfl⟩ : a' = id ∧ m = n := by
          by_cases h1 : a' = id
          · subst h1
            simp at hfSome
            exact ⟨rfl, hfSome⟩
          · simp [h1] at hfSome
        simp only [ArrProp.Holds, ArrExpr.eval] at hHold
        omega
      | _ => simp at hfSome
    | _ => simp at hfSome
  | tt => simp at hfSome
  | ff => simp at hfSome
  | ne _ _ => simp at hfSome
  | not _ => simp at hfSome
  | and _ _ => simp at hfSome
  | or _ _ => simp at hfSome
  | imp _ _ => simp at hfSome
  | forallRange _ _ _ _ => simp at hfSome
  | perm _ _ => simp at hfSome

private def arrLenConstBoundProp : ArrProp → Nat
  | .eq (.arrLen _) (.const n) | .eq (.const n) (.arrLen _)
  | .le (.arrLen _) (.const n) | .le (.const n) (.arrLen _)
  | .lt (.arrLen _) (.const n) | .lt (.const n) (.arrLen _) => n
  | .not p => arrLenConstBoundProp p
  | .and p q | .or p q | .imp p q =>
      max (arrLenConstBoundProp p) (arrLenConstBoundProp q)
  | .forallRange _ lo hi body =>
      max (arrLenConstBoundExpr lo) (max (arrLenConstBoundExpr hi) (arrLenConstBoundProp body))
  | _ => 0
where
  arrLenConstBoundExpr : ArrExpr → Nat
    | _ => 0

private def arrLenConstBound (facts : List ArrProp) : Nat :=
  facts.foldl (fun acc f => max acc (arrLenConstBoundProp f)) 0

private def collectionBoundStep (f : ArrFn) : Nat :=
  max (maxArrInitLength f.flow)
    (max (arrLenConstBound f.preconditions) (arrLenConstBound f.postconditions))

/-- Finite global capacity bound for a parsed package: at least every
initializer length and every array-length constant in pre/postconditions. -/
def collectionBound (fns : List ArrFn) : Nat :=
  max 1 (fns.foldl (fun acc f => max acc (collectionBoundStep f)) 0)

private theorem foldl_max_ge_acc (l : List ArrFn) (init : Nat) :
    init ≤ l.foldl (fun acc f => max acc (collectionBoundStep f)) init := by
  induction l generalizing init with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have h1 := Nat.le_max_left init (collectionBoundStep g)
    have h2 := ih (init := max init (collectionBoundStep g))
    omega

private theorem foldl_max_ge_step {l : List ArrFn} {f : ArrFn} (hf : f ∈ l) (init : Nat) :
    collectionBoundStep f ≤ l.foldl (fun acc f => max acc (collectionBoundStep f)) init := by
  induction l generalizing init with
  | nil => cases hf
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hf with rfl | hf'
    · have h1 := Nat.le_max_right init (collectionBoundStep f)
      have h2 := foldl_max_ge_acc gs (max init (collectionBoundStep f))
      omega
    · exact ih hf' _

theorem maxArrInitLength_le_collectionBound {fns : List ArrFn} {f : ArrFn}
    (hf : f ∈ fns) : maxArrInitLength f.flow ≤ collectionBound fns := by
  unfold collectionBound
  have h := foldl_max_ge_step hf 0
  have h2 : maxArrInitLength f.flow ≤ collectionBoundStep f := by
    unfold collectionBoundStep
    omega
  omega

theorem arrLenConstBound_le_collectionBound {fns : List ArrFn} {f : ArrFn}
    (hf : f ∈ fns) :
    arrLenConstBound f.preconditions ≤ collectionBound fns ∧
    arrLenConstBound f.postconditions ≤ collectionBound fns := by
  unfold collectionBound
  have h := foldl_max_ge_step hf 0
  have h2 : arrLenConstBound f.preconditions ≤ collectionBoundStep f := by
    unfold collectionBoundStep
    omega
  have h3 : arrLenConstBound f.postconditions ≤ collectionBoundStep f := by
    unfold collectionBoundStep
    omega
  omega

/-- Byte-relevant evidence over an accepted derivation: finite length bounds
at write/swap/copy nodes (from facts valid at the node), initializer lengths
against the global bound, loop array-update nodup, and call-shape evidence
against the actual node facts. Loop/call destination capacity is handled by
the allocation exclusion (`byteExcludedArrayIds`), not here. -/
inductive ByteEvidence (bound : Nat) (certs : List ArrFunctionCertificate)
    (widths : ArrWidthCtx) :
    {retEnsures : ArrExpr → List ArrProp} → {facts : List ArrProp} →
    {flow : ArrFlow} → {out : Option (List ArrProp)} →
    ArrAccepted retEnsures facts flow out → Prop where
  | ret {retEnsures facts value}
      {hRet : ∀ g ∈ retEnsures value, proveArrPoint facts g = true} :
      ByteEvidence bound certs widths (@ArrAccepted.ret retEnsures facts value hRet)
  | cont {retEnsures facts} :
      ByteEvidence bound certs widths (@ArrAccepted.cont retEnsures facts)
  | unreachable {retEnsures facts} {hRef : refuteArrFacts facts = true} :
      ByteEvidence bound certs widths (@ArrAccepted.unreachable retEnsures facts hRef)
  | bind {retEnsures facts id value next out}
      {hAccepted : ArrAccepted retEnsures
        ((if value.avoidsVar id then [.eq (.var id) value] else []) ++
          filterArrAvoidsVars [id] facts) next out}
      (hNext : ByteEvidence bound certs widths hAccepted) :
      ByteEvidence bound certs widths
        (@ArrAccepted.bind retEnsures facts id value next out hAccepted)
  | branch {retEnsures facts guard yes no}
      {hDec : guard.isDecidable = true}
      {hYes : ArrAccepted retEnsures (guard :: facts) yes none}
      {hNo : ArrAccepted retEnsures (.not guard :: facts) no none}
      (hYesE : ByteEvidence bound certs widths hYes)
      (hNoE : ByteEvidence bound certs widths hNo) :
      ByteEvidence bound certs widths
        (@ArrAccepted.branch retEnsures facts guard yes no hDec hYes hNo)
  | ifJoin {retEnsures facts guard yes no next outY outN out}
      {hDec : guard.isDecidable = true}
      {hYes : ArrAccepted retEnsures (guard :: facts) yes outY}
      {hNo : ArrAccepted retEnsures (.not guard :: facts) no outN}
      {hNext : ArrAccepted retEnsures (joinArrFacts facts yes no outY outN) next out}
      (hYesE : ByteEvidence bound certs widths hYes)
      (hNoE : ByteEvidence bound certs widths hNo)
      (hNextE : ByteEvidence bound certs widths hNext) :
      ByteEvidence bound certs widths
        (@ArrAccepted.ifJoin retEnsures facts guard yes no next outY outN out
          hDec hYes hNo hNext)
  | obligations {retEnsures facts goals next out}
      {hGoals : ∀ g ∈ goals, proveArrPoint facts g = true}
      {hNext : ArrAccepted retEnsures (goals ++ facts) next out}
      (hNextE : ByteEvidence bound certs widths hNext) :
      ByteEvidence bound certs widths
        (@ArrAccepted.obligations retEnsures facts goals next out hGoals hNext)
  | assert {retEnsures facts goals next out}
      {hGoals : ∀ g ∈ goals, proveArrPoint facts g = true}
      {hNext : ArrAccepted retEnsures (goals ++ facts) next out}
      (hNextE : ByteEvidence bound certs widths hNext) :
      ByteEvidence bound certs widths
        (@ArrAccepted.assert retEnsures facts goals next out hGoals hNext)
  | arrayInit {retEnsures facts arrId elems next out}
      {hAv : ∀ e ∈ elems, e.avoidsArr arrId = true}
      {hNext : ArrAccepted retEnsures
        (.eq (.arrLen arrId) (.const elems.length) ::
          (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
          filterArrAvoidsArrs [arrId] facts) next out}
      (hCap : elems.length ≤ bound)
      (hNextE : ByteEvidence bound certs widths hNext) :
      ByteEvidence bound certs widths
        (@ArrAccepted.arrayInit retEnsures facts arrId elems next out hAv hNext)
  | arrayRead {retEnsures facts dstId arrId idx next out}
      {hBound : proveArrPoint facts (.lt idx (.arrLen arrId)) = true}
      {hNext : ArrAccepted retEnsures
        ((if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
          filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)) next out}
      (hNextE : ByteEvidence bound certs widths hNext) :
      ByteEvidence bound certs widths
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
      (hLen : ∃ n, arrLenFactBound facts src = some n ∧ n ≤ bound)
      (hNextE : ByteEvidence bound certs widths hNext) :
      ByteEvidence bound certs widths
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
      (hLen : ∃ n, arrLenFactBound facts src = some n ∧ n ≤ bound)
      (hNextE : ByteEvidence bound certs widths hNext) :
      ByteEvidence bound certs widths
        (@ArrAccepted.arraySwap retEnsures facts dst src i j next out
          hNe hAvI hAvJ hBoundI hBoundJ hNext)
  | arrayCopy {retEnsures facts dst src next out}
      {hNe : dst ≠ src}
      {hNext : ArrAccepted retEnsures
        (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
          ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
          filterArrAvoidsArrs [dst] facts) next out}
      (hLen : ∃ n, arrLenFactBound facts src = some n ∧ n ≤ bound)
      (hNextE : ByteEvidence bound certs widths hNext) :
      ByteEvidence bound certs widths
        (@ArrAccepted.arrayCopy retEnsures facts dst src next out hNe hNext)
  | whileLoop {retEnsures facts guard invs measure body updates arrUpdates next outBody out}
      {hDec : guard.isDecidable = true}
      {hMeasV : ∀ v ∈ body.assignedVars, measure.avoidsVar v = true}
      {hMeasA : ∀ a ∈ body.assignedArrs, measure.avoidsArr a = true}
      {hSafe : ∀ inv ∈ invs, safeLoopSubst updates inv = true}
      {hInit : ∀ inv ∈ invs, proveArrPoint facts inv = true}
      {hBody : ArrAccepted retEnsures
        (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) body outBody}
      {hPres : ∀ outB, outBody = some outB →
        (∀ inv ∈ invs, proveArrPoint outB (substLoopProp updates arrUpdates inv) = true) ∧
        proveArrPoint outB (.lt (substLoopExpr updates arrUpdates measure) measure) = true}
      {hNext : ArrAccepted retEnsures
        (.not guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) next out}
      (hNodup : (arrUpdates.map Prod.fst).Nodup)
      (hBodyE : ByteEvidence bound certs widths hBody)
      (hNextE : ByteEvidence bound certs widths hNext) :
      ByteEvidence bound certs widths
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
      {hEntry : proveArrPoint facts (.le lo hi) = true}
      {hInit : ∀ inv ∈ invs,
        proveArrPoint (.eq (.var idx) lo :: filterArrAvoidsVars [idx] facts) inv = true}
      {hBody : ArrAccepted retEnsures
        (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        body outBody}
      {hPres : ∀ outB, outBody = some outB →
        ∀ inv ∈ invs, proveArrPoint outB
          (substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv) = true}
      {hNext : ArrAccepted retEnsures
        (.eq (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        next out}
      (hNodup : (arrUpdates.map Prod.fst).Nodup)
      (hBodyE : ByteEvidence bound certs widths hBody)
      (hNextE : ByteEvidence bound certs widths hNext) :
      ByteEvidence bound certs widths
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
      (hCert : ∃ cert, cert ∈ certs ∧ cert.name = callee ∧
        cert.widths.toCtx = widths ∧ cert.flow = body ∧
        cert.flow.returnsThroughVar cert.resultId = true ∧
        pres = instantiateArrCallFacts scalarArgs arrayArgs cert.facts ∧
        arrCallPreSubstSafe scalarArgs arrayArgs cert.facts = true ∧
        arrCallPreFrameSafe scalarArgs arrayArgs pres = true ∧
        arrCallArgsSafe scalarArgs arrayArgs = true ∧
        pres.all (proveArrPoint facts) = true)
      (hNextE : ByteEvidence bound certs widths hNext) :
      ByteEvidence bound certs widths
        (@ArrAccepted.call retEnsures facts callee scalarArgs arrayArgs resultId outputs
          pres posts body next out hCall hNext)

theorem ArrAccepted.out_unique {retEnsures : ArrExpr → List ArrProp} {facts : List ArrProp}
    {flow : ArrFlow} {out1 : Option (List ArrProp)}
    (h1 : ArrAccepted retEnsures facts flow out1) :
    ∀ {out2 : Option (List ArrProp)} (_h2 : ArrAccepted retEnsures facts flow out2),
      out1 = out2 := by
  induction h1 with
  | ret => intro _ h2; cases h2; rfl
  | cont => intro _ h2; cases h2; rfl
  | unreachable => intro _ h2; cases h2; rfl
  | bind _ ih => intro _ h2; cases h2 with | bind hNext2 => exact ih hNext2
  | branch _ _ _ => intro _ h2; cases h2; rfl
  | ifJoin _ _ _ _ ihY ihN ihNext =>
    intro _ h2
    cases h2 with
    | ifJoin _ hYes2 hNo2 hNext2 =>
      have hYeq := ihY hYes2
      have hNeq := ihN hNo2
      subst hYeq
      subst hNeq
      exact ihNext hNext2
  | obligations _ _ ih => intro _ h2; cases h2 with | obligations _ hNext2 => exact ih hNext2
  | assert _ _ ih => intro _ h2; cases h2 with | assert _ hNext2 => exact ih hNext2
  | arrayInit _ _ ih => intro _ h2; cases h2 with | arrayInit _ hNext2 => exact ih hNext2
  | arrayRead _ _ ih => intro _ h2; cases h2 with | arrayRead _ hNext2 => exact ih hNext2
  | arrayWrite _ _ _ _ _ ih =>
    intro _ h2; cases h2 with | arrayWrite _ _ _ _ hNext2 => exact ih hNext2
  | arraySwap _ _ _ _ _ _ ih =>
    intro _ h2; cases h2 with | arraySwap _ _ _ _ _ hNext2 => exact ih hNext2
  | arrayCopy _ _ ih => intro _ h2; cases h2 with | arrayCopy _ hNext2 => exact ih hNext2
  | whileLoop _ _ _ _ _ _ _ _ ihB ihNext =>
    intro _ h2
    cases h2 with
    | whileLoop _ _ _ _ _ _ _ hNext2 => exact ihNext hNext2
  | forRange _ _ _ _ _ _ _ _ _ _ _ _ ihB ihNext =>
    intro _ h2
    cases h2 with
    | forRange _ _ _ _ _ _ _ _ _ _ _ hNext2 => exact ihNext hNext2
  | call _ _ ih => intro _ h2; cases h2 with | call _ hNext2 => exact ih hNext2

set_option maxHeartbeats 1600000 in
/-- Exact-threading builder: runs the checker on each node, threads the
actual accepted fact lists (disjoint facts and join outs included), checks
the finite byte-evidence conditions against those facts, and returns the
checker derivation together with width metadata and byte evidence. Output
agreement between the checker derivation and the recursively built
subderivations is by `ArrAccepted.out_unique`. -/
def buildExact (artifact : ArrWidthArtifact) (bound : Nat)
    (certs : List ArrFunctionCertificate) (pnames : List String) (pwidths : List Nat)
    (retEnsures : ArrExpr → List ArrProp) (facts : List ArrProp) :
    (flow : ArrFlow) → Except String
      (Σ out, Σ' h : ArrAccepted retEnsures facts flow out,
        (flow.checkBlockWith certs pnames pwidths retEnsures facts = .ok ⟨out, h⟩) ∧
        ArrAccepted.WidthMetadata artifact.toCtx h ∧
        ByteEvidence bound certs artifact.toCtx h)
  | .ret value => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts (.ret value) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
      · cases evRes with
        | ret hRet => exact .ret hRet
      · cases evRes with
        | ret hRet => exact .ret (hRet := hRet)
  | .cont => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts .cont with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
      · cases evRes with
        | cont => exact .cont
      · cases evRes with
        | cont => exact .cont
  | .unreachable => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts .unreachable with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
      · cases evRes with
        | unreachable hRef => exact .unreachable hRef
      · cases evRes with
        | unreachable hRef => exact .unreachable (hRef := hRef)
  | .bind id value next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.bind id value next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      by_cases hFit : scalarFitOK artifact.toCtx facts id value = true
      · cases hBuild : buildExact artifact bound certs pnames pwidths retEnsures
            ((if value.avoidsVar id then [.eq (.var id) value] else []) ++
              filterArrAvoidsVars [id] facts) next with
        | error e => exact .error e
        | ok packN =>
          obtain ⟨outN, hN, -, hMetaN, hEvN⟩ := packN
          refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
          · cases evRes with
            | bind hNext =>
              have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
              subst hOutEq
              rw [proof_irrel hN hNext] at hMetaN
              obtain ⟨bits, hw, hor⟩ := scalarFitOK_sound hFit
              exact .bind ⟨bits, hw, hor⟩ hMetaN
          · cases evRes with
            | bind hNext =>
              have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
              subst hOutEq
              rw [proof_irrel hN hNext] at hEvN
              exact .bind hEvN
      · exact .error "bind width fit not found"
  | .obligations goals next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.obligations goals next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      cases hBuild : buildExact artifact bound certs pnames pwidths retEnsures
          (goals ++ facts) next with
      | error e => exact .error e
      | ok packN =>
        obtain ⟨outN, hN, -, hMetaN, hEvN⟩ := packN
        refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
        · cases evRes with
          | obligations hGoals hNext =>
            have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
            subst hOutEq
            rw [proof_irrel hN hNext] at hMetaN
            exact .obligations (hGoals := hGoals) hMetaN
        · cases evRes with
          | obligations hGoals hNext =>
            have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
            subst hOutEq
            rw [proof_irrel hN hNext] at hEvN
            exact .obligations (hGoals := hGoals) hEvN
  | .assert clauses next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.assert clauses next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      cases hBuild : buildExact artifact bound certs pnames pwidths retEnsures
          (clauses ++ facts) next with
      | error e => exact .error e
      | ok packN =>
        obtain ⟨outN, hN, -, hMetaN, hEvN⟩ := packN
        refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
        · cases evRes with
          | assert hClauses hNext =>
            have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
            subst hOutEq
            rw [proof_irrel hN hNext] at hMetaN
            exact .assert (hGoals := hClauses) hMetaN
        · cases evRes with
          | assert hClauses hNext =>
            have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
            subst hOutEq
            rw [proof_irrel hN hNext] at hEvN
            exact .assert (hGoals := hClauses) hEvN
  | .arrayInit arrId elems next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.arrayInit arrId elems next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      by_cases hFit : arrayInitFitOK artifact.toCtx facts arrId elems = true
      · by_cases hCap : elems.length ≤ bound
        · cases hBuild : buildExact artifact bound certs pnames pwidths retEnsures
              (.eq (.arrLen arrId) (.const elems.length) ::
                (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
                filterArrAvoidsArrs [arrId] facts) next with
          | error e => exact .error e
          | ok packN =>
            obtain ⟨outN, hN, -, hMetaN, hEvN⟩ := packN
            refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
            · cases evRes with
              | arrayInit hAv hNext =>
                have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
                subst hOutEq
                rw [proof_irrel hN hNext] at hMetaN
                obtain ⟨bits, hw, hAll⟩ := arrayInitFitOK_sound hFit
                exact .arrayInit (hAv := hAv) ⟨bits, hw, hAll⟩ hMetaN
            · cases evRes with
              | arrayInit hAv hNext =>
                have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
                subst hOutEq
                rw [proof_irrel hN hNext] at hEvN
                exact .arrayInit (hAv := hAv) hCap hEvN
        · exact .error "arrayInit length exceeds collection bound"
      · exact .error "arrayInit width fits not found"
  | .arrayRead dstId arrId idx next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.arrayRead dstId arrId idx next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      by_cases hW : readWidthsOK artifact.toCtx dstId arrId = true
      · cases hBuild : buildExact artifact bound certs pnames pwidths retEnsures
            ((if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
              filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)) next with
        | error e => exact .error e
        | ok packN =>
          obtain ⟨outN, hN, -, hMetaN, hEvN⟩ := packN
          refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
          · cases evRes with
            | arrayRead hBound hNext =>
              have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
              subst hOutEq
              rw [proof_irrel hN hNext] at hMetaN
              exact .arrayRead (hBound := hBound) (readWidthsOK_sound hW) hMetaN
          · cases evRes with
            | arrayRead hBound hNext =>
              have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
              subst hOutEq
              rw [proof_irrel hN hNext] at hEvN
              exact .arrayRead (hBound := hBound) hEvN
      · exact .error "arrayRead width equality not found"
  | .arrayWrite dst src idx value next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.arrayWrite dst src idx value next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      by_cases hW : arrayWidthsOK artifact.toCtx dst src = true
      · by_cases hFit : arrayWriteFitOK artifact.toCtx facts dst value = true
        · cases hLenB : arrLenFactBound facts src with
          | none => exact .error "arrayWrite source length bound not found"
          | some n =>
            by_cases hn : n ≤ bound
            · cases hBuild : buildExact artifact bound certs pnames pwidths retEnsures
                  (.eq (.arrLen dst) (.arrLen src) ::
                    .eq (.select (.var dst) idx) value ::
                    disjointWriteFacts dst src idx facts ++
                    writePreservesForall dst src idx facts ++
                    filterArrAvoidsArrs [dst] (.lt idx (.arrLen src) :: facts)) next with
              | error e => exact .error e
              | ok packN =>
                obtain ⟨outN, hN, -, hMetaN, hEvN⟩ := packN
                refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
                · cases evRes with
                  | arrayWrite hNe hAvIdx hAvVal hBound hNext =>
                    have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
                    subst hOutEq
                    rw [proof_irrel hN hNext] at hMetaN
                    obtain ⟨bits, hw, hor⟩ := arrayWriteFitOK_sound hFit
                    exact .arrayWrite (hNe := hNe) (hAvIdx := hAvIdx) (hAvVal := hAvVal) (hBound := hBound) (arrayWidthsOK_sound hW) ⟨bits, hw, hor⟩ hMetaN
                · cases evRes with
                  | arrayWrite hNe hAvIdx hAvVal hBound hNext =>
                    have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
                    subst hOutEq
                    rw [proof_irrel hN hNext] at hEvN
                    exact .arrayWrite (hNe := hNe) (hAvIdx := hAvIdx) (hAvVal := hAvVal) (hBound := hBound) ⟨n, hLenB, hn⟩ hEvN
            · exact .error "arrayWrite source length exceeds collection bound"
        · exact .error "arrayWrite width fit not found"
      · exact .error "arrayWrite width equality not found"
  | .arraySwap dst src i j next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.arraySwap dst src i j next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      by_cases hW : arrayWidthsOK artifact.toCtx dst src = true
      · cases hLenB : arrLenFactBound facts src with
        | none => exact .error "arraySwap source length bound not found"
        | some n =>
          by_cases hn : n ≤ bound
          · cases hBuild : buildExact artifact bound certs pnames pwidths retEnsures
                (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
                  .eq (.select (.var dst) i) (.select (.var src) j) ::
                  .eq (.select (.var dst) j) (.select (.var src) i) ::
                  disjointSwapFacts dst src i j facts ++
                  filterArrAvoidsArrs [dst] (.lt i (.arrLen src) :: .lt j (.arrLen src) :: facts)) next with
            | error e => exact .error e
            | ok packN =>
              obtain ⟨outN, hN, -, hMetaN, hEvN⟩ := packN
              refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
              · cases evRes with
                | arraySwap hNe hAvI hAvJ hBoundI hBoundJ hNext =>
                  have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
                  subst hOutEq
                  rw [proof_irrel hN hNext] at hMetaN
                  exact .arraySwap (hNe := hNe) (hAvI := hAvI) (hAvJ := hAvJ) (hBoundI := hBoundI) (hBoundJ := hBoundJ) (arrayWidthsOK_sound hW) hMetaN
              · cases evRes with
                | arraySwap hNe hAvI hAvJ hBoundI hBoundJ hNext =>
                  have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
                  subst hOutEq
                  rw [proof_irrel hN hNext] at hEvN
                  exact .arraySwap (hNe := hNe) (hAvI := hAvI) (hAvJ := hAvJ) (hBoundI := hBoundI) (hBoundJ := hBoundJ) ⟨n, hLenB, hn⟩ hEvN
          · exact .error "arraySwap source length exceeds collection bound"
      · exact .error "arraySwap width equality not found"
  | .arrayCopy dst src next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.arrayCopy dst src next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      by_cases hW : arrayWidthsOK artifact.toCtx dst src = true
      · cases hLenB : arrLenFactBound facts src with
        | none => exact .error "arrayCopy source length bound not found"
        | some n =>
          by_cases hn : n ≤ bound
          · cases hBuild : buildExact artifact bound certs pnames pwidths retEnsures
                (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
                  ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
                  filterArrAvoidsArrs [dst] facts) next with
            | error e => exact .error e
            | ok packN =>
              obtain ⟨outN, hN, -, hMetaN, hEvN⟩ := packN
              refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
              · cases evRes with
                | arrayCopy hNe hNext =>
                  have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
                  subst hOutEq
                  rw [proof_irrel hN hNext] at hMetaN
                  exact .arrayCopy (hNe := hNe) (arrayWidthsOK_sound hW) hMetaN
              · cases evRes with
                | arrayCopy hNe hNext =>
                  have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hN
                  subst hOutEq
                  rw [proof_irrel hN hNext] at hEvN
                  exact .arrayCopy (hNe := hNe) ⟨n, hLenB, hn⟩ hEvN
          · exact .error "arrayCopy source length exceeds collection bound"
      · exact .error "arrayCopy width equality not found"
  | .branch guard yes no => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.branch guard yes no) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      cases hBuildY : buildExact artifact bound certs pnames pwidths retEnsures
          (guard :: facts) yes with
      | error e => exact .error e
      | ok packY =>
        cases hBuildN : buildExact artifact bound certs pnames pwidths retEnsures
            (.not guard :: facts) no with
        | error e => exact .error e
        | ok packN =>
          obtain ⟨outY, hY, -, hMetaY, hEvY⟩ := packY
          obtain ⟨outN, hNo, -, hMetaN, hEvN⟩ := packN
          cases outY with
          | some _ => exact .error "branch yes arm does not return"
          | none =>
            cases outN with
            | some _ => exact .error "branch no arm does not return"
            | none =>
              refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
              · cases evRes with
                | branch hDec hYes hNoC =>
                  rw [proof_irrel hY hYes] at hMetaY
                  rw [proof_irrel hNo hNoC] at hMetaN
                  exact .branch (hDec := hDec) hMetaY hMetaN
              · cases evRes with
                | branch hDec hYes hNoC =>
                  rw [proof_irrel hY hYes] at hEvY
                  rw [proof_irrel hNo hNoC] at hEvN
                  exact .branch (hDec := hDec) hEvY hEvN
  | .ifJoin guard yes no next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.ifJoin guard yes no next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      cases hBuildY : buildExact artifact bound certs pnames pwidths retEnsures
          (guard :: facts) yes with
      | error e => exact .error e
      | ok packY =>
        cases hBuildN : buildExact artifact bound certs pnames pwidths retEnsures
            (.not guard :: facts) no with
        | error e => exact .error e
        | ok packN =>
          obtain ⟨outY, hY, -, hMetaY, hEvY⟩ := packY
          obtain ⟨outN, hNo, -, hMetaN, hEvN⟩ := packN
          cases hBuildNext : buildExact artifact bound certs pnames pwidths retEnsures
              (joinArrFacts facts yes no outY outN) next with
          | error e => exact .error e
          | ok packNext =>
            obtain ⟨outNext, hNextEv, -, hMetaNext, hEvNext⟩ := packNext
            refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
            · cases evRes with
              | ifJoin hDec hYes hNoC hNext =>
                have hOutY := ArrAccepted.out_unique hY hYes
                subst hOutY
                have hOutN := ArrAccepted.out_unique hNo hNoC
                subst hOutN
                have hOutEq := ArrAccepted.out_unique hNextEv hNext
                subst hOutEq
                rw [proof_irrel hY hYes] at hMetaY
                rw [proof_irrel hNo hNoC] at hMetaN
                rw [proof_irrel hNextEv hNext] at hMetaNext
                exact .ifJoin (hDec := hDec) hMetaY hMetaN hMetaNext
            · cases evRes with
              | ifJoin hDec hYes hNoC hNext =>
                have hOutY := ArrAccepted.out_unique hY hYes
                subst hOutY
                have hOutN := ArrAccepted.out_unique hNo hNoC
                subst hOutN
                have hOutEq := ArrAccepted.out_unique hNextEv hNext
                subst hOutEq
                rw [proof_irrel hY hYes] at hEvY
                rw [proof_irrel hNo hNoC] at hEvN
                rw [proof_irrel hNextEv hNext] at hEvNext
                exact .ifJoin (hDec := hDec) hEvY hEvN hEvNext
  | .whileLoop guard invs measure body updates arrUpdates next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.whileLoop guard invs measure body updates arrUpdates next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      by_cases hScalarOK : loopScalarFitOK artifact.toCtx
          (some (threadAvail (guard :: invs ++ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst) (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) body)) updates = true
      · by_cases hArrOK : arrayEqOK artifact.toCtx arrUpdates = true
        · by_cases hNodup : (arrUpdates.map Prod.fst).Nodup
          · cases hBuildB : buildExact artifact bound certs pnames pwidths retEnsures
                (guard :: invs ++ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst) (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) body with
            | error e => exact .error e
            | ok packB =>
              cases hBuildN : buildExact artifact bound certs pnames pwidths retEnsures
                  (.not guard :: invs ++ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst) (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) next with
              | error e => exact .error e
              | ok packN =>
                obtain ⟨outBody, hBody, -, hMetaB, hEvB⟩ := packB
                obtain ⟨outN, hNextEv, -, hMetaN, hEvN⟩ := packN
                have hScalarMetaP : ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ updates → ∀ bits,
                    artifact.toCtx.scalarBits id = some bits →
                    (∃ src, e = .var src ∧ artifact.toCtx.scalarBits src = some bits) ∨
                      ∀ outB, outBody = some outB →
                        ArrProp.lt e (.const (2 ^ bits)) ∈ outB := by
                  intro id e hMem bits hW
                  rcases loopScalarFitOK_sound hScalarOK id e hMem bits hW with
                    ⟨outB, hOutB, hLt⟩ | hCopy
                  · refine Or.inr (fun outB' hOB => ?_)
                    have hSub := threadAvail_subset_out hBody hOB
                      (guard :: invs ++ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst) (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) (fun p hp => hp)
                    have hOutEq2 : threadAvail (guard :: invs ++ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst) (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) body = outB :=
                      Option.some.inj hOutB
                    exact hSub _ (hOutEq2.symm ▸ hLt)
                  · exact Or.inl hCopy
                refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
                · cases evRes with
                  | whileLoop hDec hMeasV hMeasA hSafe hInit hBodyC hPres hNextC =>
                    have hOutBodyEq := ArrAccepted.out_unique hBody hBodyC
                    subst hOutBodyEq
                    have hOutEq : outRes = outN := ArrAccepted.out_unique hNextC hNextEv
                    subst hOutEq
                    rw [proof_irrel hBody hBodyC] at hMetaB
                    rw [proof_irrel hNextEv hNextC] at hMetaN
                    exact .whileLoop (hDec := hDec) (hMeasV := hMeasV) (hMeasA := hMeasA) (hSafe := hSafe) (hInit := hInit) (hPres := hPres) hScalarMetaP (arrayEqOK_sound hArrOK) hMetaB hMetaN
                · cases evRes with
                  | whileLoop hDec hMeasV hMeasA hSafe hInit hBodyC hPres hNextC =>
                    have hOutBodyEq := ArrAccepted.out_unique hBody hBodyC
                    subst hOutBodyEq
                    have hOutEq : outRes = outN := ArrAccepted.out_unique hNextC hNextEv
                    subst hOutEq
                    rw [proof_irrel hBody hBodyC] at hEvB
                    rw [proof_irrel hNextEv hNextC] at hEvN
                    exact .whileLoop (hDec := hDec) (hMeasV := hMeasV) (hMeasA := hMeasA) (hSafe := hSafe) (hInit := hInit) (hPres := hPres) hNodup hEvB hEvN
          · exact .error "whileLoop array updates are not nodup"
        · exact .error "whileLoop array update width equality not found"
      · exact .error "whileLoop scalar update width fit not found"
  | .forRange idx lo hi invs body updates arrUpdates next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.forRange idx lo hi invs body updates arrUpdates next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      by_cases hIdxOK : idxFitOK artifact.toCtx facts idx lo = true
      · by_cases hScalarOK : loopScalarFitOK artifact.toCtx
            (some (threadAvail (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst) (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)) body))
            ((idx, .add (.var idx) (.const 1)) :: updates) = true
        · by_cases hArrOK : arrayEqOK artifact.toCtx arrUpdates = true
          · by_cases hNodup : (arrUpdates.map Prod.fst).Nodup
            · cases hBuildB : buildExact artifact bound certs pnames pwidths retEnsures
                  (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst) (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)) body with
              | error e => exact .error e
              | ok packB =>
                cases hBuildN : buildExact artifact bound certs pnames pwidths retEnsures
                    (.eq (.var idx) hi :: invs ++ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst) (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)) next with
                | error e => exact .error e
                | ok packN =>
                  obtain ⟨outBody, hBody, -, hMetaB, hEvB⟩ := packB
                  obtain ⟨outN, hNextEv, -, hMetaN, hEvN⟩ := packN
                  have hIdxMetaP : ∀ bits, artifact.toCtx.scalarBits idx = some bits →
                      (ArrProp.lt lo (.const (2 ^ bits)) ∈ facts ∨
                        ∃ src, lo = .var src ∧ artifact.toCtx.scalarBits src = some bits) :=
                    fun bits hW => idxFitOK_sound hIdxOK bits hW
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
                      have hSub := threadAvail_subset_out hBody hOB
                        (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst) (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)) (fun p hp => hp)
                      have hOutEq2 : threadAvail (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst) (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts)) body = outB :=
                        Option.some.inj hOutB
                      exact hSub _ (hOutEq2.symm ▸ hLt)
                    · exact Or.inl hCopy
                  refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
                  · cases evRes with
                    | forRange hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs hHiAvArrs hSafeInvs hEntry hInitF hBodyC hPres hNextC =>
                      have hOutBodyEq := ArrAccepted.out_unique hBody hBodyC
                      subst hOutBodyEq
                      have hOutEq : outRes = outN := ArrAccepted.out_unique hNextC hNextEv
                      subst hOutEq
                      rw [proof_irrel hBody hBodyC] at hMetaB
                      rw [proof_irrel hNextEv hNextC] at hMetaN
                      exact .forRange (hIdxNotInBody := hIdxNotInBody) (hIdxNotInUpd := hIdxNotInUpd) (hLoAvVars := hLoAvVars) (hHiAvVars := hHiAvVars) (hLoAvArrs := hLoAvArrs) (hHiAvArrs := hHiAvArrs) (hSafeInvs := hSafeInvs) (hEntry := hEntry) (hInit := hInitF) (hPres := hPres) hIdxMetaP hScalarMetaP (arrayEqOK_sound hArrOK) hMetaB hMetaN
                  · cases evRes with
                    | forRange hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs hHiAvArrs hSafeInvs hEntry hInitF hBodyC hPres hNextC =>
                      have hOutBodyEq := ArrAccepted.out_unique hBody hBodyC
                      subst hOutBodyEq
                      have hOutEq : outRes = outN := ArrAccepted.out_unique hNextC hNextEv
                      subst hOutEq
                      rw [proof_irrel hBody hBodyC] at hEvB
                      rw [proof_irrel hNextEv hNextC] at hEvN
                      exact .forRange (hIdxNotInBody := hIdxNotInBody) (hIdxNotInUpd := hIdxNotInUpd) (hLoAvVars := hLoAvVars) (hHiAvVars := hHiAvVars) (hLoAvArrs := hLoAvArrs) (hHiAvArrs := hHiAvArrs) (hSafeInvs := hSafeInvs) (hEntry := hEntry) (hInit := hInitF) (hPres := hPres) hNodup hEvB hEvN
            · exact .error "forRange array updates are not nodup"
          · exact .error "forRange array update width equality not found"
        · exact .error "forRange scalar update width fit not found"
      · exact .error "forRange index width fit not found"
  | .call callee scalarArgs arrayArgs resultId outputs pres posts body next => by
    cases hRes : ArrFlow.checkBlockWith certs pnames pwidths retEnsures facts
        (.call callee scalarArgs arrayArgs resultId outputs pres posts body next) with
    | error e => exact .error e
    | ok pack =>
      obtain ⟨outRes, evRes⟩ := pack
      cases hFind : certs.find? (fun c => c.name == callee) with
      | none => exact .error s!"no certificate for callee '{callee}'"
      | some cert =>
        have hFindP := List.find?_some hFind
        simp only [beq_iff_eq] at hFindP
        have hCertMem : cert ∈ certs := List.mem_of_find?_eq_some hFind
        by_cases hShape : callShapeOK cert scalarArgs arrayArgs resultId outputs pres
            posts body facts = true
        · by_cases hScalar : listScalarFitOK artifact.toCtx facts scalarArgs = true
          · by_cases hArr : arrayEqOK artifact.toCtx arrayArgs = true
            · by_cases hOutE : arrayEqOK artifact.toCtx outputs = true
              · by_cases hResW : (artifact.toCtx.scalarBits resultId ==
                  artifact.toCtx.scalarBits cert.resultId) = true
                · cases hResBits : artifact.toCtx.scalarBits cert.resultId with
                  | none => exact .error "callee result width not found"
                  | some rb =>
                    by_cases hResPost : ArrProp.lt (.var cert.resultId)
                        (.const (2 ^ rb)) ∈ cert.postconditions
                    · by_cases hScalarEntries :
                        (cert.widths.scalarEntries == artifact.scalarEntries) = true
                      · by_cases hArrayEntries :
                          (cert.widths.arrayEntries == artifact.arrayEntries) = true
                        · have hWidthsEq : artifact.toCtx = cert.widths.toCtx :=
                            ArrWidthArtifact.toCtx_eq_of_entries_eq
                              (beq_iff_eq.mp hScalarEntries).symm (beq_iff_eq.mp hArrayEntries).symm
                          have hShape' := hShape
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
                          have hPre : pres.all (proveArrPoint facts) = true := hShape'.2
                          have hInputFacts :=
                            callInputState_facts_of_shape (cert := cert)
                              (fun p hp => hp) hPreEq hPreSafe hPreFrame hArgsSafe hPre
                          have hBodyPresP : ∀ (fuel : Nat) (st st' : ArrState) (result : Option Nat),
                              (∀ f ∈ facts, f.Holds st) → WellTypedArrState artifact.toCtx st →
                              body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) =
                                some (st', result) → WellTypedArrState artifact.toCtx st' :=
                            callBodyPres_of_calleeCertificate hWidthsEq
                              (ArrAccepted.WidthContracts.of_metadata cert.widthMetadata) hFlowEq
                              (fun st hv ht id e hMem bits hW => by
                                rcases listScalarFitOK_sound hScalar id e hMem bits hW with
                                  hLt | ⟨src, rfl, hSrcW⟩
                                · exact hv _ hLt
                                · exact ht.1 src bits hSrcW)
                              (arrayEqOK_sound hArr) hInputFacts
                          have hResultFitP : ∀ (fuel : Nat) (st st' : ArrState) (result : Nat),
                              (∀ f ∈ facts, f.Holds st) →
                              body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) =
                                some (st', some result) →
                              ∀ bits, artifact.toCtx.scalarBits resultId = some bits →
                                Aethel.PointCollections.fitsWidth bits result :=
                            callResultFit_of_calleeCertificate hWidthsEq hFlowEq
                              (fun fuel st st' r hr =>
                                ArrFlow.runAux_return_through_var cert.resultId hReturns fuel st st' r hr)
                              (fun bits hW => by
                                have hResEq : artifact.toCtx.scalarBits resultId =
                                    artifact.toCtx.scalarBits cert.resultId := beq_iff_eq.mp hResW
                                rw [← hResEq]; exact hW)
                              (fun bits hW => by
                                have hBits : bits = rb :=
                                  (Option.some.inj (hResBits.symm.trans hW)).symm
                                subst bits
                                exact hResPost)
                              hInputFacts
                          cases hBuildN : buildExact artifact bound certs pnames pwidths retEnsures
                              (posts ++ filterArrAvoidsArrs
                                (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
                                (filterArrAvoidsVars (resultId ::
                                  (scalarArgs.map Prod.fst ++ body.assignedVars)) facts)) next with
                          | error e => exact .error e
                          | ok packN =>
                            obtain ⟨outN, hNextEv, -, hMetaN, hEvN⟩ := packN
                            refine .ok ⟨outRes, evRes, rfl, ?_, ?_⟩
                            · cases evRes with
                              | call hCall hNext =>
                                have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hNextEv
                                subst hOutEq
                                rw [proof_irrel hNextEv hNext] at hMetaN
                                exact .call (hCall := hCall) (fun id e hMem bits hW =>
                                  listScalarFitOK_sound hScalar id e hMem bits hW)
                                  (arrayEqOK_sound hArr) (arrayEqOK_sound hOutE)
                                  hBodyPresP hResultFitP hMetaN
                            · cases evRes with
                              | call hCall hNext =>
                                have hOutEq : outRes = outN := ArrAccepted.out_unique hNext hNextEv
                                subst hOutEq
                                rw [proof_irrel hNextEv hNext] at hEvN
                                exact .call (hCall := hCall) ⟨cert, hCertMem, hFindP, hWidthsEq.symm, hFlowEq.symm,
                                  hReturns, hPreEq, hPreSafe, hPreFrame, hArgsSafe, hPre⟩ hEvN
                        · exact .error "call array entries mismatch"
                      · exact .error "call scalar entries mismatch"
                    · exact .error "callee result postcondition not found"
                · exact .error "call result width mismatch"
              · exact .error "call output width equality not found"
            · exact .error "call array argument width equality not found"
          · exact .error "call scalar argument width fit not found"
        · exact .error "call shape mismatch"

def checkParsedSource (src : String) : Except String Bool := do
  let fns ← parseFunctions (tokenize src)
  let widthArtifact ← mergeArrFnWidths fns
  if !fns.all (widthMetadataSupported widthArtifact) then
    throw "unknown or incompatible function width metadata"
  let mut certs : List ArrFunctionCertificate := []
  for fn in fns do
    let ⟨widthEntryEvidence⟩ ← functionWidthEntryEvidence widthArtifact fn
    let scalarParams := fn.params.filter (!·.isArray)
    let paramNames := scalarParams.map (·.name)
    let paramWidths := scalarParams.map (·.bits)
    let paramBounds := scalarParams.map fun p =>
      ArrProp.lt (.var p.id) (.const (2 ^ p.bits))
    let arrayLengthPosts := (fn.params.filter (fun p => p.isArray && p.isMut)).map fun p =>
      let finalId := ((fn.arrayParamResults.find? (·.1 == p.id)).map Prod.snd).getD p.id
      ArrProp.eq (.arrLen finalId) (.arrLen p.id)
    let posts := fn.postconditions ++ arrayLengthPosts ++
      [.lt (.var fn.resultId) (.const (2 ^ fn.resultBits))]
    let facts := paramBounds ++ fn.preconditions
    let ⟨out, accepted⟩ ← fn.flow.checkBlockWith certs paramNames paramWidths
      (fun _ => posts) facts
    match hOut : out with
    | some _ => throw s!"function '{fn.name}' may continue without returning"
    | none =>
      have accepted' : ArrAccepted (fun _ => posts) facts fn.flow none := by
        simpa using (hOut ▸ accepted)
      let ⟨widthMeta⟩ : PLift (ArrAccepted.WidthMetadata widthArtifact.toCtx accepted') ←
        match buildFlowOKs widthArtifact certs paramNames paramWidths
            (fun _ => posts) facts facts fn.flow with
        | .ok ⟨hFlowOK⟩ =>
          pure ⟨buildWidthMetadata (fun c _ => c.widthMetadata) accepted' facts facts
            (fun p hp => hp) (fun p hp => hp) hFlowOK⟩
        | .error e =>
          match buildExact widthArtifact (collectionBound fns) certs paramNames paramWidths
              (fun _ => posts) facts fn.flow with
          | .ok ⟨out2, accepted2, _, widthMeta2, _⟩ =>
            match hOut2 : out2 with
            | some _ => throw s!"function '{fn.name}' may continue without returning"
            | none =>
              have accepted2' : ArrAccepted (fun _ => posts) facts fn.flow none := by
                cases hOut2; exact accepted2
              have widthMeta2' : ArrAccepted.WidthMetadata widthArtifact.toCtx accepted2' := by
                cases hOut2; exact widthMeta2
              have hEq : accepted' = accepted2' := proof_irrel accepted' accepted2'
              pure ⟨hEq ▸ widthMeta2'⟩
          | .error _ => throw e
      certs := certs ++ [⟨fn.name, scalarParams.map (·.id),
        (fn.params.filter (·.isArray)).map (·.id), fn.arrayParamResults,
        fn.resultId, fn.preconditions, posts, facts, fn.flow, none,
          widthArtifact, fn.scalarWidthEntries, fn.arrayWidthEntries,
          widthEntryEvidence, fn.scalarCopies, fn.arrayCopies,
          accepted',
          fun fuel st hValid => accepted'.safe_and_cont fuel st hValid,
          fun fuel st st' result hValid hRun =>
            accepted'.return_posts fuel st st' result hValid hRun, widthMeta⟩]
  return true


end CollSource

end Aethel.PointCollections

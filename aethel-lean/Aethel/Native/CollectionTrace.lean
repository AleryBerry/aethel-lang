import Aethel.Laws.PointMIR
import Aethel.Layout.CollectionBytes
import Aethel.Borrow.ResourceFrame

namespace Aethel.CollectionTrace

open Aethel.PointCollections Aethel.CollectionBytes Aethel.PointPackage

/-! ## Byte-contract builder from width contracts and byte evidence

Induction on the accepted derivation, inverting the Task 3 width contracts
and the Task 5 `ByteEvidence` (exact fact threading from `buildExact`) at
each node. Join-fact validity is the exported `joinArrFacts_holds_yes/no`.
Capacity fields with a facts-validity hypothesis (write/swap/copy) are
discharged from the finite `arrLenFactBound` evidence against the global
plan bound; loop/call capacity fields (which quantify over all typed states)
are discharged vacuously by the allocation exclusion. -/

set_option maxHeartbeats 1600000 in
private theorem buildByteContracts_arrayWrite {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat} {retEnsures : ArrExpr → List ArrProp}
    {facts : List ArrProp} {dst src : Nat} {idx val : ArrExpr} {next : ArrFlow}
    {out : Option (List ArrProp)}
    (halloc : AllocMapValid allocOf widths bound)
    {hNe : dst ≠ src} {hAvIdx : idx.avoidsArr dst = true} {hAvVal : val.avoidsArr dst = true}
    {hBound : proveArrPoint facts (.lt idx (.arrLen src)) = true}
    {hNext : ArrAccepted retEnsures
      (.eq (.arrLen dst) (.arrLen src) :: .eq (.select (.var dst) idx) val ::
        disjointWriteFacts dst src idx facts ++ writePreservesForall dst src idx facts ++
        filterArrAvoidsArrs [dst] (.lt idx (.arrLen src) :: facts)) next out}
    (hLenE : ∃ n, CollSource.arrLenFactBound facts src = some n ∧ n ≤ bound)
    (hWidthsW : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
    (hFitW : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
      ∃ bits, widths.arrayBits dst = some bits ∧ ArrExpr.fitsOn widths st bits val)
    (hNextB : ByteContracts allocOf widths hNext) :
    ByteContracts allocOf widths
      (@ArrAccepted.arrayWrite retEnsures facts dst src idx val next out
        hNe hAvIdx hAvVal hBound hNext) := by
  refine .arrayWrite (hNe := hNe) (hAvIdx := hAvIdx) (hAvVal := hAvVal) (hBound := hBound)
    hWidthsW hFitW ?_ hNextB
  intro st hvalid _ aDst haDst
  obtain ⟨n, hnB, hnLe⟩ := hLenE
  have hlen := CollSource.arrLenFactBound_sound hnB hvalid
  have hcap := halloc.capacity_eq haDst
  omega

private theorem buildByteContracts_arraySwap {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat} {retEnsures : ArrExpr → List ArrProp}
    {facts : List ArrProp} {dst src : Nat} {i j : ArrExpr} {next : ArrFlow}
    {out : Option (List ArrProp)}
    (halloc : AllocMapValid allocOf widths bound)
    {hNe : dst ≠ src} {hAvI : i.avoidsArr dst = true} {hAvJ : j.avoidsArr dst = true}
    {hBoundI : proveArrPoint facts (.lt i (.arrLen src)) = true}
    {hBoundJ : proveArrPoint facts (.lt j (.arrLen src)) = true}
    {hNext : ArrAccepted retEnsures
      (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
        .eq (.select (.var dst) i) (.select (.var src) j) ::
        .eq (.select (.var dst) j) (.select (.var src) i) ::
        disjointSwapFacts dst src i j facts ++
        filterArrAvoidsArrs [dst] (.lt i (.arrLen src) :: .lt j (.arrLen src) :: facts)) next out}
    (hLenE : ∃ n, CollSource.arrLenFactBound facts src = some n ∧ n ≤ bound)
    (hWidthsW : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
    (hNextB : ByteContracts allocOf widths hNext) :
    ByteContracts allocOf widths
      (@ArrAccepted.arraySwap retEnsures facts dst src i j next out
        hNe hAvI hAvJ hBoundI hBoundJ hNext) := by
  refine .arraySwap (hNe := hNe) (hAvI := hAvI) (hAvJ := hAvJ) (hBoundI := hBoundI)
    (hBoundJ := hBoundJ) hWidthsW ?_ hNextB
  intro st hvalid _ aDst haDst
  obtain ⟨n, hnB, hnLe⟩ := hLenE
  have hlen := CollSource.arrLenFactBound_sound hnB hvalid
  have hcap := halloc.capacity_eq haDst
  omega

private theorem buildByteContracts_arrayCopy {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat} {retEnsures : ArrExpr → List ArrProp}
    {facts : List ArrProp} {dst src : Nat} {next : ArrFlow}
    {out : Option (List ArrProp)}
    (halloc : AllocMapValid allocOf widths bound)
    {hNe : dst ≠ src}
    {hNext : ArrAccepted retEnsures
      (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
        ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
        filterArrAvoidsArrs [dst] facts) next out}
    (hLenE : ∃ n, CollSource.arrLenFactBound facts src = some n ∧ n ≤ bound)
    (hWidthsW : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
    (hNextB : ByteContracts allocOf widths hNext) :
    ByteContracts allocOf widths
      (@ArrAccepted.arrayCopy retEnsures facts dst src next out hNe hNext) := by
  refine .arrayCopy (hNe := hNe) hWidthsW ?_ hNextB
  intro st hvalid _ aDst haDst
  obtain ⟨n, hnB, hnLe⟩ := hLenE
  have hlen := CollSource.arrLenFactBound_sound hnB hvalid
  have hcap := halloc.capacity_eq haDst
  omega

private theorem buildByteContracts_ifJoin {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {retEnsures : ArrExpr → List ArrProp}
    {facts : List ArrProp} {guard : ArrProp} {yes no next : ArrFlow}
    {outYI outNI outI outYW outNW : Option (List ArrProp)}
    {hDecI : guard.isDecidable = true}
    {hYesI : ArrAccepted retEnsures (guard :: facts) yes outYI}
    {hNoI : ArrAccepted retEnsures (.not guard :: facts) no outNI}
    {hNextI : ArrAccepted retEnsures (joinArrFacts facts yes no outYI outNI) next outI}
    {_hDecW : guard.isDecidable = true}
    {hYesW' : ArrAccepted retEnsures (guard :: facts) yes outYW}
    {hNoW' : ArrAccepted retEnsures (.not guard :: facts) no outNW}
    {hNextW' : ArrAccepted retEnsures (joinArrFacts facts yes no outYW outNW) next outI}
    (hYesW : ArrAccepted.WidthContracts widths hYesW')
    (hNoW : ArrAccepted.WidthContracts widths hNoW')
    (hNextW : ArrAccepted.WidthContracts widths hNextW')
    (ihY : ArrAccepted.WidthContracts widths hYesI → ByteContracts allocOf widths hYesI)
    (ihN : ArrAccepted.WidthContracts widths hNoI → ByteContracts allocOf widths hNoI)
    (ihNext : ArrAccepted.WidthContracts widths hNextI → ByteContracts allocOf widths hNextI) :
    ByteContracts allocOf widths
      (@ArrAccepted.ifJoin retEnsures facts guard yes no next outYI outNI outI
        hDecI hYesI hNoI hNextI) := by
  have hOutYEq := CollSource.ArrAccepted.out_unique hYesW' hYesI
  subst hOutYEq
  have hOutNEq := CollSource.ArrAccepted.out_unique hNoW' hNoI
  subst hOutNEq
  exact .ifJoin (hDec := hDecI) joinArrFacts_holds_yes joinArrFacts_holds_no
    (ihY (proof_irrel hYesW' hYesI ▸ hYesW))
    (ihN (proof_irrel hNoW' hNoI ▸ hNoW))
    (ihNext (proof_irrel hNextW' hNextI ▸ hNextW))

set_option maxHeartbeats 800000 in
theorem buildByteContracts {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat} {certs : List ArrFunctionCertificate}
    (halloc : AllocMapValid allocOf widths bound)
    (hCalleeByte : ∀ c ∈ certs, ByteContracts allocOf widths c.accepted) :
    ∀ {retEnsures : ArrExpr → List ArrProp} {facts : List ArrProp}
      {flow : ArrFlow} {out : Option (List ArrProp)}
      {h : ArrAccepted retEnsures facts flow out},
      CollSource.ByteEvidence bound certs widths h →
      ArrAccepted.WidthContracts widths h →
      (∀ id ∈ CollSource.byteExcludedArrayIds flow, allocOf id = none) →
      ByteContracts allocOf widths h := by
  intro retEnsures facts flow out h hE
  induction hE with
  | ret =>
    intro hW _
    cases hW with
    | ret hRet => exact .ret hRet
  | cont =>
    intro _ _
    exact .cont
  | unreachable =>
    intro hW _
    cases hW with
    | unreachable hRef => exact .unreachable hRef
  | bind hNextE ih =>
    intro hW hExcl
    cases hW with
    | bind hFitW hNextW =>
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact .bind hFitW (ih hNextW hExcl)
  | branch hYesE hNoE ihY ihN =>
    intro hW hExcl
    cases hW with
    | branch hYesW hNoW =>
      rename_i facts2 guard2 yes2 no2 hDec1 hYes1 hNo1 hDec2 hYes2 hNo2
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact .branch (hDec := hDec1)
        (ihY (proof_irrel hYes2 hYes1 ▸ hYesW) (fun id hid => hExcl id (List.mem_append_left _ hid)))
        (ihN (proof_irrel hNo2 hNo1 ▸ hNoW) (fun id hid => hExcl id (List.mem_append_right _ hid)))
  | ifJoin hYesE hNoE hNextE ihY ihN ihNext =>
    intro hW hExcl
    cases hW with
    | ifJoin hYesW hNoW hNextW =>
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact buildByteContracts_ifJoin (hDecI := by assumption) (_hDecW := by assumption)
        hYesW hNoW hNextW
        (fun h => ihY h (fun id hid => hExcl id (List.mem_append_left _ (List.mem_append_left _ hid))))
        (fun h => ihN h (fun id hid => hExcl id (List.mem_append_left _ (List.mem_append_right _ hid))))
        (fun h => ihNext h (fun id hid => hExcl id (List.mem_append_right _ hid)))
  | obligations hNextE ih =>
    intro hW hExcl
    cases hW with
    | obligations hNextW =>
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact .obligations (hGoals := by assumption) (ih hNextW hExcl)
  | assert hNextE ih =>
    intro hW hExcl
    cases hW with
    | assert hNextW =>
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact .assert (hGoals := by assumption) (ih hNextW hExcl)
  | arrayInit hCapE hNextE ih =>
    intro hW hExcl
    cases hW with
    | arrayInit hFitsW hNextW =>
      refine .arrayInit (hAv := by assumption) hFitsW ?_ (ih hNextW (by
        simp only [CollSource.byteExcludedArrayIds] at hExcl
        exact hExcl))
      intro a ha
      rw [halloc.capacity_eq ha]
      exact hCapE
  | arrayRead hNextE ih =>
    intro hW hExcl
    cases hW with
    | arrayRead hWidthsW hNextW =>
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact .arrayRead (hBound := by assumption) hWidthsW (ih hNextW hExcl)
  | arrayWrite hLenE hNextE ih =>
    intro hW hExcl
    cases hW with
    | arrayWrite hWidthsW hFitW hNextW =>
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact buildByteContracts_arrayWrite halloc (hNe := by assumption) (hAvIdx := by assumption)
        (hAvVal := by assumption) (hBound := by assumption) hLenE hWidthsW hFitW (ih hNextW hExcl)
  | arraySwap hLenE hNextE ih =>
    intro hW hExcl
    cases hW with
    | arraySwap hWidthsW hNextW =>
      rename_i _ _ _ _ _ _ _ _ _ hNeW hAvIW hBoundIW hAvJW hBoundJW _
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact buildByteContracts_arraySwap halloc (hNe := hNeW) (hAvI := hAvIW)
        (hAvJ := hAvJW) (hBoundI := hBoundIW) (hBoundJ := hBoundJW)
        hLenE hWidthsW (ih hNextW hExcl)
  | arrayCopy hLenE hNextE ih =>
    intro hW hExcl
    cases hW with
    | arrayCopy hWidthsW hNextW =>
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact buildByteContracts_arrayCopy halloc (hNe := by assumption) hLenE hWidthsW (ih hNextW hExcl)
  | whileLoop hNodupE hBodyE hNextE ihB ihNext =>
    intro hW hExcl
    cases hW with
    | whileLoop hScalarFitW hArrEqW hBodyW hNextW =>
      rename_i factsI guardI invsI measureI bodyI updatesI arrUpdatesI nextI outBodyI outI
        hDecI hMeasVI hMeasAI hSafeI hInitI hBodyI hPresI hNextI
        outBodyW hDecW hMeasVW hMeasAW hSafeW hInitW hBodyW' hPresW hNextW'
      have hOutBodyEq := CollSource.ArrAccepted.out_unique hPresW hBodyI
      subst hOutBodyEq
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact .whileLoop (hDec := hDecI) (hMeasV := hMeasVI) (hMeasA := hMeasAI)
        (hSafe := hSafeI) (hInit := hInitI) (hPres := hPresI)
        hScalarFitW hArrEqW
        (by
          intro dst src hmem st _ a ha
          have hexcl : allocOf dst = none := by
            apply hExcl
            have hd : dst ∈ arrUpdatesI.map Prod.fst :=
              List.mem_map.mpr ⟨(dst, src), hmem, rfl⟩
            exact List.mem_append_left _ (List.mem_append_left _ hd)
          rw [hexcl] at ha
          cases ha)
        hNodupE
        (ihB (proof_irrel hPresW hBodyI ▸ hBodyW) (fun id hid =>
          hExcl id (List.mem_append_left _ (List.mem_append_right _ hid))))
        (ihNext (proof_irrel hNextW' hNextI ▸ hNextW) (fun id hid =>
          hExcl id (List.mem_append_right _ hid)))
  | forRange hNodupE hBodyE hNextE ihB ihNext =>
    intro hW hExcl
    cases hW with
    | forRange hIdxFitW hScalarFitW hArrEqW hBodyW hNextW =>
      rename_i factsI idxI loI hiI invsI bodyI updatesI arrUpdatesI nextI outBodyI outI
        hIdxNotInBodyI hIdxNotInUpdI hLoAvVarsI hHiAvVarsI hLoAvArrsI hHiAvArrsI
        hSafeInvsI hEntryI hInitI hBodyI hPresI hNextI
        outBodyW hEntryW hInitW hIdxNotInBodyW hIdxNotInUpdW hSafeInvsW hLoAvVarsW
        hHiAvVarsW hLoAvArrsW hHiAvArrsW hPresW hBodyW' hNextW'
      have hOutBodyEq := CollSource.ArrAccepted.out_unique hBodyW' hBodyI
      subst hOutBodyEq
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact .forRange (hIdxNotInBody := hIdxNotInBodyI) (hIdxNotInUpd := hIdxNotInUpdI)
        (hLoAvVars := hLoAvVarsI) (hHiAvVars := hHiAvVarsI) (hLoAvArrs := hLoAvArrsI)
        (hHiAvArrs := hHiAvArrsI) (hSafeInvs := hSafeInvsI) (hEntry := hEntryI)
        (hInit := hInitI) (hPres := hPresI)
        hIdxFitW hScalarFitW hArrEqW
        (by
          intro dst src hmem st _ a ha
          have hexcl : allocOf dst = none := by
            apply hExcl
            have hd : dst ∈ arrUpdatesI.map Prod.fst :=
              List.mem_map.mpr ⟨(dst, src), hmem, rfl⟩
            exact List.mem_append_left _ (List.mem_append_left _ hd)
          rw [hexcl] at ha
          cases ha)
        hNodupE
        (ihB (proof_irrel hBodyW' hBodyI ▸ hBodyW) (fun id hid =>
          hExcl id (List.mem_append_left _ (List.mem_append_right _ hid))))
        (ihNext (proof_irrel hNextW' hNextI ▸ hNextW) (fun id hid =>
          hExcl id (List.mem_append_right _ hid)))
  | call hCertE hNextE ih =>
    intro hW hExcl
    cases hW with
    | call hScalarFitW hArrayEqW hOutputsEqW _hBodyPresW hResultFitW hNextW =>
      obtain ⟨cert, hCertMem, _hName, hWidthsEq, hFlowEq, _hReturns, hPreEq,
        hPreSafe, hPreFrame, hArgsSafe, hPre⟩ := hCertE
      subst hFlowEq
      have hBodyWidth : ArrAccepted.WidthContracts widths cert.accepted := by
        rw [← hWidthsEq]
        exact ArrAccepted.WidthContracts.of_metadata cert.widthMetadata
      have hBodyFacts := callInputState_facts_of_shape (cert := cert)
        (fun p hp => hp) hPreEq hPreSafe hPreFrame hArgsSafe hPre
      rename_i factsI calleeI scalarArgsI arrayArgsI resultIdI outputsI presI postsI
        nextI outI hCallI hNextI hCallW hNextW'
      simp only [CollSource.byteExcludedArrayIds] at hExcl
      exact .call (hCall := hCallI) cert.accepted hBodyWidth hBodyFacts (hCalleeByte cert hCertMem)
        hScalarFitW hArrayEqW hOutputsEqW hResultFitW
        (by
          intro id src hmem st _ a ha
          have hexcl : allocOf id = none := by
            apply hExcl
            have hd : id ∈ arrayArgsI.map Prod.fst :=
              List.mem_map.mpr ⟨(id, src), hmem, rfl⟩
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd))
          rw [hexcl] at ha
          cases ha)
        (by
          intro dst src hmem st _ a ha
          have hexcl : allocOf dst = none := by
            apply hExcl
            have hd : dst ∈ outputsI.map Prod.fst :=
              List.mem_map.mpr ⟨(dst, src), hmem, rfl⟩
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hd))
          rw [hexcl] at ha
          cases ha)
        (ih (proof_irrel hNextW' hNextI ▸ hNextW) (fun id hid =>
          hExcl id (List.mem_append_right _ hid)))

/-! ## Certificates in declaration order -/

theorem certs_byteContracts_aux {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat}
    (halloc : AllocMapValid allocOf widths bound) :
    ∀ (pre l : List ArrFunctionCertificate),
      (∀ c ∈ pre, ByteContracts allocOf widths c.accepted) →
      (∀ (pre' : List ArrFunctionCertificate) (c : ArrFunctionCertificate)
        (post : List ArrFunctionCertificate),
        pre' ++ c :: post = pre ++ l →
          ∃ hE : ArrAccepted (fun _ => c.postconditions) c.facts c.flow c.out,
          CollSource.ByteEvidence bound pre' widths hE) →
      (∀ c ∈ pre ++ l, c.widths.toCtx = widths) →
      (∀ c ∈ pre ++ l, ∀ id ∈ CollSource.byteExcludedArrayIds c.flow,
        allocOf id = none) →
      ∀ c ∈ l, ByteContracts allocOf widths c.accepted := by
  intro pre l
  induction l generalizing pre with
  | nil => intro _ _ _ _ c hc; cases hc
  | cons c l ih =>
    intro hPre hEv hWidths hExcl
    obtain ⟨hE, hEvC⟩ := hEv pre c l rfl
    have hcW : ArrAccepted.WidthContracts widths c.accepted := by
      have hw : c.widths.toCtx = widths :=
        hWidths c (List.mem_append_right _ List.mem_cons_self)
      rw [← hw]
      exact ArrAccepted.WidthContracts.of_metadata c.widthMetadata
    have hcB : ByteContracts allocOf widths c.accepted :=
      buildByteContracts halloc hPre hEvC hcW
        (hExcl c (List.mem_append_right _ List.mem_cons_self))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hcB
    · have hPre' : ∀ y ∈ pre ++ [c], ByteContracts allocOf widths y.accepted := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hPre y hy
        · have : y = c := by simpa using hy
          subst this; exact hcB
      have hEv' : ∀ (pre' : List ArrFunctionCertificate) (y : ArrFunctionCertificate)
          (post : List ArrFunctionCertificate),
          pre' ++ y :: post = (pre ++ [c]) ++ l →
            ∃ hE : ArrAccepted (fun _ => y.postconditions) y.facts y.flow y.out,
            CollSource.ByteEvidence bound pre' widths hE := by
        intro pre' y post hpp
        apply hEv pre' y post
        rw [hpp]
        simp [List.append_assoc]
      have hWidths' : ∀ y ∈ (pre ++ [c]) ++ l, y.widths.toCtx = widths := by
        intro y hy
        apply hWidths y
        have : (pre ++ [c]) ++ l = pre ++ c :: l := by simp [List.append_assoc]
        rw [this] at hy
        exact hy
      have hExcl' : ∀ y ∈ (pre ++ [c]) ++ l,
          ∀ id ∈ CollSource.byteExcludedArrayIds y.flow, allocOf id = none := by
        intro y hy
        apply hExcl y
        have : (pre ++ [c]) ++ l = pre ++ c :: l := by simp [List.append_assoc]
        rw [this] at hy
        exact hy
      exact ih (pre ++ [c]) hPre' hEv' hWidths' hExcl' x hx

theorem certs_byteContracts {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat}
    (halloc : AllocMapValid allocOf widths bound)
    (l : List ArrFunctionCertificate)
    (hEv : ∀ (pre : List ArrFunctionCertificate) (c : ArrFunctionCertificate)
      (post : List ArrFunctionCertificate),
      pre ++ c :: post = l →
        ∃ hE : ArrAccepted (fun _ => c.postconditions) c.facts c.flow c.out,
          CollSource.ByteEvidence bound pre widths hE)
    (hWidths : ∀ c ∈ l, c.widths.toCtx = widths)
    (hExcl : ∀ c ∈ l, ∀ id ∈ CollSource.byteExcludedArrayIds c.flow,
      allocOf id = none) :
    ∀ c ∈ l, ByteContracts allocOf widths c.accepted :=
  certs_byteContracts_aux halloc [] l (by simp) hEv
    (by simpa using hWidths) (by simpa using hExcl)

/-! ## The collection byte trace -/

structure CollectionTraceResult where
  accesses : List Core.ByteAccess
  finalArrays : List (Nat × List Nat)
  status : Option UInt8
  deriving Repr, DecidableEq

theorem ByteOperands.final_eq_runs {s s0 s1 : Core.State} {prog : Core.Program}
    {accesses : List Core.ByteAccess}
    (hb : Core.ByteOperands s prog accesses s0) (hr : Core.Runs s prog s1) :
    s0 = s1 := by
  induction hb generalizing s1 with
  | nil => cases hr; rfl
  | cons step _ ih =>
    cases hr with
    | cons step' hr' =>
      have hdet : ∀ {s0 : Core.State} {op : Core.Instruction} {n1 n2 : Core.State}, Core.Step s0 op n1 → Core.Step s0 op n2 → n1 = n2 := by
        intro ss op n1 n2 h1 h2
        cases h1 <;> cases h2 <;> simp_all
      have hEq := hdet step step'
      subst hEq
      exact ih hr'

/-- The trace obtained from the composed byte-machine execution of Task 4:
ordered byte accesses (projected from the execution by
`traceByteOperands`), decoded final arrays, and exit status. The execution
witness is the one constructed by `byteContracts_preserves`; no
`FlowByteRealization`-style premise is assumed. -/
noncomputable def collectionTrace {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat} {cert : ArrFunctionCertificate}
    {st0 st' : ArrState} {result : Option Nat} {fuel : Nat} {s0 : Core.State}
    (ids : List Nat)
    (_halloc : AllocMapValid allocOf widths bound)
    (_hB : ByteContracts allocOf widths cert.accepted)
    (_hvalid : ∀ f ∈ cert.facts, f.Holds st0)
    (_htyped : WellTypedArrState widths st0)
    (_hrep : CollectionReps allocOf st0 s0)
    (_hready : CellHandlesReady allocOf s0)
    (_hrun : cert.flow.runAux fuel st0 = some (st', result)) :
    Option CollectionTraceResult :=
  @dite (Option CollectionTraceResult) _
    (Classical.propDecidable (∃ p : Core.State × Core.Program,
      Core.Runs s0 p.2 p.1 ∧ CollectionReps allocOf st' p.1 ∧
        CellHandlesReady allocOf p.1 ∧ WellTypedArrState widths st'))
    (fun hEx =>
      (Core.traceByteOperands s0.resources (Classical.choose hEx).2).map fun accesses =>
        ⟨accesses,
          ids.filterMap fun id => (allocOf id).map fun a =>
            (id, (List.range (st'.2 id).len).map fun i =>
              decodeCellAt (Classical.choose hEx).1 a i),
          result.map UInt8.ofNat⟩)
    (fun _ => none)

theorem collectionTrace_sound {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat} {cert : ArrFunctionCertificate}
    {st0 st' : ArrState} {result : Option Nat} {fuel : Nat} {s0 : Core.State}
    {ids : List Nat} {r : CollectionTraceResult}
    (halloc : AllocMapValid allocOf widths bound)
    (hB : ByteContracts allocOf widths cert.accepted)
    (hvalid : ∀ f ∈ cert.facts, f.Holds st0)
    (htyped : WellTypedArrState widths st0)
    (hrep : CollectionReps allocOf st0 s0)
    (hready : CellHandlesReady allocOf s0)
    (hrun : cert.flow.runAux fuel st0 = some (st', result))
    (h : collectionTrace ids halloc hB hvalid htyped hrep hready hrun = some r) :
    ∃ s' trace, Core.Runs s0 trace s' ∧ Core.ByteOperands s0 trace r.accesses s' ∧
      CollectionReps allocOf st' s' ∧ CellHandlesReady allocOf s' ∧
      WellTypedArrState widths st' ∧
      r.finalArrays = ids.filterMap (fun id => (allocOf id).map fun a =>
        (id, (List.range (st'.2 id).len).map fun i => decodeCellAt s' a i)) ∧
      r.status = result.map UInt8.ofNat := by
  have hex : ∃ p : Core.State × Core.Program,
      Core.Runs s0 p.2 p.1 ∧ CollectionReps allocOf st' p.1 ∧
        CellHandlesReady allocOf p.1 ∧ WellTypedArrState widths st' := by
    obtain ⟨s', trace, hruns, hrep', hready', htyped'⟩ :=
      byteContracts_preserves halloc hB fuel st0 s0 st' result hvalid htyped hrep
        hready hrun
    exact ⟨(s', trace), hruns, hrep', hready', htyped'⟩
  have hEq : collectionTrace ids halloc hB hvalid htyped hrep hready hrun =
      (Core.traceByteOperands s0.resources (Classical.choose hex).2).map fun accesses =>
        ⟨accesses,
          ids.filterMap fun id => (allocOf id).map fun a =>
            (id, (List.range (st'.2 id).len).map fun i =>
              decodeCellAt (Classical.choose hex).1 a i),
          result.map UInt8.ofNat⟩ := by
    unfold collectionTrace
    rw [dite_eq_left hex]
  rw [hEq] at h
  obtain ⟨accesses, hAcc, hrEq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨sFin, hOperands⟩ := (Core.traceByteOperands_correct s0
    (Classical.choose hex).2 accesses).mp hAcc
  have hfin : sFin = (Classical.choose hex).1 :=
    ByteOperands.final_eq_runs hOperands (Classical.choose_spec hex).1
  subst hfin
  have hrAcc : accesses = r.accesses :=
    congrArg CollectionTraceResult.accesses hrEq
  refine ⟨(Classical.choose hex).1, (Classical.choose hex).2,
    (Classical.choose_spec hex).1, hrAcc ▸ hOperands, (Classical.choose_spec hex).2.1,
    (Classical.choose_spec hex).2.2.1, (Classical.choose_spec hex).2.2.2, ?_, ?_⟩
  · have hrFin : r.finalArrays =
        ids.filterMap (fun id => (allocOf id).map fun a =>
          (id, (List.range (st'.2 id).len).map fun i =>
            decodeCellAt ((Classical.choose hex : Core.State × Core.Program).1) a i)) := by
      have := congrArg CollectionTraceResult.finalArrays hrEq
      simpa using this.symm
    exact hrFin
  · have := congrArg CollectionTraceResult.status hrEq
    simpa using this.symm

/-! ## Admitted-package trace -/

theorem admitted_collectionTrace {package : CheckedSnapshot}
    (adm : AdmittedCollection package)
    (hWidthLe : ∀ id w, adm.widths.toCtx.arrayBits id = some w → w ≤ 32)
    (hEv : ∀ (pre : List ArrFunctionCertificate) (c : ArrFunctionCertificate)
      (post : List ArrFunctionCertificate),
      pre ++ c :: post = adm.certificates →
        ∃ hE : ArrAccepted (fun _ => c.postconditions) c.facts c.flow c.out,
          CollSource.ByteEvidence (collectionCapacityBound adm) pre
            adm.widths.toCtx hE)
    (hWidths : ∀ c ∈ adm.certificates, c.widths.toCtx = adm.widths.toCtx)
    {cert : ArrFunctionCertificate} (hCert : cert ∈ adm.certificates)
    {st0 st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hLen : ∀ id ∈ collectionPlanIds adm, (st0.2 id).len ≤ collectionCapacityBound adm)
    (hFits : ∀ id ∈ collectionPlanIds adm, ∀ w,
      adm.widths.toCtx.arrayBits id = some w → (st0.2 id).Fits w)
    (hvalid : ∀ f ∈ cert.facts, f.Holds st0)
    (htyped : WellTypedArrState adm.widths.toCtx st0)
    (hrun : cert.flow.runAux fuel st0 = some (st', result)) :
    ∃ (s0 : Core.State) (trace0 : Core.Program),
      Core.Runs {} trace0 s0 ∧
      ∃ (halloc : AllocMapValid (collectionAllocOf adm.widths.toCtx
          (collectionCapacityBound adm) (collectionPlanIds adm))
          adm.widths.toCtx (collectionCapacityBound adm))
        (hB : ByteContracts (collectionAllocOf adm.widths.toCtx
          (collectionCapacityBound adm) (collectionPlanIds adm))
          adm.widths.toCtx cert.accepted)
        (hrep : CollectionReps (collectionAllocOf adm.widths.toCtx
          (collectionCapacityBound adm) (collectionPlanIds adm)) st0 s0)
        (hready : CellHandlesReady (collectionAllocOf adm.widths.toCtx
          (collectionCapacityBound adm) (collectionPlanIds adm)) s0)
        (r : CollectionTraceResult) (s' : Core.State) (trace : Core.Program),
        collectionTrace (collectionPlanIds adm) halloc hB hvalid htyped hrep
          hready hrun = some r ∧
        Core.ByteOperands s0 trace r.accesses s' ∧
        Core.Runs s0 trace s' ∧
        CollectionReps (collectionAllocOf adm.widths.toCtx (collectionCapacityBound adm)
          (collectionPlanIds adm)) st' s' ∧
        r.status = result.map UInt8.ofNat := by
  obtain ⟨halloc, s0, trace0, hruns0, hrep0, hready0, -, -, -⟩ :=
    collectionPlan_initial adm hWidthLe st0 hLen hFits
  have hB : ByteContracts (collectionAllocOf adm.widths.toCtx
      (collectionCapacityBound adm) (collectionPlanIds adm))
      adm.widths.toCtx cert.accepted :=
    certs_byteContracts halloc adm.certificates hEv hWidths
      (by
        intro c hc id hid
        apply collectionAllocOf_excluded adm
        exact List.mem_flatMap.mpr
          ⟨c.flow, List.mem_map.mpr ⟨c, hc, rfl⟩, hid⟩) cert hCert
  have hex : ∃ p : Core.State × Core.Program,
      Core.Runs s0 p.2 p.1 ∧
      CollectionReps (collectionAllocOf adm.widths.toCtx (collectionCapacityBound adm)
        (collectionPlanIds adm)) st' p.1 ∧
      CellHandlesReady (collectionAllocOf adm.widths.toCtx
        (collectionCapacityBound adm) (collectionPlanIds adm)) p.1 ∧
      WellTypedArrState adm.widths.toCtx st' := by
    obtain ⟨s', trace, hruns, hrep', hready', htyped'⟩ :=
      byteContracts_preserves halloc hB fuel st0 s0 st' result hvalid htyped hrep0
        hready0 hrun
    exact ⟨(s', trace), hruns, hrep', hready', htyped'⟩
  have hEq : collectionTrace (collectionPlanIds adm) halloc hB hvalid htyped hrep0
      hready0 hrun =
      (Core.traceByteOperands s0.resources (Classical.choose hex).2).map fun accesses =>
        ⟨accesses,
          (collectionPlanIds adm).filterMap fun id =>
            ((collectionAllocOf adm.widths.toCtx (collectionCapacityBound adm)
              (collectionPlanIds adm)) id).map fun a =>
              (id, (List.range (st'.2 id).len).map fun i =>
                decodeCellAt (Classical.choose hex).1 a i),
          result.map UInt8.ofNat⟩ := by
    unfold collectionTrace
    rw [dite_eq_left hex]
  obtain ⟨accesses, hOperands⟩ :=
    Core.Runs.byteOperands (Classical.choose_spec hex).1
  have hAcc := hOperands.computes
  refine ⟨s0, trace0, hruns0, halloc, hB, hrep0, hready0,
    ⟨accesses,
      (collectionPlanIds adm).filterMap fun id =>
        ((collectionAllocOf adm.widths.toCtx (collectionCapacityBound adm)
          (collectionPlanIds adm)) id).map fun a =>
          (id, (List.range (st'.2 id).len).map fun i =>
            decodeCellAt (Classical.choose hex).1 a i),
      result.map UInt8.ofNat⟩,
    (Classical.choose hex).1, (Classical.choose hex).2, ?_, hOperands,
    (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1, rfl⟩
  rw [hEq, hAcc]
  rfl

end Aethel.CollectionTrace

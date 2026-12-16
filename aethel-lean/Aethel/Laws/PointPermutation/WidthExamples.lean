import Aethel.Laws.PointCollections
import Init.Data.Array.Perm

namespace Aethel.PointCollections

open LawAutoProver PointLaws CacheLayout Core

example : ArrFlow.LocalWidthContracts
    { scalarBits := fun _ => none, arrayBits := fun _ => none } [] .cont := by
  intro retEnsures out accepted
  cases accepted with
  | cont => exact .cont

/-! ## Task 2 local width-contract preservation cases

Each case below builds an `ArrAccepted` derivation and the corresponding
`ArrAccepted.LocalWidthContracts` derivation for one straight-line or
branch/join flow, then applies
`ArrAccepted.wellTyped_preservation_in_width_safety_flow`. Entry facts and
bound proofs are hypotheses: `runAux` treats `.obligations`/`.assert` as
no-ops, so well-typedness of the input alone is not enough (see
`obligations_are_not_runtime_guards` below). -/

def task2ExampleWidths : ArrWidthCtx where
  scalarBits := fun id => if id = 1 then some 8 else if id = 2 then some 8 else none
  arrayBits := fun id => if id = 0 then some 8 else if id = 1 then some 8 else none

theorem task2_bind_return_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task2ExampleWidths st)
    (hValid : ∀ f ∈ ([] : List ArrProp), f.Holds st)
    (hRun : ArrFlow.runAux fuel st (.bind 1 (.const 5) (.ret (.var 1))) =
      some (st', result)) :
    WellTypedArrState task2ExampleWidths st' := by
  refine ArrAccepted.wellTyped_preservation_in_width_safety_flow
    (retEnsures := fun _ => [])
    (ArrAccepted.bind (ArrAccepted.ret fun g hg => by simp at hg)) ?_ ?_
    fuel st st' result hTyped hValid hRun
  · exact .bind (.ret _)
  · intro retEnsures out h
    cases h with
    | bind hNext =>
      cases hNext with
      | ret hRet =>
        exact .bind
          (fun _ _ => ⟨8, by simp [task2ExampleWidths], by
            show (5 : Nat) < 2 ^ 8; decide⟩)
          (.ret hRet)

theorem task2_arrayInit_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task2ExampleWidths st)
    (hValid : ∀ f ∈ ([] : List ArrProp), f.Holds st)
    (hRun : ArrFlow.runAux fuel st
        (.arrayInit 0 [.const 1, .const 2] .cont) = some (st', result)) :
    WellTypedArrState task2ExampleWidths st' := by
  refine ArrAccepted.wellTyped_preservation_in_width_safety_flow
    (retEnsures := fun _ => [])
    (ArrAccepted.arrayInit
      (fun e he => by
        simp at he
        rcases he with rfl | rfl <;> rfl)
      ArrAccepted.cont) ?_ ?_
    fuel st st' result hTyped hValid hRun
  · exact .arrayInit .cont
  · intro retEnsures out h
    cases h with
    | arrayInit hAv hNext =>
      cases hNext with
      | cont =>
        exact ArrAccepted.LocalWidthContracts.arrayInit (hAv := hAv)
          (fun _ _ => ⟨8, by simp [task2ExampleWidths], fun e he => by
            simp at he
            rcases he with rfl | rfl
            · show (1 : Nat) < 2 ^ 8; decide
            · show (2 : Nat) < 2 ^ 8; decide⟩)
          .cont

theorem task2_arrayRead_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task2ExampleWidths st)
    (hValid : ∀ f ∈ ([.lt (.const 0) (.arrLen 0)] : List ArrProp), f.Holds st)
    (hBound : proveArrPoint [.lt (.const 0) (.arrLen 0)]
      (.lt (.const 0) (.arrLen 0)) = true)
    (hRun : ArrFlow.runAux fuel st (.arrayRead 1 0 (.const 0) .cont) =
      some (st', result)) :
    WellTypedArrState task2ExampleWidths st' := by
  refine ArrAccepted.wellTyped_preservation_in_width_safety_flow
    (retEnsures := fun _ => [])
    (ArrAccepted.arrayRead hBound ArrAccepted.cont) ?_ ?_
    fuel st st' result hTyped hValid hRun
  · exact .arrayRead .cont
  · intro retEnsures out h
    cases h with
    | arrayRead hBound' hNext =>
      cases hNext with
      | cont =>
        exact ArrAccepted.LocalWidthContracts.arrayRead (hBound := hBound')
          ⟨8, by simp [task2ExampleWidths], by simp [task2ExampleWidths]⟩
          .cont

theorem task2_arrayWrite_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task2ExampleWidths st)
    (hValid : ∀ f ∈ ([.lt (.const 0) (.arrLen 1)] : List ArrProp), f.Holds st)
    (hBound : proveArrPoint [.lt (.const 0) (.arrLen 1)]
      (.lt (.const 0) (.arrLen 1)) = true)
    (hRun : ArrFlow.runAux fuel st
        (.arrayWrite 0 1 (.const 0) (.const 7) .cont) = some (st', result)) :
    WellTypedArrState task2ExampleWidths st' := by
  refine ArrAccepted.wellTyped_preservation_in_width_safety_flow
    (retEnsures := fun _ => [])
    (ArrAccepted.arrayWrite (by decide) rfl rfl hBound ArrAccepted.cont) ?_ ?_
    fuel st st' result hTyped hValid hRun
  · exact .arrayWrite .cont
  · intro retEnsures out h
    cases h with
    | arrayWrite hNe hAvIdx hAvVal hBound' hNext =>
      cases hNext with
      | cont =>
        exact ArrAccepted.LocalWidthContracts.arrayWrite
          (hNe := hNe) (hAvIdx := hAvIdx) (hAvVal := hAvVal) (hBound := hBound')
          ⟨8, by simp [task2ExampleWidths], by simp [task2ExampleWidths]⟩
          (fun _ _ => ⟨8, by simp [task2ExampleWidths], by
            show (7 : Nat) < 2 ^ 8; decide⟩)
          .cont

theorem task2_arraySwap_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task2ExampleWidths st)
    (hValid : ∀ f ∈ ([.lt (.const 0) (.arrLen 1), .lt (.const 1) (.arrLen 1)] : List ArrProp), f.Holds st)
    (hBoundI : proveArrPoint [.lt (.const 0) (.arrLen 1), .lt (.const 1) (.arrLen 1)]
      (.lt (.const 0) (.arrLen 1)) = true)
    (hBoundJ : proveArrPoint [.lt (.const 0) (.arrLen 1), .lt (.const 1) (.arrLen 1)]
      (.lt (.const 1) (.arrLen 1)) = true)
    (hRun : ArrFlow.runAux fuel st
        (.arraySwap 0 1 (.const 0) (.const 1) .cont) = some (st', result)) :
    WellTypedArrState task2ExampleWidths st' := by
  refine ArrAccepted.wellTyped_preservation_in_width_safety_flow
    (retEnsures := fun _ => [])
    (ArrAccepted.arraySwap (by decide) rfl rfl hBoundI hBoundJ ArrAccepted.cont) ?_ ?_
    fuel st st' result hTyped hValid hRun
  · exact .arraySwap .cont
  · intro retEnsures out h
    cases h with
    | arraySwap hNe hAvI hAvJ hBoundI' hBoundJ' hNext =>
      cases hNext with
      | cont =>
        exact ArrAccepted.LocalWidthContracts.arraySwap
          (hNe := hNe) (hAvI := hAvI) (hAvJ := hAvJ)
          (hBoundI := hBoundI') (hBoundJ := hBoundJ')
          ⟨8, by simp [task2ExampleWidths], by simp [task2ExampleWidths]⟩
          .cont

theorem task2_arrayCopy_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task2ExampleWidths st)
    (hValid : ∀ f ∈ ([] : List ArrProp), f.Holds st)
    (hRun : ArrFlow.runAux fuel st (.arrayCopy 0 1 .cont) = some (st', result)) :
    WellTypedArrState task2ExampleWidths st' := by
  refine ArrAccepted.wellTyped_preservation_in_width_safety_flow
    (retEnsures := fun _ => [])
    (ArrAccepted.arrayCopy (by decide) ArrAccepted.cont) ?_ ?_
    fuel st st' result hTyped hValid hRun
  · exact .arrayCopy .cont
  · intro retEnsures out h
    cases h with
    | arrayCopy hNe hNext =>
      cases hNext with
      | cont =>
        exact ArrAccepted.LocalWidthContracts.arrayCopy (hNe := hNe)
          ⟨8, by simp [task2ExampleWidths], by simp [task2ExampleWidths]⟩
          .cont

theorem task2_branch_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task2ExampleWidths st)
    (hValid : ∀ f ∈ ([] : List ArrProp), f.Holds st)
    (hRun : ArrFlow.runAux fuel st
        (.branch .tt (.ret (.const 1)) (.ret (.const 2))) = some (st', result)) :
    WellTypedArrState task2ExampleWidths st' := by
  refine ArrAccepted.wellTyped_preservation_in_width_safety_flow
    (retEnsures := fun _ => [])
    (ArrAccepted.branch rfl
      (ArrAccepted.ret fun g hg => by simp at hg)
      (ArrAccepted.ret fun g hg => by simp at hg)) ?_ ?_
    fuel st st' result hTyped hValid hRun
  · exact .branch (.ret _) (.ret _)
  · intro retEnsures out h
    cases h with
    | branch hDec hYes hNo =>
      cases hYes with
      | ret hRetY =>
        cases hNo with
        | ret hRetN =>
          exact ArrAccepted.LocalWidthContracts.branch (hDec := hDec)
            (.ret hRetY) (.ret hRetN)

theorem task2_ifJoin_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task2ExampleWidths st)
    (hValid : ∀ f ∈ ([] : List ArrProp), f.Holds st)
    (hRun : ArrFlow.runAux fuel st
        (.ifJoin .tt (.bind 1 (.const 3) .cont) (.bind 2 (.const 4) .cont) .cont) =
      some (st', result)) :
    WellTypedArrState task2ExampleWidths st' := by
  refine ArrAccepted.wellTyped_preservation_in_width_safety_flow
    (retEnsures := fun _ => [])
    (ArrAccepted.ifJoin rfl
      (ArrAccepted.bind ArrAccepted.cont)
      (ArrAccepted.bind ArrAccepted.cont)
      ArrAccepted.cont) ?_ ?_
    fuel st st' result hTyped hValid hRun
  · exact .ifJoin (.bind .cont) (.bind .cont) .cont
  · intro retEnsures out h
    cases h with
    | ifJoin hDec hYes hNo hNext =>
      cases hYes with
      | bind hNextY =>
        cases hNextY with
        | cont =>
          cases hNo with
          | bind hNextN =>
            cases hNextN with
            | cont =>
              cases hNext with
              | cont =>
                exact ArrAccepted.LocalWidthContracts.ifJoin (hDec := hDec)
                  (.bind
                    (fun _ _ => ⟨8, by simp [task2ExampleWidths], by
                      show (3 : Nat) < 2 ^ 8; decide⟩)
                    .cont)
                  (.bind
                    (fun _ _ => ⟨8, by simp [task2ExampleWidths], by
                      show (4 : Nat) < 2 ^ 8; decide⟩)
                    .cont)
                  .cont

/-- The obligation counterexample remains in the test surface: a well-typed
    input alone does not preserve well-typedness through an unchecked
    `.obligations` node, so preservation must carry `ArrAccepted` evidence
    and valid entry facts. -/
example := obligations_are_not_runtime_guards

/-! ## Task 3 loop/call width-preservation cases

Each case builds an `ArrAccepted` derivation and the matching
`ArrAccepted.WidthContracts` derivation (scalar/array update fits, call
copy-in/body/result/copy-back premises), then applies
`ArrFlow.runAux_preserves_wellTyped`. Entry facts are hypotheses because
`.obligations`/`.assert` are runtime no-ops. -/

def task3Widths : ArrWidthCtx where
  scalarBits := fun id =>
    if id = 1 then some 8 else if id = 2 then some 8 else if id = 3 then some 8 else none
  arrayBits := fun id =>
    if id = 0 then some 8 else if id = 1 then some 8 else if id = 4 then some 8
    else if id = 5 then some 8 else none

theorem task3_scalarUpdates_preserve {st : ArrState}
    (hTyped : WellTypedArrState task3Widths st) :
    WellTypedArrState task3Widths
      (applyArrScalarUpdates [(1, .const 5), (2, .var 1)] st, st.2) := by
  refine applyArrScalarUpdates_preserves_wellTyped task3Widths _ st hTyped ?_
  intro id e hMem bits hWidth
  have hCases : (id = 1 ∧ e = .const 5) ∨ (id = 2 ∧ e = .var 1) := by
    simpa using hMem
  rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hBits : bits = 8 := (Option.some.inj hWidth).symm
    subst bits
    show (5 : Nat) < 2 ^ 8
    decide
  · have hBits : bits = 8 := (Option.some.inj hWidth).symm
    subst bits
    exact hTyped.1 1 8 (by simp [task3Widths])

theorem task3_arrayUpdates_preserve {st : ArrState}
    (hTyped : WellTypedArrState task3Widths st) :
    WellTypedArrState task3Widths
      (st.1, applyArrEnvUpdates [(1, 0)] st.2) := by
  refine applyArrEnvUpdates_preserves_wellTyped task3Widths _ st hTyped ?_
  intro dst src hMem bits hWidth
  simp only [List.mem_singleton] at hMem
  have hDst : dst = 1 := congrArg Prod.fst hMem
  have hSrc : src = 0 := congrArg Prod.snd hMem
  subst dst
  subst src
  simp [task3Widths] at hWidth ⊢
  exact hWidth

theorem task3_runArrWhile_preserves
    {fuel : Nat} {st st' : ArrState} {result : Option Nat}
    (hTyped : WellTypedArrState task3Widths st)
    (hRun : runArrWhile .ff (fun s => some (s, none)) [(1, .const 5)] []
      ((ArrExpr.var 2).eval st + 1) st = some (st', result)) :
    WellTypedArrState task3Widths st' := by
  refine runArrWhile_preserves_wellTyped (widths := task3Widths) (facts := [])
    (guard := .ff) (invs := []) (measure := .var 2) (body := .cont)
    (updates := [(1, .const 5)]) (arrUpdates := []) (outBody := some [.ff])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fuel st st' result hTyped (fun f hf => by simp at hf) ?_
  · rfl
  · intro v hv
    simp [ArrFlow.assignedVars] at hv
  · intro a ha
    simp [ArrFlow.assignedArrs] at ha
  · intro inv hInv
    simp at hInv
  · intro inv hInv
    simp at hInv
  · intro outB hOB
    constructor
    · intro inv hInv
      simp at hInv
    · simp only [Option.some.injEq] at hOB
      subst outB
      intro st hFacts
      exact (hFacts .ff (by simp)).elim
  · intro fuel' s s' r hValid hTypedStep hBodyRun
    simp only [ArrFlow.runAux, Option.some.injEq, Prod.mk.injEq] at hBodyRun
    obtain ⟨rfl, -⟩ := hBodyRun
    exact hTypedStep
  · intro fuel' s hValid
    exact (hValid .ff (by simp)).elim
  · intro s _ _ _ id e hMem bits hWidth
    simp only [List.mem_singleton] at hMem
    have hId : id = 1 := congrArg Prod.fst hMem
    have hE : e = .const 5 := congrArg Prod.snd hMem
    subst id
    subst e
    have hBits : bits = 8 := (Option.some.inj hWidth).symm
    subst bits
    show (5 : Nat) < 2 ^ 8
    decide
  · intro dst src hMem
    simp at hMem
  · simpa [runArrWhile, ArrProp.evalBool, ArrFlow.runAux] using hRun

theorem task3_runArrFor_preserves
    {st st' : ArrState} {result : Option Nat}
    (hTyped : WellTypedArrState task3Widths st)
    (hRun : runArrFor 9 (fun s => some (s, none)) [] []
      ((ArrExpr.const 2).eval st - (ArrExpr.const 0).eval st)
      (updateEnv st.1 9 ((ArrExpr.const 0).eval st), st.2) = some (st', result)) :
    WellTypedArrState task3Widths st' := by
  refine runArrFor_preserves_wellTyped (widths := task3Widths) (facts := [])
    (idx := 9) (lo := .const 0) (hi := .const 2) (invs := []) (body := .cont)
    (updates := []) (arrUpdates := [])
    (outBody := some [.le (.const 0) (.var 9), .lt (.var 9) (.const 2)])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 0 st st' result hTyped
    (fun f hf => by simp at hf) ?_
  · simp [ArrFlow.assignedVars]
  · simp
  · intro v _hv
    rfl
  · intro v _hv
    rfl
  · intro a _ha
    rfl
  · intro a _ha
    rfl
  · intro inv hInv
    simp at hInv
  · intro st _
    change 0 ≤ 2
    omega
  · intro inv hInv
    simp at hInv
  · intro outB _hOB inv hInv
    simp at hInv
  · intro fuel' s s' r _hValid hTypedStep hBodyRun
    simp only [ArrFlow.runAux, Option.some.injEq, Prod.mk.injEq] at hBodyRun
    obtain ⟨rfl, -⟩ := hBodyRun
    exact hTypedStep
  · intro fuel' s hValid
    refine ⟨by simp [ArrFlow.runAux], fun s' hRunS => ?_⟩
    simp only [ArrFlow.runAux, Option.some.injEq, Prod.mk.injEq] at hRunS
    obtain ⟨rfl, -⟩ := hRunS
    exact ⟨_, rfl, hValid⟩
  · intro s _ _ bits hWidth
    simp [task3Widths] at hWidth
  · intro s _ _ _ id e hMem bits hWidth
    have hEq : id = 9 ∧ e = .add (.var 9) (.const 1) := by
      simpa using hMem
    obtain ⟨rfl, -⟩ := hEq
    simp [task3Widths] at hWidth
  · intro dst src hMem
    simp at hMem
  · simpa [runArrFor, ArrFlow.runAux] using hRun

theorem task3_forRange_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task3Widths st)
    (hValid : ∀ f ∈ ([] : List ArrProp), f.Holds st)
    (hRun : ArrFlow.runAux fuel st
        (.forRange 9 (.const 0) (.const 2) [] (.bind 2 (.const 7) .cont) [] [] .cont) =
      some (st', result)) :
    WellTypedArrState task3Widths st' := by
  refine ArrFlow.runAux_preserves_wellTyped (retEnsures := fun _ => [])
    (ArrAccepted.forRange (by simp [ArrFlow.assignedVars]) (by simp)
      (fun v _ => rfl) (fun v _ => rfl) (fun a _ => rfl) (fun a _ => rfl)
      (fun inv hInv => by simp at hInv) (by intro st _; change 0 ≤ 2; omega)
      (fun inv hInv => by simp at hInv)
      (ArrAccepted.bind ArrAccepted.cont)
      (fun _ _ inv hInv => by simp at hInv)
      ArrAccepted.cont) ?_ fuel st st' result hTyped hValid hRun
  intro retEnsures out h
  cases h with
  | forRange hIdxNotIn hIdxNotUpd hLoV hHiV hLoA hHiA hSafe hEntry hInit hBody hPres hNext =>
    cases hBody with
    | bind hBodyNext =>
      cases hBodyNext with
      | cont =>
        cases hNext with
        | cont =>
          exact ArrAccepted.WidthContracts.forRange
            (hIdxNotInBody := hIdxNotIn) (hIdxNotInUpd := hIdxNotUpd)
            (hLoAvVars := hLoV) (hHiAvVars := hHiV) (hLoAvArrs := hLoA)
            (hHiAvArrs := hHiA) (hSafeInvs := hSafe) (hEntry := hEntry)
            (hInit := hInit) (hBody := ArrAccepted.bind ArrAccepted.cont)
            (hPres := hPres) (hNext := ArrAccepted.cont)
            (fun s _ _ bits hWidth => by simp [task3Widths] at hWidth)
            (fun s _ _ _ id e hMem bits hWidth => by
              have hEq : id = 9 ∧ e = .add (.var 9) (.const 1) := by
                simpa using hMem
              obtain ⟨rfl, -⟩ := hEq
              simp [task3Widths] at hWidth)
            (fun dst src hMem => by simp at hMem)
            (.bind (fun s _ _ => ⟨8, by simp [task3Widths], by
              show (7 : Nat) < 2 ^ 8; decide⟩) .cont)
            .cont

theorem task3_whileLoop_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task3Widths st)
    (hValid : ∀ f ∈ ([] : List ArrProp), f.Holds st)
    (hRun : ArrFlow.runAux fuel st
        (.whileLoop .ff [] (.var 2) .cont [(1, .const 5)] [] .cont) =
      some (st', result)) :
    WellTypedArrState task3Widths st' := by
  refine ArrFlow.runAux_preserves_wellTyped (retEnsures := fun _ => [])
    (ArrAccepted.whileLoop rfl
      (fun v hv => by simp [ArrFlow.assignedVars] at hv)
      (fun a ha => by simp [ArrFlow.assignedArrs] at ha)
      (fun inv hInv => by simp at hInv)
      (fun inv hInv => by simp at hInv)
      ArrAccepted.cont
      (fun outB hOB => ⟨fun inv hInv => by simp at hInv, by
        cases hOB
        intro st hFacts
        exact (hFacts .ff (by simp)).elim⟩)
      ArrAccepted.cont) ?_ fuel st st' result hTyped hValid hRun
  intro retEnsures out h
  cases h with
  | whileLoop hDec hMeasV hMeasA hSafe hInit hBody hPres hNext =>
    cases hBody with
    | cont =>
      cases hNext with
      | cont =>
        exact ArrAccepted.WidthContracts.whileLoop
          (hDec := hDec) (hMeasV := hMeasV) (hMeasA := hMeasA) (hSafe := hSafe)
          (hInit := hInit) (hBody := ArrAccepted.cont) (hPres := hPres)
          (hNext := ArrAccepted.cont)
          (fun s _ _ _ id e hMem bits hWidth => by
            simp only [List.mem_singleton] at hMem
            have hId : id = 1 := congrArg Prod.fst hMem
            have hE : e = .const 5 := congrArg Prod.snd hMem
            subst id
            subst e
            simp [task3Widths] at hWidth
            subst bits
            show (5 : Nat) < 2 ^ 8
            decide)
          (fun dst src hMem => by simp at hMem)
          .cont
          .cont

theorem task3_call_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task3Widths st)
    (hValid : ∀ f ∈ ([.lt (.var 1) (.const 256)] : List ArrProp), f.Holds st)
    (hRun : ArrFlow.runAux fuel st
        (.call "callee" [(2, .var 1)] [] 3 [] [] [] (.ret (.var 2)) .cont) =
      some (st', result)) :
    WellTypedArrState task3Widths st' := by
  have hCall : ∀ (fuel : Nat) (st : ArrState),
      (∀ f ∈ ([.lt (.var 1) (.const 256)] : List ArrProp), f.Holds st) →
      ∃ callSt, ArrFlow.runCallAux fuel st [(2, .var 1)] [] 3 [] (.ret (.var 2)) =
          some callSt ∧
        (∀ p ∈ ([] : List ArrProp), p.Holds callSt) ∧
        (∀ f ∈ filterArrAvoidsArrs (([] : List (Nat × Nat)).map Prod.fst ++
            (ArrFlow.ret (.var 2)).assignedArrs ++ ([] : List (Nat × Nat)).map Prod.fst)
          (filterArrAvoidsVars (3 :: (([(2, .var 1)] : List (Nat × ArrExpr)).map Prod.fst ++
            (ArrFlow.ret (.var 2)).assignedVars))
            [.lt (.var 1) (.const 256)]), f.Holds callSt) := by
    intro fuel s hv
    refine ⟨arrCallOutputState 3 [] (s.1 1) s (arrCallInputState [(2, .var 1)] [] s),
      ?_, fun p hp => by simp at hp, ?_⟩
    · simp [ArrFlow.runCallAux, ArrFlow.runAux, arrCallInputState, updateEnv,
        ArrExpr.eval]
    · intro f hf
      have hfEq : f = .lt (.var 1) (.const 256) := by
        simpa [filterArrAvoidsArrs, filterArrAvoidsVars, ArrProp.avoidsVar,
          ArrExpr.avoidsVar, ArrFlow.assignedVars, ArrFlow.assignedArrs] using hf
      subst f
      have hlt : (ArrProp.lt (.var 1) (.const 256)).Holds s := hv _ (by simp)
      simpa [ArrProp.Holds, ArrExpr.eval, arrCallOutputState, arrCallInputState,
        updateEnv] using hlt
  refine ArrFlow.runAux_preserves_wellTyped (retEnsures := fun _ => [])
    (ArrAccepted.call hCall ArrAccepted.cont) ?_ fuel st st' result hTyped hValid hRun
  intro retEnsures out h
  cases h with
  | call hCall' hNext =>
    cases hNext with
    | cont =>
      refine ArrAccepted.WidthContracts.call (hCall := hCall') (hNext := ArrAccepted.cont)
        ?_ ?_ ?_ ?_ ?_ .cont
      · intro s hv _ id e hMem bits hWidth
        have hEq : id = 2 ∧ e = .var 1 := by simpa using hMem
        obtain ⟨rfl, rfl⟩ := hEq
        have hBits : bits = 8 := (Option.some.inj hWidth).symm
        subst bits
        exact hv (.lt (.var 1) (.const 256)) (by simp)
      · intro id src hMem
        simp at hMem
      · intro dst src hMem
        simp at hMem
      · intro fuel' s s' r hv ht hr
        have hInput : WellTypedArrState task3Widths
            (arrCallInputState [(2, .var 1)] [] s) :=
          arrCallInputState_preserves_wellTyped task3Widths _ _ s ht
            (fun id e hMem bits hWidth => by
              have hEq : id = 2 ∧ e = .var 1 := by simpa using hMem
              obtain ⟨rfl, rfl⟩ := hEq
              have hBits : bits = 8 := (Option.some.inj hWidth).symm
              subst bits
              exact hv (.lt (.var 1) (.const 256)) (by simp))
            (fun id src hMem => by simp at hMem)
        simp [ArrFlow.runAux] at hr
        obtain ⟨rfl, -⟩ := hr
        exact hInput
      · intro fuel' s s' res hv hr bits hWidth
        have hBits : bits = 8 := (Option.some.inj hWidth).symm
        subst bits
        simp [ArrFlow.runAux, arrCallInputState] at hr
        obtain ⟨-, rfl⟩ := hr
        exact hv (.lt (.var 1) (.const 256)) (by simp)

theorem task3_callMutableCopyBack_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task3Widths st)
    (hValid : ∀ f ∈ ([] : List ArrProp), f.Holds st)
    (hRun : ArrFlow.runAux fuel st
        (.call "mut" [] [(4, 0)] 3 [(1, 5)] [] []
          (.arrayCopy 5 4 (.ret (.const 3))) .cont) =
      some (st', result)) :
    WellTypedArrState task3Widths st' := by
  have hEqArgs : ∀ (id src : Nat), (id, src) ∈ [(4, 0)] → ∀ bits,
      task3Widths.arrayBits id = some bits → task3Widths.arrayBits src = some bits := by
    intro id src hMem bits hWidth
    have hEq : id = 4 ∧ src = 0 := by simpa using hMem
    obtain ⟨rfl, rfl⟩ := hEq
    have hBits : bits = 8 := (Option.some.inj hWidth).symm
    subst bits
    simp [task3Widths]
  have hCall : ∀ (fuel : Nat) (st : ArrState),
      (∀ f ∈ ([] : List ArrProp), f.Holds st) →
      ∃ callSt, ArrFlow.runCallAux fuel st [] [(4, 0)] 3 [(1, 5)]
          (.arrayCopy 5 4 (.ret (.const 3))) = some callSt ∧
        (∀ p ∈ ([] : List ArrProp), p.Holds callSt) ∧
        (∀ f ∈ filterArrAvoidsArrs ([(4, 0)].map Prod.fst ++
            (ArrFlow.arrayCopy 5 4 (.ret (.const 3))).assignedArrs ++
            [(1, 5)].map Prod.fst)
          (filterArrAvoidsVars (3 :: (([] : List (Nat × ArrExpr)).map Prod.fst ++
            (ArrFlow.arrayCopy 5 4 (.ret (.const 3))).assignedVars)) []),
          f.Holds callSt) := by
    intro fuel s _
    cases hB : (ArrFlow.arrayCopy 5 4 (.ret (.const 3))).runAux fuel
        (arrCallInputState [] [(4, 0)] s) with
    | none => simp [ArrFlow.runAux, arrCallInputState, updateArrEnv] at hB
    | some p =>
      rcases p with ⟨calleeSt, r⟩
      cases r with
      | none => simp [ArrFlow.runAux, arrCallInputState, updateArrEnv] at hB
      | some res =>
        refine ⟨arrCallOutputState 3 [(1, 5)] res s calleeSt, ?_,
          fun p hp => by simp at hp, fun f hf => by
            simp [filterArrAvoidsArrs, filterArrAvoidsVars] at hf⟩
        simp [ArrFlow.runCallAux, hB]
  refine ArrFlow.runAux_preserves_wellTyped (retEnsures := fun _ => [])
    (ArrAccepted.call hCall ArrAccepted.cont) ?_ fuel st st' result hTyped hValid hRun
  intro retEnsures out h
  cases h with
  | call hCall' hNext =>
    cases hNext with
    | cont =>
      refine ArrAccepted.WidthContracts.call (hCall := hCall') (hNext := ArrAccepted.cont)
        ?_ hEqArgs ?_ ?_ ?_ .cont
      · intro s _ _ id e hMem
        simp at hMem
      · intro dst src hMem bits hWidth
        have hEq : dst = 1 ∧ src = 5 := by simpa using hMem
        obtain ⟨rfl, rfl⟩ := hEq
        have hBits : bits = 8 := (Option.some.inj hWidth).symm
        subst bits
        simp [task3Widths]
      · intro fuel' s s' r _ ht hr
        have hInput : WellTypedArrState task3Widths
            (arrCallInputState [] [(4, 0)] s) :=
          arrCallInputState_preserves_wellTyped task3Widths _ _ s ht
            (fun id e hMem => by simp at hMem) hEqArgs
        simp [ArrFlow.runAux, arrCallInputState, updateArrEnv] at hr
        obtain ⟨rfl, -⟩ := hr
        exact arrayCopy_preserves_wellTyped task3Widths _ 5 4 8 hInput
          (by simp [task3Widths]) (by simp [task3Widths])
      · intro fuel' s s' res _ hr bits hWidth
        have hBits : bits = 8 := (Option.some.inj hWidth).symm
        subst bits
        simp [ArrFlow.runAux] at hr
        obtain ⟨-, rfl⟩ := hr
        show (3 : Nat) < 2 ^ 8
        decide

/-- Admission connection: a function certificate carrying width metadata
    (node fit/width conditions plus call premises) produces width contracts
    for its accepted derivation, and therefore preserves well-typedness
    under valid entry facts. -/
theorem ArrFunctionCertificate.widthContracts_of_metadata
    (cert : ArrFunctionCertificate)
    (hMeta : ArrAccepted.WidthMetadata cert.widths.toCtx cert.accepted) :
    ArrAccepted.WidthContracts cert.widths.toCtx cert.accepted :=
  ArrAccepted.WidthContracts.of_metadata hMeta

theorem ArrFunctionCertificate.preserves_wellTyped_of_metadata
    (cert : ArrFunctionCertificate)
    (hMeta : ArrAccepted.WidthMetadata cert.widths.toCtx cert.accepted)
    (fuel : Nat) (st st' : ArrState) (result : Option Nat)
    (hTyped : WellTypedArrState cert.widths.toCtx st)
    (hValid : ∀ f ∈ cert.facts, f.Holds st)
    (hRun : cert.flow.runAux fuel st = some (st', result)) :
    WellTypedArrState cert.widths.toCtx st' :=
  ArrFlow.runAux_preserves_wellTyped_of_derivation cert.accepted
    (ArrAccepted.WidthContracts.of_metadata hMeta)
    fuel st st' result hTyped hValid hRun

def task3FindWidths : ArrWidthCtx where
  scalarBits := fun id => if id = 3 then some 32 else none
  arrayBits := fun id => if id = 0 then some 8 else none

theorem task3_findIndexBounded_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task3FindWidths st)
    (hValid : ∀ f ∈ ([.lt (.arrLen 0) (.const 4294967296)] : List ArrProp), f.Holds st)
    (hRun : ArrFlow.runAux fuel st
        (.forRange 9 (.const 0) (.arrLen 0) []
          (.ifJoin (.eq (.select (.var 0) (.var 9)) (.const 0))
            (.bind 3 (.var 9) (.ret (.var 3))) .cont .cont)
          [] [] (.bind 3 (.arrLen 0) (.ret (.var 3)))) =
      some (st', result)) :
    WellTypedArrState task3FindWidths st' := by
  refine ArrFlow.runAux_preserves_wellTyped (retEnsures := fun _ => [])
    (ArrAccepted.forRange
      (by simp [ArrFlow.assignedVars]) (by simp)
      (fun v _ => rfl) (fun v _ => rfl)
      (fun a ha => by simp [ArrFlow.assignedArrs] at ha)
      (fun a ha => by simp [ArrFlow.assignedArrs] at ha)
      (fun inv hInv => by simp at hInv)
      (by intro st _; change 0 ≤ (st.2 0).len; omega)
      (fun inv hInv => by simp at hInv)
      (ArrAccepted.ifJoin rfl
        (ArrAccepted.bind (ArrAccepted.ret fun g hg => by simp at hg))
        ArrAccepted.cont ArrAccepted.cont)
      (fun _ _ inv hInv => by simp at hInv)
      (ArrAccepted.bind (ArrAccepted.ret fun g hg => by simp at hg))) ?_
    fuel st st' result hTyped hValid hRun
  intro retEnsures out h
  cases h with
  | forRange hIdxNotIn hIdxNotUpd hLoV hHiV hLoA hHiA hSafe hEntry hInit hBody hPres hNext =>
    cases hBody with
    | ifJoin hDecY hYes hNo hNextB =>
      cases hYes with
      | bind hYesNext =>
        cases hYesNext with
        | ret hRetY =>
          cases hNo with
          | cont =>
            cases hNextB with
            | cont =>
              cases hNext with
              | bind hNextNext =>
                cases hNextNext with
                | ret hRetN =>
                  refine ArrAccepted.WidthContracts.forRange
                    (hIdxNotInBody := hIdxNotIn) (hIdxNotInUpd := hIdxNotUpd)
                    (hLoAvVars := hLoV) (hHiAvVars := hHiV) (hLoAvArrs := hLoA)
                    (hHiAvArrs := hHiA) (hSafeInvs := hSafe) (hEntry := hEntry)
                    (hInit := hInit)
                    (hBody := ArrAccepted.ifJoin hDecY
                      (ArrAccepted.bind (ArrAccepted.ret hRetY))
                      ArrAccepted.cont ArrAccepted.cont)
                    (hPres := hPres)
                    (hNext := ArrAccepted.bind (ArrAccepted.ret hRetN))
                    ?_ ?_ ?_ ?_ ?_
                  · intro s _ _ bits hWidth
                    simp [task3FindWidths] at hWidth
                  · intro s _ _ _ id e hMem bits hWidth
                    have hEq : id = 9 ∧ e = .add (.var 9) (.const 1) := by
                      simpa using hMem
                    obtain ⟨rfl, -⟩ := hEq
                    simp [task3FindWidths] at hWidth
                  · intro dst src hMem
                    simp at hMem
                  · refine ArrAccepted.WidthContracts.ifJoin (hDec := hDecY)
                      (hYes := ArrAccepted.bind (ArrAccepted.ret hRetY))
                      (hNo := ArrAccepted.cont) (hNext := ArrAccepted.cont)
                      ?_ .cont .cont
                    refine ArrAccepted.WidthContracts.bind ?_ (.ret hRetY)
                    intro s hv _
                    refine ⟨32, by simp [task3FindWidths], ?_⟩
                    have hlt : (ArrProp.lt (.var 9) (.arrLen 0)).Holds s :=
                      hv _ (by simp)
                    have hlen : (ArrProp.lt (.arrLen 0) (.const 4294967296)).Holds s :=
                      hv _ (by
                        simp [filterArrAvoidsArrs, filterArrAvoidsVars,
                          ArrProp.avoidsVar, ArrExpr.avoidsVar, ArrFlow.assignedVars,
                          ArrFlow.assignedArrs])
                    simp only [ArrProp.Holds, ArrExpr.eval] at hlt hlen
                    show s.1 9 < 2 ^ 32
                    omega
                  · refine ArrAccepted.WidthContracts.bind ?_ (.ret hRetN)
                    intro s hv _
                    refine ⟨32, by simp [task3FindWidths], ?_⟩
                    have hlen : (ArrProp.lt (.arrLen 0) (.const 4294967296)).Holds s :=
                      hv _ (by
                        simp [filterArrAvoidsArrs, filterArrAvoidsVars,
                          ArrProp.avoidsVar, ArrExpr.avoidsVar, ArrFlow.assignedVars,
                          ArrFlow.assignedArrs])
                    simp only [ArrProp.Holds, ArrExpr.eval] at hlen
                    show (s.2 0).len < 2 ^ 32
                    omega

theorem task3_findIndexUnbounded_premise_fails :
    ¬ ∀ st : ArrState, (∀ f ∈ ([] : List ArrProp), f.Holds st) →
      WellTypedArrState task3FindWidths st →
      ∃ bits, task3FindWidths.scalarBits 3 = some bits ∧
        (ArrExpr.arrLen 0).fitsOn task3FindWidths st bits := by
  intro h
  obtain ⟨bits, hWidth, hFit⟩ := h
    (fun _ => 0, fun _ => { len := 4294967296, data := fun _ => 0 })
    (fun f hf => by simp at hf)
    ⟨fun id b hW => by
       by_cases hId : id = 3
       · subst id
         have hB : b = 32 := by
           have h8 : task3FindWidths.scalarBits 3 = some 32 := by
             simp [task3FindWidths]
           rw [h8] at hW
           exact (Option.some.inj hW).symm
         subst b
         show (0 : Nat) < 2 ^ 32
         decide
       · simp [task3FindWidths, hId] at hW,
     fun id b idx hW _ => by
       by_cases hId : id = 0
       · subst id
         have hB : b = 8 := by
           have h8 : task3FindWidths.arrayBits 0 = some 8 := by
             simp [task3FindWidths]
           rw [h8] at hW
           exact (Option.some.inj hW).symm
         subst b
         show (0 : Nat) < 2 ^ 8
         decide
       · simp [task3FindWidths, hId] at hW⟩
  have hBits : bits = 32 := (Option.some.inj hWidth).symm
  subst bits
  simp [ArrExpr.fitsOn, fitsWidth, ArrExpr.eval] at hFit

theorem task3_combined_preserves
    {st st' : ArrState} {fuel : Nat} {result : Option Nat}
    (hTyped : WellTypedArrState task3Widths st)
    (hValid : ∀ f ∈ ([.lt (.var 1) (.const 256)] : List ArrProp), f.Holds st)
    (hRun : ArrFlow.runAux fuel st
        (.forRange 9 (.const 0) (.const 2) []
          (.call "callee" [(2, .var 1)] [] 3 [] [] [] (.ret (.var 2)) .cont)
          [] []
          (.arrayInit 0 [.const 1, .var 2] (.bind 2 (.const 7) (.ret (.var 2))))) =
      some (st', result)) :
    WellTypedArrState task3Widths st' := by
  have hCallLoop : ∀ (fuel : Nat) (st : ArrState),
      (∀ f ∈ (.le (.const 0) (.var 9) :: .lt (.var 9) (.const 2) :: [] ++
        filterArrAvoidsArrs
          ((ArrFlow.call "callee" [(2, .var 1)] [] 3 [] [] [] (.ret (.var 2)) .cont).assignedArrs ++ ([] : List (Nat × Nat)).map Prod.fst)
          (filterArrAvoidsVars
            (9 :: ((ArrFlow.call "callee" [(2, .var 1)] [] 3 [] [] []
              (.ret (.var 2)) .cont).assignedVars ++ ([] : List (Nat × ArrExpr)).map Prod.fst))
            [.lt (.var 1) (.const 256)])), f.Holds st) →
      ∃ callSt, ArrFlow.runCallAux fuel st [(2, .var 1)] [] 3 [] (.ret (.var 2)) =
          some callSt ∧
        (∀ p ∈ ([] : List ArrProp), p.Holds callSt) ∧
        (∀ f ∈ filterArrAvoidsArrs (([] : List (Nat × Nat)).map Prod.fst ++
            (ArrFlow.ret (.var 2)).assignedArrs ++ ([] : List (Nat × Nat)).map Prod.fst)
          (filterArrAvoidsVars (3 :: (([(2, .var 1)] : List (Nat × ArrExpr)).map Prod.fst ++
            (ArrFlow.ret (.var 2)).assignedVars))
            (.le (.const 0) (.var 9) :: .lt (.var 9) (.const 2) :: [] ++
              filterArrAvoidsArrs
                ((ArrFlow.call "callee" [(2, .var 1)] [] 3 [] [] []
                  (.ret (.var 2)) .cont).assignedArrs ++ ([] : List (Nat × Nat)).map Prod.fst)
                (filterArrAvoidsVars
                  (9 :: ((ArrFlow.call "callee" [(2, .var 1)] [] 3 [] [] []
                    (.ret (.var 2)) .cont).assignedVars ++ ([] : List (Nat × ArrExpr)).map Prod.fst))
                  [.lt (.var 1) (.const 256)]))), f.Holds callSt) := by
    intro fuel s hv
    have hlt : (ArrProp.lt (.var 1) (.const 256)).Holds s :=
      hv _ (by
        simp [filterArrAvoidsArrs, filterArrAvoidsVars, ArrProp.avoidsVar,
          ArrExpr.avoidsVar, ArrFlow.assignedVars, ArrFlow.assignedArrs])
    refine ⟨arrCallOutputState 3 [] (s.1 1) s (arrCallInputState [(2, .var 1)] [] s),
      ?_, fun p hp => by simp at hp, ?_⟩
    · simp [ArrFlow.runCallAux, ArrFlow.runAux, arrCallInputState, updateEnv,
        ArrExpr.eval]
    · intro f hf
      have hframe : filterArrAvoidsArrs (([] : List (Nat × Nat)).map Prod.fst ++
            (ArrFlow.ret (.var 2)).assignedArrs ++ ([] : List (Nat × Nat)).map Prod.fst)
          (filterArrAvoidsVars (3 :: (([(2, .var 1)] : List (Nat × ArrExpr)).map Prod.fst ++
            (ArrFlow.ret (.var 2)).assignedVars))
            (.le (.const 0) (.var 9) :: .lt (.var 9) (.const 2) :: [] ++
              filterArrAvoidsArrs
                ((ArrFlow.call "callee" [(2, .var 1)] [] 3 [] [] []
                  (.ret (.var 2)) .cont).assignedArrs ++ ([] : List (Nat × Nat)).map Prod.fst)
                (filterArrAvoidsVars
                  (9 :: ((ArrFlow.call "callee" [(2, .var 1)] [] 3 [] [] []
                    (.ret (.var 2)) .cont).assignedVars ++ ([] : List (Nat × ArrExpr)).map Prod.fst))
                  [.lt (.var 1) (.const 256)]))) =
          [.le (.const 0) (.var 9), .lt (.var 9) (.const 2),
            .lt (.var 1) (.const 256)] := rfl
      rw [hframe] at hf
      simp at hf
      rcases hf with rfl | rfl | rfl
      · simp [ArrProp.Holds, ArrExpr.eval, arrCallOutputState, arrCallInputState,
          updateEnv]
      · simpa [ArrProp.Holds, ArrExpr.eval, arrCallOutputState, arrCallInputState,
          updateEnv] using hv (.lt (.var 9) (.const 2)) (by simp)
      · simpa [ArrProp.Holds, ArrExpr.eval, arrCallOutputState, arrCallInputState,
          updateEnv] using hlt
  refine ArrFlow.runAux_preserves_wellTyped (retEnsures := fun _ => [])
    (ArrAccepted.forRange
      (by simp [ArrFlow.assignedVars]) (by simp)
      (fun v _ => rfl) (fun v _ => rfl)
      (fun a ha => by simp [ArrFlow.assignedArrs] at ha)
      (fun a ha => by simp [ArrFlow.assignedArrs] at ha)
      (fun inv hInv => by simp at hInv)
      (by intro st _; change 0 ≤ 2; omega)
      (fun inv hInv => by simp at hInv)
      (ArrAccepted.call hCallLoop ArrAccepted.cont)
      (fun _ _ inv hInv => by simp at hInv)
      (ArrAccepted.arrayInit
        (fun e he => by
          have hCases : e = .const 1 ∨ e = .var 2 := by simpa using he
          rcases hCases with rfl | rfl <;> rfl)
        (ArrAccepted.bind (ArrAccepted.ret fun g hg => by simp at hg)))) ?_
    fuel st st' result hTyped hValid hRun
  intro retEnsures out h
  cases h with
  | forRange hIdxNotIn hIdxNotUpd hLoV hHiV hLoA hHiA hSafe hEntry hInit hBody hPres hNext =>
    cases hBody with
    | call hCall' hBodyNext =>
      cases hBodyNext with
      | cont =>
        cases hNext with
        | arrayInit hAv hNextNext =>
          cases hNextNext with
          | bind hNextNextNext =>
            cases hNextNextNext with
            | ret hRetN =>
              refine ArrAccepted.WidthContracts.forRange
                (hIdxNotInBody := hIdxNotIn) (hIdxNotInUpd := hIdxNotUpd)
                (hLoAvVars := hLoV) (hHiAvVars := hHiV) (hLoAvArrs := hLoA)
                (hHiAvArrs := hHiA) (hSafeInvs := hSafe) (hEntry := hEntry)
                (hInit := hInit) (hBody := ArrAccepted.call hCall' ArrAccepted.cont)
                (hPres := hPres)
                (hNext := ArrAccepted.arrayInit hAv
                  (ArrAccepted.bind (ArrAccepted.ret hRetN)))
                ?_ ?_ ?_ ?_ ?_
              · intro s _ _ bits hWidth
                simp [task3Widths] at hWidth
              · intro s _ _ _ id e hMem bits hWidth
                have hEq : id = 9 ∧ e = .add (.var 9) (.const 1) := by
                  simpa using hMem
                obtain ⟨rfl, -⟩ := hEq
                simp [task3Widths] at hWidth
              · intro dst src hMem
                simp at hMem
              · refine ArrAccepted.WidthContracts.call (hCall := hCall')
                  (hNext := ArrAccepted.cont) ?_ ?_ ?_ ?_ ?_ .cont
                · intro s hv _ id e hMem bits hWidth
                  have hEq : id = 2 ∧ e = .var 1 := by simpa using hMem
                  obtain ⟨rfl, rfl⟩ := hEq
                  have hBits : bits = 8 := (Option.some.inj hWidth).symm
                  subst bits
                  exact hv (.lt (.var 1) (.const 256)) (by
                    simp [filterArrAvoidsArrs, filterArrAvoidsVars, ArrProp.avoidsVar,
                      ArrExpr.avoidsVar, ArrFlow.assignedVars, ArrFlow.assignedArrs])
                · intro id src hMem
                  simp at hMem
                · intro dst src hMem
                  simp at hMem
                · intro fuel' s s' r hv ht hr
                  have hInput : WellTypedArrState task3Widths
                      (arrCallInputState [(2, .var 1)] [] s) :=
                    arrCallInputState_preserves_wellTyped task3Widths _ _ s ht
                      (fun id e hMem bits hWidth => by
                        have hEq : id = 2 ∧ e = .var 1 := by simpa using hMem
                        obtain ⟨rfl, rfl⟩ := hEq
                        have hBits : bits = 8 := (Option.some.inj hWidth).symm
                        subst bits
                        exact hv (.lt (.var 1) (.const 256)) (by
                          simp [filterArrAvoidsArrs, filterArrAvoidsVars,
                            ArrProp.avoidsVar, ArrExpr.avoidsVar, ArrFlow.assignedVars,
                            ArrFlow.assignedArrs]))
                      (fun id src hMem => by simp at hMem)
                  simp [ArrFlow.runAux] at hr
                  obtain ⟨rfl, -⟩ := hr
                  exact hInput
                · intro fuel' s s' res hv hr bits hWidth
                  have hBits : bits = 8 := (Option.some.inj hWidth).symm
                  subst bits
                  simp [ArrFlow.runAux, arrCallInputState] at hr
                  obtain ⟨-, rfl⟩ := hr
                  exact hv (.lt (.var 1) (.const 256)) (by
                    simp [filterArrAvoidsArrs, filterArrAvoidsVars, ArrProp.avoidsVar,
                      ArrExpr.avoidsVar, ArrFlow.assignedVars, ArrFlow.assignedArrs])
              · refine ArrAccepted.WidthContracts.arrayInit (hAv := hAv)
                  (hNext := ArrAccepted.bind (ArrAccepted.ret hRetN)) ?_ ?_
                · intro s _ ht
                  refine ⟨8, by simp [task3Widths], fun e he => ?_⟩
                  have hCases : e = .const 1 ∨ e = .var 2 := by simpa using he
                  rcases hCases with rfl | rfl
                  · show (1 : Nat) < 2 ^ 8
                    decide
                  · exact ht.1 2 8 (by simp [task3Widths])
                · refine ArrAccepted.WidthContracts.bind ?_ (.ret hRetN)
                  intro s _ _
                  exact ⟨8, by simp [task3Widths], by
                    show (7 : Nat) < 2 ^ 8; decide⟩

end Aethel.PointCollections

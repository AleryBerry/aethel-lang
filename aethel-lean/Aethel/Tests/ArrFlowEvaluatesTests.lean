import Aethel.Laws.PointCollections

namespace Aethel.Tests.ArrFlowEvaluatesTests

open Aethel.PointCollections

private def emptyState : ArrState :=
  (fun _ => 0, fun _ => ⟨0, fun _ => 0⟩)

private def bindBranch : ArrFlow :=
  .bind 0 (.const 5)
    (.branch (.lt (.var 0) (.const 10))
      (.ret (.var 0))
      (.ret (.const 0)))

theorem return_evaluates :
    ArrFlow.Evaluates (.ret (.const 7)) emptyState emptyState (some 7) := by
  exact .ret

theorem continuation_evaluates :
    ArrFlow.Evaluates .cont emptyState emptyState none := by
  exact .cont

theorem evaluation_is_deterministic
    {flow : ArrFlow} {input out₁ out₂ : ArrState} {result₁ result₂ : Option Nat}
    (h₁ : ArrFlow.Evaluates flow input out₁ result₁)
    (h₂ : ArrFlow.Evaluates flow input out₂ result₂) :
    out₁ = out₂ ∧ result₁ = result₂ :=
  ArrFlow.Evaluates.deterministic h₁ h₂

theorem bind_branch_evaluates :
    ∃ output, ArrFlow.Evaluates bindBranch emptyState output (some 5) := by
  refine ⟨(updateEnv emptyState.1 0 5, emptyState.2), ?_⟩
  apply ArrFlow.Evaluates.bind
  apply ArrFlow.Evaluates.branch_true
  · decide
  · exact .ret

private def arrayProgram : ArrFlow :=
  .arrayInit 1 [.const 7, .const 11]
    (.arrayRead 2 1 (.const 1)
      (.arrayWrite 3 1 (.const 0) (.var 2)
        (.arraySwap 4 3 (.const 0) (.const 1)
          (.arrayCopy 5 4
            (.ret (.select (.var 5) (.const 0)))))))

theorem array_operations_evaluate :
    ∃ output, ArrFlow.Evaluates arrayProgram emptyState output (some 11) := by
  let init : ArrState :=
    (emptyState.1, updateArrEnv emptyState.2 1 (ArrVal.ofList [7, 11]))
  let read : ArrState := (updateEnv init.1 2 11, init.2)
  let written : ArrState :=
    (read.1, updateArrEnv read.2 3 ((read.2 1).write 0 11))
  let swapped : ArrState :=
    (written.1, updateArrEnv written.2 4 ((written.2 3).swap 0 1))
  let copied : ArrState := (swapped.1, updateArrEnv swapped.2 5 (swapped.2 4))
  refine ⟨copied, ?_⟩
  unfold arrayProgram
  apply ArrFlow.Evaluates.arrayInit
  apply ArrFlow.Evaluates.arrayRead
  · simp [ArrExpr.eval, ArrVal.ofList, updateArrEnv, emptyState]
  · apply ArrFlow.Evaluates.arrayWrite
    · simp [ArrExpr.eval, ArrVal.ofList, updateArrEnv, emptyState]
    · apply ArrFlow.Evaluates.arraySwap
      · simp [ArrExpr.eval, ArrVal.ofList, ArrVal.write, updateEnv, updateArrEnv, emptyState]
      · simp [ArrExpr.eval, ArrVal.ofList, ArrVal.write, updateEnv, updateArrEnv, emptyState]
      · apply ArrFlow.Evaluates.arrayCopy
        simpa [copied, swapped, written, read, init, ArrExpr.eval, ArrTerm.eval,
          ArrVal.ofList, ArrVal.write, ArrVal.swap, updateEnv, updateArrEnv, emptyState] using
          (ArrFlow.Evaluates.ret (st := copied)
            (value := .select (.var 5) (.const 0)))

private def shortWhile : ArrFlow :=
  .whileLoop (.lt (.var 0) (.const 2)) []
    (.sub (.const 2) (.var 0))
    .cont
    [(0, .add (.var 0) (.const 1))]
    []
    (.ret (.var 0))

private def incrementState (st : ArrState) : ArrState :=
  (applyArrScalarUpdates [(0, .add (.var 0) (.const 1))] st,
    applyArrEnvUpdates [] st.2)

private def afterTwoIncrements : ArrState := incrementState (incrementState emptyState)

private def nestedInner : ArrFlow :=
  .whileLoop (.lt (.var 0) (.const 1)) []
    (.sub (.const 1) (.var 0))
    .cont
    [(0, .add (.var 0) (.const 1))]
    []
    .cont

private def nestedOuter : ArrFlow :=
  .whileLoop (.lt (.var 1) (.const 1)) []
    (.sub (.const 1) (.var 1))
    nestedInner
    [(1, .add (.var 1) (.const 1))]
    []
    (.ret (.var 0))

theorem nested_while_evaluates :
    ∃ output, ArrFlow.Evaluates nestedOuter emptyState output (some 1) := by
  let innerOutput := incrementState emptyState
  let outerOutput :=
    (applyArrScalarUpdates [(1, .add (.var 1) (.const 1))] innerOutput,
      applyArrEnvUpdates [] innerOutput.2)
  refine ⟨outerOutput, ?_⟩
  unfold nestedOuter
  apply ArrFlow.Evaluates.whileLoop_step_cont
  · decide
  · unfold nestedInner
    apply ArrFlow.Evaluates.whileLoop_step_cont
    · decide
    · exact .cont
    · apply ArrFlow.Evaluates.whileLoop_false
      · decide
      · exact .cont
  · apply ArrFlow.Evaluates.whileLoop_false
    · decide
    · exact .ret

theorem measured_while_evaluates :
    ∃ output, ArrFlow.Evaluates shortWhile emptyState output (some 2) := by
  refine ⟨afterTwoIncrements, ?_⟩
  unfold shortWhile
  apply ArrFlow.Evaluates.whileLoop_step_cont
  · decide
  · exact .cont
  · apply ArrFlow.Evaluates.whileLoop_step_cont
    · decide
    · exact .cont
    · apply ArrFlow.Evaluates.whileLoop_false
      · decide
      · simpa [afterTwoIncrements, incrementState, applyArrScalarUpdates,
          applyArrEnvUpdates, updateEnv, ArrExpr.eval, emptyState] using
          (ArrFlow.Evaluates.ret (st := afterTwoIncrements) (value := .var 0))

private def shortFor : ArrFlow :=
  .forRange 0 (.const 0) (.const 2) [] .cont [] [] (.ret (.var 0))

theorem for_range_evaluates :
    ∃ output, ArrFlow.Evaluates shortFor emptyState output (some 2) := by
  refine ⟨afterTwoIncrements, ?_⟩
  unfold shortFor
  apply ArrFlow.Evaluates.forRange_cont
  · apply ArrFlow.ForEvaluates.step_cont
    · exact .cont
    · apply ArrFlow.ForEvaluates.step_cont
      · exact .cont
      · exact ArrFlow.ForEvaluates.zero
  · simpa [afterTwoIncrements, incrementState, applyArrScalarUpdates,
      applyArrEnvUpdates, updateEnv, ArrExpr.eval, emptyState] using
      (ArrFlow.Evaluates.ret (st := afterTwoIncrements) (value := .var 0))

private def callProgram : ArrFlow :=
  .call "identity" [(0, .const 6)] [] 1 [] [] []
    (.ret (.var 0))
    (.ret (.var 1))

theorem call_evaluates :
    ∃ output, ArrFlow.Evaluates callProgram emptyState output (some 6) := by
  let calleeInput := arrCallInputState [(0, .const 6)] [] emptyState
  let callerOutput := arrCallOutputState 1 [] 6 emptyState calleeInput
  refine ⟨callerOutput, ?_⟩
  unfold callProgram
  apply ArrFlow.Evaluates.call_body_ret
  · exact .ret
  · simpa [callerOutput, calleeInput, arrCallInputState, arrCallOutputState,
      updateEnv, updateArrEnv, ArrExpr.eval, emptyState] using
      (ArrFlow.Evaluates.ret (st := callerOutput) (value := .var 1))

private def truncatedLoop : ArrFlow :=
  .whileLoop .tt [] (.const 0) .cont [] [] .cont

theorem unchecked_loop_runner_truncates_with_guard_true :
    ∃ output, truncatedLoop.runAux 0 emptyState = some (output, none) ∧
      ArrProp.evalBool .tt output = true := by
  exact ⟨emptyState, rfl, rfl⟩

private def outOfBoundsRead : ArrFlow :=
  .arrayRead 1 0 (.const 0) .cont

theorem out_of_bounds_runner_faults :
    outOfBoundsRead.runAux 0 emptyState = none := by
  rfl

theorem out_of_bounds_has_no_successful_evaluation :
    ¬ ∃ output result, ArrFlow.Evaluates outOfBoundsRead emptyState output result := by
  rintro ⟨output, result, hEval⟩
  cases hEval with
  | arrayRead hBound _ =>
    simp [ArrExpr.eval, emptyState] at hBound

end Aethel.Tests.ArrFlowEvaluatesTests

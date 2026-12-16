import Aethel.Laws.CompanionEvidence

namespace Aethel.Tests.CompanionEvidenceTests

open Aethel.PointPackage
open Aethel.PointCollections
open Aethel.LawAutoProver
open Aethel.PointLaws

private def trueLawGoal : LawGoal :=
  ⟨"true-law", [], .tt⟩

private def falseLawGoal : LawGoal :=
  ⟨"false-law", [], .ff⟩

theorem true_law_goal_is_valid : LawGoal.Valid trueLawGoal := by
  intro env _
  trivial

theorem false_law_goal_is_not_valid : ¬ LawGoal.Valid falseLawGoal := by
  intro h
  have hFalse := h (fun _ => 0) (by intro p hp; cases hp)
  exact hFalse

theorem exact_law_goal_evidence_discharges :
    (LawGoal.discharge trueLawGoal [⟨trueLawGoal, true_law_goal_is_valid⟩]).isSome = true := by
  rfl

theorem mismatched_law_goal_evidence_does_not_discharge :
    (LawGoal.discharge falseLawGoal [⟨trueLawGoal, true_law_goal_is_valid⟩]).isSome = false := by
  rfl

private def trueArrGoal : ArrGoal :=
  ⟨"true-array", [], .tt⟩

private def falseArrGoal : ArrGoal :=
  ⟨"false-array", [], .ff⟩

theorem true_array_goal_is_valid : ArrGoal.Valid trueArrGoal := by
  intro st _
  trivial

theorem false_array_goal_is_not_valid : ¬ ArrGoal.Valid falseArrGoal := by
  intro h
  exact h (fun _ => 0, fun _ => ⟨0, fun _ => 0⟩) (by simp [falseArrGoal])

theorem exact_array_goal_evidence_discharges :
    (ArrGoal.discharge trueArrGoal [⟨trueArrGoal, true_array_goal_is_valid⟩]).isSome = true := by
  rfl

theorem mismatched_array_goal_evidence_does_not_discharge :
    (ArrGoal.discharge falseArrGoal [⟨trueArrGoal, true_array_goal_is_valid⟩]).isSome = false := by
  rfl

private def constantFn (postconditions : List LawProp) : VerifiedFn :=
  { name := "constant_one"
    params := []
    resultWidth := .u8
    preconditions := []
    postconditions
    measure := none
    flow := .ret (.const 1) }

private def constantFnEnv : FnEnv := fun _ _ => 0

theorem constant_function_obligation_is_valid :
    FnObligation.Valid constantFnEnv (constantFn [.eq (.var 0) (.const 1)]) := by
  intro args hLength hFits hPre
  cases args with
  | nil =>
    simp at hLength
    refine ⟨1, .ret, by decide, ?_⟩
    intro p hMem
    simp [constantFn] at hMem
    subst p
    simp [constantFn, LawProp.Holds, LawExpr.eval]
  | cons arg rest =>
    simp [constantFn] at hLength

theorem false_function_postcondition_is_rejected :
    ¬ FnObligation.Valid constantFnEnv (constantFn [.ff]) := by
  intro h
  have hArgs := h [] (by simp [constantFn]) (by intro p hP; cases hP) (by intro p hP; cases hP)
  rcases hArgs with ⟨result, _, _, hPosts⟩
  have hFalse := hPosts .ff (by simp [constantFn])
  exact hFalse

private def emptyWidthArtifact : ArrWidthArtifact :=
  { scalarEntries := []
    arrayEntries := []
    scalarCompatible := by
      intro id bits₁ bits₂ h₁
      cases h₁
    arrayCompatible := by
      intro id bits₁ bits₂ h₁
      cases h₁ }

private def constantArrFn (postconditions : List ArrProp) : ArrFn :=
  { name := "array_constant_one"
    params := []
    resultBits := 8
    resultId := 0
    nextVar := 1
    nextArr := 0
    arrayParamResults := []
    flow := .ret (.const 1)
    preconditions := []
    postconditions
    widths := emptyWidthArtifact.toCtx }

theorem constant_collection_obligation_is_valid :
    ArrObligation.Valid (constantArrFn []) emptyWidthArtifact := by
  intro st hPre hTyped
  refine ⟨st, 1, .ret, hTyped, ?_, ?_⟩
  · change 1 < 2 ^ 8
    decide
  intro p hMem
  cases hMem

theorem false_collection_postcondition_is_rejected :
    ¬ ArrObligation.Valid (constantArrFn [.ff]) emptyWidthArtifact := by
  intro h
  let st : ArrState := (fun _ => 0, fun _ => ⟨0, fun _ => 0⟩)
  have hTyped : WellTypedArrState emptyWidthArtifact.toCtx st := by
    constructor
    · intro id bits hWidth
      simp [ArrWidthArtifact.toCtx, emptyWidthArtifact] at hWidth
    · intro id bits idx hWidth _
      simp [ArrWidthArtifact.toCtx, emptyWidthArtifact] at hWidth
  have hResult := h st (by intro p hP; cases hP) hTyped
  rcases hResult with ⟨out, result, _, _, _, hPosts⟩
  exact hPosts .ff (by simp [constantArrFn])

private def packageEvidence : PackageEvidence :=
  { lawEvidence := []
    functionEvidence := [
      ⟨"main", constantFn [.eq (.var 0) (.const 1)], constantFnEnv,
        constant_function_obligation_is_valid⟩]
    collectionEvidence := [
      ⟨"main", constantArrFn [], emptyWidthArtifact,
        constant_collection_obligation_is_valid⟩]
    lawGoalEvidence := [⟨trueLawGoal, true_law_goal_is_valid⟩]
    arrGoalEvidence := [⟨trueArrGoal, true_array_goal_is_valid⟩] }

example : packageEvidence.lawEvidence = [] := rfl
example : packageEvidence.functionEvidence.head?.map (·.function.name) = some "constant_one" := rfl
example : packageEvidence.collectionEvidence.head?.map (·.function.name) = some "array_constant_one" := rfl
example : packageEvidence.lawGoalEvidence.length = 1 := rfl
example : packageEvidence.arrGoalEvidence.length = 1 := rfl

end Aethel.Tests.CompanionEvidenceTests

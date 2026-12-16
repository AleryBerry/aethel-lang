import Aethel.Laws.CompanionGoals
import Lean

open Aethel.PointPackage Aethel.PointCollections

private def twoElementArraySource : String :=
  "fn main(arr: [u8]) -> u8 law { when arr.len == 2; when arr[0] == 3; when arr[1] == 3; always forall i in 0..arr.len => arr[i] == 3; } { return 0; }"

private def twoElementArrayPackage : CheckedSnapshot :=
  ⟨{ version := 1, entry := "main", modules := [{ key := "main", source := twoElementArraySource }] },
    rfl, by simp, by simp, []⟩

private def companionLoopSource : String :=
  "fn count(n: u8, arr: [u8]) -> u8 law { when arr.len > 0; when arr[0] == 3; } { while n > 0 invariant { always arr[0] == 3; } decreases n { n = 0; } return 0; }"

private def companionLoopPackage : CheckedSnapshot :=
  ⟨{ version := 1, entry := "main", modules := [{ key := "main", source := companionLoopSource }] },
    rfl, by simp, by simp, []⟩

private def companionEvidenceLoopSource : String :=
  "fn count(n: u8, arr: [u8]) -> u8 law { when arr.len == 2; when arr[0] == 3; when arr[1] == 3; } { while n > 0 invariant { always forall k in 0..arr.len => arr[k] == 3; } decreases n { return 0; } return 0; }"

private def companionEvidenceLoopPackage : CheckedSnapshot :=
  ⟨{ version := 1, entry := "main", modules := [{ key := "main", source := companionEvidenceLoopSource }] },
    rfl, by simp, by simp, []⟩

private def companionForSource : String :=
  "fn scan(arr: [u8]) -> u8 law { when arr.len < 4294967296; when arr.len > 0; when arr[0] == 3; } { for i in 0..arr.len invariant { always arr[0] == 3; } { } return 0; }"

private def companionForPackage : CheckedSnapshot :=
  ⟨{ version := 1, entry := "main", modules := [{ key := "main", source := companionForSource }] },
    rfl, by simp, by simp, []⟩

private def exactArrFactEvidence : ArrEvidenceProvider := fun facts goal =>
  if hGoal : goal ∈ facts then
    some ⟨fun _ hFacts => hFacts goal hGoal⟩
  else none

private theorem forallSelectFromTwoFacts (facts : List ArrProp) (arr k : Nat)
    (hLen : .eq (.arrLen arr) (.const 2) ∈ facts)
    (hZero : .eq (.select (.var arr) (.const 0)) (.const 3) ∈ facts)
    (hOne : .eq (.select (.var arr) (.const 1)) (.const 3) ∈ facts) :
    ArrFactsEntails facts (.forallRange k (.const 0) (.arrLen arr)
      (.eq (.select (.var arr) (.var k)) (.const 3))) := by
  intro st hFacts idx hlo hhi
  have hLength := hFacts _ hLen
  have hZero' := hFacts _ hZero
  have hOne' := hFacts _ hOne
  simp only [ArrProp.Holds, ArrExpr.eval] at hLength hZero' hOne' hlo hhi
  have hIdx : idx = 0 ∨ idx = 1 := by omega
  rcases hIdx with hIdx | hIdx
  · subst idx
    simpa [ArrProp.Holds, ArrExpr.eval, hZero']
  · subst idx
    simpa [ArrProp.Holds, ArrExpr.eval, hOne']

private def twoElementArrayEvidence : ArrEvidenceProvider := fun facts goal =>
  match goal with
  | .forallRange k (.const 0) (.arrLen arr)
      (.eq (.select (.var bodyArr) (.var bodyIdx)) (.const 3)) =>
    if hArr : bodyArr = arr then
      if hIdx : bodyIdx = k then
        if hLen : ArrProp.eq (.arrLen arr) (.const 2) ∈ facts then
          if hZero : ArrProp.eq (.select (.var arr) (.const 0)) (.const 3) ∈ facts then
            if hOne : ArrProp.eq (.select (.var arr) (.const 1)) (.const 3) ∈ facts then
              some ⟨by
                subst bodyArr
                subst bodyIdx
                exact forallSelectFromTwoFacts facts arr k hLen hZero hOne⟩
            else none
          else none
        else none
      else none
    else none
  | _ => none

private def twoElementArrayGoal (goal : ArrGoal) : Bool :=
  match goal.conclusion with
  | .forallRange _ (.const 0) (.arrLen _) _ => true
  | _ => false

private def checkTwoElementCompanionFixture : IO Unit := do
  let goals ← match collectionGoals twoElementArrayPackage false with
    | .ok goals => pure goals
    | .error msg => throw (IO.userError msg)
  let some goal := goals.find? twoElementArrayGoal |
    throw (IO.userError "companion omitted the unresolved universal return goal")
  unless !proveArrPoint goal.context goal.conclusion do
    throw (IO.userError "fixture goal unexpectedly passed the built-in prover")
  if (admitCollectionProofSource twoElementArrayPackage).isOk then
    throw (IO.userError "collection admission accepted the source without companion evidence")
  let .ok admitted := admitCollectionProofSourceWithEvidence
      twoElementArrayPackage twoElementArrayEvidence |
    throw (IO.userError "exact return evidence did not admit the collection")
  unless admitted.function.name == "main" do
    throw (IO.userError "companion admitted an unexpected collection function")
  let mismatched : PackageEvidence :=
    { PackageEvidence.empty with
      arrGoalEvidence := [⟨⟨"wrong", [], .tt⟩, by
        intro st _
        trivial⟩] }
  unless (mismatched.arrProvider goal.context goal.conclusion).isNone do
    throw (IO.userError "mismatched array goal evidence discharged a return obligation")
  if (admitCollectionProofSourceWithEvidence twoElementArrayPackage mismatched.arrProvider).isOk then
    throw (IO.userError "collection admission accepted mismatched array goal evidence")

#eval checkTwoElementCompanionFixture

private def checkLoopCompanionFixture : IO Unit := do
  let goals ← match collectionGoals companionLoopPackage true with
    | .ok goals => pure goals
    | .error msg => throw (IO.userError msg)
  unless goals.any (fun g => g.name.endsWith "_while_init_0") do
    throw (IO.userError "companion omitted the while invariant entry goal")
  unless goals.any (fun g => g.name.endsWith "_while_preserve_0") do
    throw (IO.userError "companion omitted the while invariant preservation goal")
  unless goals.any (fun g => g.name.endsWith "_while_decrease") do
    throw (IO.userError "companion omitted the while measure decrease goal")
  let some _initGoal := goals.find? (fun g => g.name.endsWith "_while_init_0") |
    throw (IO.userError "while invariant entry goal disappeared")
  let evidenceGoals ← match collectionGoals companionEvidenceLoopPackage true with
    | .ok goals => pure goals
    | .error msg => throw (IO.userError msg)
  let some evidenceInitGoal := evidenceGoals.find? (fun g => g.name.endsWith "_while_init_0") |
    throw (IO.userError "while evidence fixture omitted its invariant entry goal")
  unless !proveArrPoint evidenceInitGoal.context evidenceInitGoal.conclusion do
    throw (IO.userError "while evidence fixture invariant entry is still auto-provable")
  if admitCollectionProofSourceWithEvidence companionEvidenceLoopPackage (fun _ _ => none) |>.isOk then
    throw (IO.userError "collection admission accepted the loop without companion evidence")
  unless (twoElementArrayEvidence evidenceInitGoal.context evidenceInitGoal.conclusion).isSome do
    throw (IO.userError "loop companion did not provide exact invariant entry evidence")
  if admitCollectionProofSourceWithEvidence companionEvidenceLoopPackage
      (fun facts goal => match goal with
        | .tt => exactArrFactEvidence facts .tt
        | _ => none) |>.isOk then
    throw (IO.userError "collection admission accepted mismatched loop-goal evidence")
  let admitted := admitCollectionProofSourceWithEvidence companionEvidenceLoopPackage twoElementArrayEvidence
  let failure := match admitted with
    | .ok _ => ""
    | .error msg => msg
  unless admitted.isOk do
    throw (IO.userError s!"exact loop invariant evidence did not admit the collection: {failure}")
  let forGoals ← match collectionGoals companionForPackage true with
    | .ok goals => pure goals
    | .error msg => throw (IO.userError msg)
  unless forGoals.any (fun g => g.name.endsWith "_for_range") do
    throw (IO.userError "companion omitted the for range obligation")
  unless forGoals.any (fun g => g.name.endsWith "_for_init_0") do
    throw (IO.userError "companion omitted the for invariant entry goal")
  unless forGoals.any (fun g => g.name.endsWith "_for_preserve_0") do
    throw (IO.userError "companion omitted the for invariant preservation goal")

#eval checkLoopCompanionFixture

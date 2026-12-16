import Aethel.Laws.LawEvidence
import Aethel.Laws.PointSource
import Aethel.Laws.PointPermutation.PermCore

namespace Aethel.PointPackage

open Aethel.PointCollections
open LawAutoProver PointLaws

structure ArrGoal where
  name : String
  context : List ArrProp
  conclusion : ArrProp
  deriving DecidableEq

def ArrGoal.Valid (goal : ArrGoal) : Prop :=
  ∀ env, (∀ fact ∈ goal.context, fact.Holds env) → goal.conclusion.Holds env

/-- Match a local obligation by exact context and conclusion. The diagnostic
    name is intentionally excluded from proposition identity. -/
def ArrGoal.discharge (goal : ArrGoal) :
    List { g : ArrGoal // g.Valid } → Option (PLift goal.Valid)
  | [] => none
  | ⟨candidate, valid⟩ :: rest =>
    if hContext : candidate.context = goal.context then
      if hConclusion : candidate.conclusion = goal.conclusion then
        some ⟨fun env hFacts => by
          have hCandidateFacts : ∀ fact ∈ candidate.context, fact.Holds env := by
            intro fact hMem
            exact hFacts fact (by simpa [hContext] using hMem)
          have hHolds := valid env hCandidateFacts
          simpa [hConclusion] using hHolds⟩
      else ArrGoal.discharge goal rest
    else ArrGoal.discharge goal rest

/-- A function contract is tied to its source module, elaborated body, and
    package function environment. The proof cannot be supplied by JSON. -/
structure FnObligation where
  moduleKey : String
  function : VerifiedFn
  fnEnv : FnEnv
  valid : FnObligation.Valid fnEnv function

def ArrObligation.Valid (f : ArrFn) (widths : ArrWidthArtifact) : Prop :=
  ∀ st, (∀ p ∈ f.preconditions, p.Holds st) →
    WellTypedArrState widths.toCtx st →
    ∃ out result, ArrFlow.Evaluates f.flow st out (some result) ∧
      WellTypedArrState widths.toCtx out ∧
      fitsWidth f.resultBits result ∧
      ∀ post ∈ f.postconditions, post.Holds out

/-- A collection contract is tied to the source-derived function and its
    package-wide width artifact. Its meaning uses independent `ArrFlow`
    semantics rather than the fuel-indexed executable checker. -/
structure ArrObligation where
  moduleKey : String
  function : ArrFn
  widths : ArrWidthArtifact
  valid : ArrObligation.Valid function widths

/-- Kernel-checked evidence produced by the companion driver. The base
    `CheckedSnapshot` remains source-only to avoid an import cycle with the
    flow models; admission receives this bundle separately. -/
structure PackageEvidence where
  lawEvidence : List Evidence
  functionEvidence : List FnObligation
  collectionEvidence : List ArrObligation
  lawGoalEvidence : List { goal : LawGoal // goal.Valid }
  arrGoalEvidence : List { goal : ArrGoal // goal.Valid }
  totalEvidence : List TotalFunction := []

def PackageEvidence.empty : PackageEvidence :=
  { lawEvidence := []
    functionEvidence := []
    collectionEvidence := []
    lawGoalEvidence := []
    arrGoalEvidence := [] }

def PackageEvidence.scalar (proofs : PackageEvidence) : ScalarEvidence :=
  ⟨proofs.lawGoalEvidence, proofs.totalEvidence⟩

/-- Adapt the generated, exact-context array goals to the return-site provider
    used by independent ArrFlow admission. The label is diagnostic only. -/
def PackageEvidence.arrProvider (proofs : PackageEvidence) : ArrEvidenceProvider :=
  fun facts goal =>
    let requested : ArrGoal := ⟨"", facts, goal⟩
    match ArrGoal.discharge requested proofs.arrGoalEvidence with
    | some evidence => some ⟨evidence.down⟩
    | none => none

def admitProofSourceWithEvidence (package : CheckedSnapshot) (proofs : PackageEvidence) :=
  admitProofSource { package with evidence := proofs.lawEvidence } proofs.scalar

end Aethel.PointPackage

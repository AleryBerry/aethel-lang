import Aethel.Laws.CompanionEvidence

namespace Aethel.Tests.FunctionCompanionTests

open Aethel.PointPackage
open Aethel.LawAutoProver
open Aethel.PointLaws

private def scalarPackage : CheckedSnapshot :=
  ⟨⟨1, "main", [⟨"main", "fn main() -> u8 { 0 }"⟩]⟩,
    rfl, by decide, by decide, []⟩

private def squareBoundContext : List LawProp :=
  [.le (.var 0) (.const 5)]

private def squareBoundGoal : LawProp :=
  .le (.mul (.var 0) (.var 0)) (.mulConst 5 (.var 0))

private def squareBoundEvidenceGoal : LawGoal :=
  ⟨"square-bound", squareBoundContext, squareBoundGoal⟩

theorem square_bound_is_valid : LawGoal.Valid squareBoundEvidenceGoal := by
  intro env hFacts
  have hx : env 0 ≤ 5 := by
    have h := hFacts (.le (.var 0) (.const 5)) (by
      change .le (.var 0) (.const 5) ∈ squareBoundContext
      simp [squareBoundContext])
    simpa [LawProp.Holds, LawExpr.eval] using h
  change env 0 * env 0 ≤ 5 * env 0
  exact Nat.mul_le_mul_right (env 0) hx

#guard provePoint squareBoundContext (.le (.var 0) (.const 5)) == true
#guard provePoint squareBoundContext (.le (.mul (.var 0) (.var 0)) (.const 25)) == true

private def openAssertion : Flow :=
  .obligations [squareBoundGoal] (.ret (.const 0))

#guard match openAssertion.check scalarPackage squareBoundContext with
  | .error _ => true
  | .ok _ => false

#guard match openAssertion.checkBlockWithEvidence scalarPackage
    [⟨squareBoundEvidenceGoal, square_bound_is_valid⟩] [] (fun _ => [])
    squareBoundContext with
  | .ok _ => true
  | .error _ => false

end Aethel.Tests.FunctionCompanionTests

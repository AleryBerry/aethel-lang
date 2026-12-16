import Aethel.Laws.DomainVerify

namespace Aethel.Tests.ModularDescentTests

open Aethel.ModularDescent
open Aethel.DomainVerify

private def ternaryDescent : Program :=
  ⟨3, [(1, 0), (1, 1), (1, 1)]⟩

theorem ternary_table_is_well_formed : ternaryDescent.WellFormed := by
  change 0 < 3 ∧ [(1, 0), (1, 1), (1, 1)].length = 3
  exact ⟨by omega, rfl⟩

#guard checkOne ternaryDescent 20 8 20
#guard checkDomain ternaryDescent 20 8 20
#guard (certifyModular ternaryDescent 20 8 20).isSome
example : PiecewiseTransition ternaryDescent 20 (step ternaryDescent 20) := by
  exact step_satisfies_piecewise ternary_table_is_well_formed

theorem ternary_checker_refines_piecewise_run :
    ∀ n, 0 < n → n ≤ 20 → PiecewiseRuns ternaryDescent 20 n := by
  apply checkDomain_piecewise_sound (fuel := 8) ternary_table_is_well_formed
  decide

theorem ternary_certificate_proves_all_inputs_through_twenty :
    ∀ n, 0 < n → n ≤ 20 → Runs ternaryDescent 20 n := by
  let cert := (certifyModular ternaryDescent 20 8 20).get (by decide)
  exact cert.proof

private def malformedTable : Program := ⟨3, [(1, 0), (1, 1)]⟩

#guard (certifyModular malformedTable 20 8 20).isNone

end Aethel.Tests.ModularDescentTests

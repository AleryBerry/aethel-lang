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

private def nonDescending : Program := ⟨3, [(3, 0), (3, 0), (3, 0)]⟩

/-- The checker rejects a well-formed table whose selected transition traps a
positive input at zero instead of reaching the distinguished terminal state. -/
theorem nonDescending_is_well_formed : nonDescending.WellFormed := by
  change 0 < 3 ∧ [(3, 0), (3, 0), (3, 0)].length = 3
  exact ⟨by omega, rfl⟩

#guard !checkOne nonDescending 20 16 2
#guard (certifyModular nonDescending 20 16 20).isNone

theorem nonDescending_transition_is_stated_independently :
    PiecewiseTransition nonDescending 2 (step nonDescending 2) := by
  exact step_satisfies_piecewise nonDescending_is_well_formed

end Aethel.Tests.ModularDescentTests

import Aethel.Math.ComparisonLaws

namespace Aethel.ComparisonLaws

private def allEqual : Comparator Bool := fun _ _ => .eq
private def boolHash (x : Bool) : UInt64 := if x then 1 else 0

example : EqLaw (fun (_ _ : Bool) => true) := by
  constructor <;> simp

example : ¬ HashLaw (fun (_ _ : Bool) => true) boolHash := by
  intro valid
  have mismatch := valid false true rfl
  change (0 : UInt64) = 1 at mismatch
  contradiction

example : selectMin allEqual false true = false := rfl
example : selectMax allEqual false true = true := rfl

end Aethel.ComparisonLaws

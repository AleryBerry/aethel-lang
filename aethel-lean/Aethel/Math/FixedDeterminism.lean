import Aethel.Math.Fixed64Conversions

namespace Aethel.Fixed64

private theorem nearest_le {n a b : Int} {d : Nat} (hd : 0 < d)
    (ha : NearestEven n d a) (hb : NearestEven n d b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  have gap := Int.mul_le_mul_of_nonneg_left (show b + 1 ≤ a by omega) (Int.natCast_nonneg d)
  simp only [NearestEven, Int.mul_add, Int.mul_one] at ha hb gap
  have eq : a = b + 1 := Int.eq_of_mul_eq_mul_left (show (d : Int) ≠ 0 by omega) (by rw [Int.mul_add, Int.mul_one]; omega)
  grind

theorem nearest_unique {n a b : Int} {d : Nat} (hd : 0 < d)
    (ha : NearestEven n d a) (hb : NearestEven n d b) : a = b :=
  Int.le_antisymm (nearest_le hd ha hb) (nearest_le hd hb ha)

private theorem root_le {n a b : Nat} (ha : IsNearestSqrt n a)
    (hb : IsNearestSqrt n b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  have bound := Nat.mul_le_mul (show b + 1 ≤ a by omega) (show b ≤ a - 1 by omega)
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one, IsNearestSqrt] at bound ha hb
  have sq := Nat.mul_le_mul_right a (show 1 ≤ a by omega)
  omega

theorem root_unique {n a b : Nat} (ha : IsNearestSqrt n a)
    (hb : IsNearestSqrt n b) : a = b :=
  Nat.le_antisymm (root_le ha hb) (root_le hb ha)

end Aethel.Fixed64

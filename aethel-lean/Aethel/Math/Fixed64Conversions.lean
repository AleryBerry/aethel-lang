import Aethel.Math.Fixed64

namespace Aethel.Fixed64

/-- The midpoint between roots k and k+1 squares to k²+k+1/4, so
    an integer radicand can never be exactly halfway. -/
def nearestSqrt (n : Nat) : Nat :=
  let k := Nat.sqrt n
  if n - k * k > k then k + 1 else k

/-- Squared half-unit bounds with the fractional quarters removed. -/
def IsNearestSqrt (n r : Nat) : Prop :=
  (r = 0 ∨ r * r < n + r) ∧ n ≤ r * r + r

theorem nearestSqrt_correct (n : Nat) : IsNearestSqrt n (nearestSqrt n) := by
  have upper := Nat.lt_succ_sqrt n
  have lower := Nat.sqrt_le n
  simp only [IsNearestSqrt, nearestSqrt, Nat.succ_mul, Nat.mul_succ] at upper ⊢
  split
  · rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  · omega

def sqrt (x : BitVec 64) : Except Error (BitVec 64) :=
  if x.toInt < 0 then .error .domainError
  else .ok (BitVec.ofNat 64 (nearestSqrt (x.toInt.toNat * scale)))

def fromRatio (n d : Int) : Except Error (BitVec 64) :=
  if d = 0 then .error .divisionByZero
  else pack (roundEven ((if d < 0 then -n else n) * scale) d.natAbs)

def fromInt (n : Int) := pack (n * scale)

def floor (x : BitVec 64) : Int := x.toInt / scale
def ceil (x : BitVec 64) : Int := -((-x.toInt) / scale)
def trunc (x : BitVec 64) : Int := x.toInt.tdiv scale
def round (x : BitVec 64) : Int := roundEven x.toInt scale

theorem nearestSqrt_fits (x : BitVec 64) :
    nearestSqrt (x.toInt.toNat * scale) ≤ 2 ^ 48 := by
  have hx := BitVec.toInt_lt (x := x)
  have h := Nat.sqrt_le (x.toInt.toNat * scale)
  have bound : (x.toInt.toNat * scale).sqrt < 2 ^ 48 := by
    apply Nat.lt_of_not_ge
    intro ge
    have bad := Nat.le_trans (Nat.mul_self_le_mul_self ge) h
    unfold scale at bad
    omega
  simp only [nearestSqrt]
  split <;> omega

theorem sqrt_negative (x : BitVec 64) (h : x.toInt < 0) : sqrt x = .error .domainError :=
  ite_eq_left h

theorem sqrt_correct (x : BitVec 64) (h : 0 ≤ x.toInt) :
    ∃ r : BitVec 64, sqrt x = .ok r ∧ 0 ≤ r.toInt ∧
        IsNearestSqrt (x.toInt.toNat * scale) r.toInt.toNat := by
  refine ⟨BitVec.ofNat 64 (nearestSqrt (x.toInt.toNat * scale)), ite_eq_right (by omega), ?_⟩
  have bound := nearestSqrt_fits x
  rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega), Int.toNat_natCast]
  exact ⟨Int.natCast_nonneg _, nearestSqrt_correct _⟩

theorem round_correct (x : BitVec 64) : NearestEven x.toInt scale (round x) :=
  roundEven_correct _ _ (by decide)

theorem fromInt_ok_iff (n : Int) (z : BitVec 64) :
    fromInt n = .ok z ↔ z.toInt = n * scale := pack_ok_iff _ _

theorem fromRatio_ok_iff (n d : Int) (z : BitVec 64) :
    fromRatio n d = .ok z ↔ d ≠ 0 ∧ z.toInt =
      roundEven ((if d < 0 then -n else n) * scale) d.natAbs := by
  by_cases h : d = 0 <;> simp [fromRatio, h, pack_ok_iff]

end Aethel.Fixed64

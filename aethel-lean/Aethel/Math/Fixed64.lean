import Std

/-! Signed Q32.32 scalar semantics. Intermediates are mathematical integers.
    No bit pattern is reserved for an error. -/
namespace Aethel.Fixed64

inductive Error where
  | overflow | divisionByZero | domainError | invalidNumber
  deriving Repr, DecidableEq, BEq

def scale : Nat := 2 ^ 32
def minRaw : Int := -(2 ^ 63)
def maxRaw : Int := 2 ^ 63 - 1

def pack (n : Int) : Except Error (BitVec 64) :=
  let word := BitVec.ofInt 64 n
  if word.toInt = n then .ok word else .error .overflow

/-- Euclidean division makes the lower candidate the floor even for negative n. -/
def roundEven (n : Int) (d : Nat) : Int :=
  let q := n / d
  let twice := 2 * (n % d)
  if twice > d ∨ (twice = d ∧ q % 2 = 1) then q + 1 else q

def add (x y : BitVec 64) := pack (x.toInt + y.toInt)
def sub (x y : BitVec 64) := pack (x.toInt - y.toInt)
def neg (x : BitVec 64) := pack (-x.toInt)
def abs (x : BitVec 64) := pack x.toInt.natAbs
def mul (x y : BitVec 64) := pack (roundEven (x.toInt * y.toInt) scale)

def div (x y : BitVec 64) : Except Error (BitVec 64) :=
  if y.toInt = 0 then .error .divisionByZero
  else pack (roundEven ((if y.toInt < 0 then -x.toInt else x.toInt) * scale) y.toInt.natAbs)

/-- At most half a step from n/d. The endpoints require an even result. -/
def NearestEven (n : Int) (d : Nat) (z : Int) : Prop :=
  let e := n - (d : Int) * z;
  -(d : Int) ≤ 2 * e ∧ 2 * e ≤ d ∧
    ((2 * e = d ∨ 2 * e = -(d : Int)) → z % 2 = 0)

theorem roundEven_correct (n : Int) (d : Nat) (hd : 0 < d) :
    NearestEven n d (roundEven n d) := by
  have he := Int.emod_add_mul_ediv n d
  have hm := Int.emod_lt_of_pos n (show (0 : Int) < d by omega)
  have hn := Int.emod_nonneg n (show (d : Int) ≠ 0 by omega)
  simp only [NearestEven, roundEven]
  split
  · rw [Int.mul_add, Int.mul_one]
    omega
  · omega

theorem pack_ok_iff (n : Int) (z : BitVec 64) :
    pack n = .ok z ↔ z.toInt = n := by
  grind [pack, BitVec.ofInt_toInt]

theorem pack_overflow_iff (n : Int) :
    pack n = .error .overflow ↔ n < minRaw ∨ maxRaw < n := by
  have hlo := BitVec.le_toInt (BitVec.ofInt 64 n)
  have hhi := BitVec.toInt_lt (x := BitVec.ofInt 64 n)
  have he := BitVec.toInt_ofInt_eq_self (w := 64) (n := n) (by decide)
  grind [pack, minRaw, maxRaw]

theorem add_ok_iff (x y z : BitVec 64) :
    add x y = .ok z ↔ z.toInt = x.toInt + y.toInt := pack_ok_iff _ _

theorem sub_ok_iff (x y z : BitVec 64) :
    sub x y = .ok z ↔ z.toInt = x.toInt - y.toInt := pack_ok_iff _ _

theorem neg_ok_iff (x z : BitVec 64) :
    neg x = .ok z ↔ z.toInt = -x.toInt := pack_ok_iff _ _

theorem abs_ok_iff (x z : BitVec 64) :
    abs x = .ok z ↔ z.toInt = x.toInt.natAbs := pack_ok_iff _ _

theorem mul_ok_iff (x y z : BitVec 64) :
    mul x y = .ok z ↔ z.toInt = roundEven (x.toInt * y.toInt) scale := pack_ok_iff _ _

theorem div_ok_iff (x y z : BitVec 64) :
    div x y = .ok z ↔ y.toInt ≠ 0 ∧ z.toInt =
      roundEven ((if y.toInt < 0 then -x.toInt else x.toInt) * scale) y.toInt.natAbs := by
  by_cases h : y.toInt = 0 <;> simp [div, h, pack_ok_iff]

theorem mul_nearest {x y z : BitVec 64} (h : mul x y = .ok z) :
    NearestEven (x.toInt * y.toInt) scale z.toInt :=
  ((mul_ok_iff x y z).mp h).symm ▸ roundEven_correct _ scale (by decide)

theorem div_nearest {x y z : BitVec 64} (h : div x y = .ok z) :
    NearestEven ((if y.toInt < 0 then -x.toInt else x.toInt) * scale)
      y.toInt.natAbs z.toInt := by
  obtain ⟨hne, hz⟩ := (div_ok_iff x y z).mp h
  exact hz.symm ▸ roundEven_correct _ _ (Int.natAbs_pos.mpr hne)

def saturate (n : Int) : BitVec 64 :=
  BitVec.ofInt 64 (max minRaw (min n maxRaw))

def addSat (x y : BitVec 64) := saturate (x.toInt + y.toInt)
def subSat (x y : BitVec 64) := saturate (x.toInt - y.toInt)
def mulSat (x y : BitVec 64) := saturate (roundEven (x.toInt * y.toInt) scale)

theorem saturate_correct (n : Int) :
    (saturate n).toInt = max minRaw (min n maxRaw) := by
  apply BitVec.toInt_ofInt_eq_self
  all_goals grind [minRaw, maxRaw]

end Aethel.Fixed64

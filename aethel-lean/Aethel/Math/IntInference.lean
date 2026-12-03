import Aethel.Layout.IntegerTypes
import Aethel.Layout.AutomaticLayout
import Init.Data.BitVec.Lemmas

namespace Aethel.IntInference

open Aethel

/-! ## Exact Bit-Width Calculation & Minimality -/

private def bitLengthAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n + 1 => bitLengthAux fuel ((n + 1) / 2) + 1

/-- Exact number of bits required to represent natural number `n` in unsigned binary (`bitLength 0 = 0`). -/
def bitLength (n : Nat) : Nat :=
  bitLengthAux n n

private theorem lt_two_pow_bitLengthAux :
    ∀ fuel n : Nat, n ≤ fuel → n < 2 ^ bitLengthAux fuel n
  | 0, 0, _ => by simp [bitLengthAux]
  | 0, n + 1, h => by omega
  | _ + 1, 0, _ => by simp [bitLengthAux]
  | fuel + 1, n + 1, h => by
    have hDivLe : (n + 1) / 2 ≤ fuel := by omega
    have hSub := lt_two_pow_bitLengthAux fuel ((n + 1) / 2) hDivLe
    simp only [bitLengthAux, Nat.pow_succ]
    omega

theorem lt_two_pow_bitLength (n : Nat) : n < 2 ^ bitLength n :=
  lt_two_pow_bitLengthAux n n (Nat.le_refl n)

private theorem bitLengthAux_le_of_lt_two_pow :
    ∀ w fuel n : Nat, n < 2 ^ w → bitLengthAux fuel n ≤ w
  | _, 0, _, _ => by simp [bitLengthAux]
  | _, _ + 1, 0, _ => by simp [bitLengthAux]
  | 0, _ + 1, n + 1, h => by simp at h
  | w + 1, fuel + 1, n + 1, h => by
    have hDiv : (n + 1) / 2 < 2 ^ w := by
      rw [Nat.pow_succ] at h
      omega
    have ih := bitLengthAux_le_of_lt_two_pow w fuel ((n + 1) / 2) hDiv
    simp only [bitLengthAux]
    omega

theorem bitLength_le_of_lt_two_pow {n w : Nat} (h : n < 2 ^ w) : bitLength n ≤ w :=
  bitLengthAux_le_of_lt_two_pow w n n h

/-- Minimum positive unsigned bit width (`≥ 1`) holding natural number `n`. -/
def minUnsignedBits (n : Nat) : Nat :=
  max 1 (bitLength n)

theorem minUnsignedBits_pos (n : Nat) : 0 < minUnsignedBits n := by
  unfold minUnsignedBits
  omega

theorem lt_two_pow_minUnsignedBits (n : Nat) : n < 2 ^ minUnsignedBits n := by
  have hLe : bitLength n ≤ minUnsignedBits n := Nat.le_max_right 1 _
  have hPow : 2 ^ bitLength n ≤ 2 ^ minUnsignedBits n :=
    Nat.pow_le_pow_right (by decide) hLe
  exact Nat.lt_of_lt_of_le (lt_two_pow_bitLength n) hPow

theorem minUnsignedBits_minimal {n w : Nat} (hw : 0 < w) (hLt : n < 2 ^ w) :
    minUnsignedBits n ≤ w := by
  have hBit : bitLength n ≤ w := bitLength_le_of_lt_two_pow hLt
  unfold minUnsignedBits
  omega

/-- Unsigned magnitude governing two's complement signed bit requirement over `[lo, hi]`. -/
def signedMagnitude (lo hi : Int) : Nat :=
  max (if lo < 0 then (-lo - 1).toNat else 0) (if 0 ≤ hi then hi.toNat else 0)

/-- Minimum signed bit width (`≥ 1`) accommodating every integer in `[lo, hi]`. -/
def minSignedBits (lo hi : Int) : Nat :=
  bitLength (signedMagnitude lo hi) + 1

theorem minSignedBits_pos (lo hi : Int) : 0 < minSignedBits lo hi := by
  unfold minSignedBits
  omega

theorem minSignedBits_fits {lo hi : Int} :
    let w := minSignedBits lo hi;
    -(2 : Int) ^ (w - 1) ≤ lo ∧ hi < (2 : Int) ^ (w - 1) := by
  dsimp only [minSignedBits]
  simp only [Nat.add_sub_cancel]
  have hMag := lt_two_pow_bitLength (signedMagnitude lo hi)
  have hLeftNat : (if lo < 0 then (-lo - 1).toNat else 0) < 2 ^ bitLength (signedMagnitude lo hi) :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hMag
  have hRightNat : (if 0 ≤ hi then hi.toNat else 0) < 2 ^ bitLength (signedMagnitude lo hi) :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hMag
  have hCastPow : ((2 ^ bitLength (signedMagnitude lo hi) : Nat) : Int) =
      (2 : Int) ^ bitLength (signedMagnitude lo hi) := by
    rw [Int.natCast_pow]; rfl
  constructor
  · by_cases hLo : lo < 0
    · simp only [hLo, ↓reduceIte] at hLeftNat
      have hInt : ((-lo - 1).toNat : Int) < (2 : Int) ^ bitLength (signedMagnitude lo hi) := by
        simpa [hCastPow] using Int.ofNat_lt.mpr hLeftNat
      omega
    · have hPowNonneg : (0 : Int) ≤ (2 : Int) ^ bitLength (signedMagnitude lo hi) := by
        rw [← hCastPow]
        exact Int.natCast_nonneg _
      omega
  · by_cases hHi : 0 ≤ hi
    · simp only [hHi, ↓reduceIte] at hRightNat
      have hInt : (hi.toNat : Int) < (2 : Int) ^ bitLength (signedMagnitude lo hi) := by
        simpa [hCastPow] using Int.ofNat_lt.mpr hRightNat
      omega
    · have hPowPos : (0 : Int) < (2 : Int) ^ bitLength (signedMagnitude lo hi) := by
        rw [← hCastPow]
        exact Int.ofNat_lt.mpr (Nat.two_pow_pos _)
      omega

theorem minSignedBits_minimal {lo hi : Int} {w : Nat} (hw : 0 < w)
    (hLow : -(2 : Int) ^ (w - 1) ≤ lo) (hHigh : hi < (2 : Int) ^ (w - 1)) :
    minSignedBits lo hi ≤ w := by
  have hPowPosNat : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
  have hCastPow : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by
    rw [Int.natCast_pow]; rfl
  have hLeft : (if lo < 0 then (-lo - 1).toNat else 0) < 2 ^ (w - 1) := by
    by_cases hLo : lo < 0
    · simp only [hLo, ↓reduceIte]
      apply Int.ofNat_lt.mp
      rw [hCastPow]
      omega
    · simp only [hLo, ↓reduceIte]
      exact hPowPosNat
  have hRight : (if 0 ≤ hi then hi.toNat else 0) < 2 ^ (w - 1) := by
    by_cases hHi : 0 ≤ hi
    · simp only [hHi, ↓reduceIte]
      apply Int.ofNat_lt.mp
      rw [hCastPow]
      omega
    · simp only [hHi, ↓reduceIte]
      exact hPowPosNat
  have hMag : signedMagnitude lo hi < 2 ^ (w - 1) := by
    unfold signedMagnitude
    omega
  have hBit : bitLength (signedMagnitude lo hi) ≤ w - 1 :=
    bitLength_le_of_lt_two_pow hMag
  unfold minSignedBits
  omega

/-! ## Closed Integer Ranges & Universal Bit-Optimal Type Synthesis -/

/-- Non-empty closed mathematical integer interval `[lo, hi]`. -/
structure IntRange where
  lo : Int
  hi : Int
  valid : lo ≤ hi
  deriving Repr, DecidableEq

def IntRange.Contains (r : IntRange) (x : Int) : Prop :=
  r.lo ≤ x ∧ x ≤ r.hi

theorem IntRange.lo_mem (r : IntRange) : r.Contains r.lo :=
  ⟨Int.le_refl _, r.valid⟩

theorem IntRange.hi_mem (r : IntRange) : r.Contains r.hi :=
  ⟨r.valid, Int.le_refl _⟩

def IntRange.minValue (ty : IntegerType) : Int :=
  match ty with
  | .unsigned _ => 0
  | .signed w => -(2 : Int) ^ (w.bits - 1)

def IntRange.maxValue (ty : IntegerType) : Int :=
  match ty with
  | .unsigned w => (2 : Int) ^ w.bits - 1
  | .signed w => (2 : Int) ^ (w.bits - 1) - 1

theorem IntRange.minValue_le_maxValue (ty : IntegerType) :
    IntRange.minValue ty ≤ IntRange.maxValue ty := by
  cases ty with
  | unsigned w =>
    have hPow : (1 : Int) ≤ (2 : Int) ^ w.bits := by
      have hNat : 1 ≤ 2 ^ w.bits := Nat.two_pow_pos w.bits
      have hCast := Int.ofNat_le.mpr hNat
      simpa [Int.natCast_pow] using hCast
    dsimp only [minValue, maxValue]
    omega
  | signed w =>
    have hPow : (1 : Int) ≤ (2 : Int) ^ (w.bits - 1) := by
      have hNat : 1 ≤ 2 ^ (w.bits - 1) := Nat.two_pow_pos (w.bits - 1)
      have hCast := Int.ofNat_le.mpr hNat
      simpa [Int.natCast_pow] using hCast
    dsimp only [minValue, maxValue]
    omega

/-- Exact mathematical value range of any `IntegerType` (`u1..u65535`, `i1..i65535`). -/
def IntRange.ofType (ty : IntegerType) : IntRange :=
  ⟨IntRange.minValue ty, IntRange.maxValue ty, IntRange.minValue_le_maxValue ty⟩

theorem IntRange.ofType_contains_iff (ty : IntegerType) (x : Int) :
    (IntRange.ofType ty).Contains x ↔ ty.Fits x := by
  cases ty with
  | unsigned w =>
    simp only [IntRange.ofType, IntRange.Contains, IntRange.minValue, IntRange.maxValue,
      IntegerType.Fits]
    omega
  | signed w =>
    simp only [IntRange.ofType, IntRange.Contains, IntRange.minValue, IntRange.maxValue,
      IntegerType.Fits]
    omega

def IntRange.fitsType (r : IntRange) (ty : IntegerType) : Bool :=
  decide (ty.Fits r.lo ∧ ty.Fits r.hi)

theorem IntRange.fitsType_sound {r : IntRange} {ty : IntegerType}
    (h : r.fitsType ty = true) : ∀ x, r.Contains x → ty.Fits x := by
  have ⟨hLo, hHi⟩ := of_decide_eq_true h
  intro x hx
  have hLower : IntRange.minValue ty ≤ r.lo := ((ofType_contains_iff ty r.lo).mpr hLo).1
  have hUpper : r.hi ≤ IntRange.maxValue ty := ((ofType_contains_iff ty r.hi).mpr hHi).2
  apply (ofType_contains_iff ty x).mp
  exact ⟨Int.le_trans hLower hx.1, Int.le_trans hx.2 hUpper⟩

theorem IntRange.fitsType_iff (r : IntRange) (ty : IntegerType) :
    r.fitsType ty = true ↔ (∀ x, r.Contains x → ty.Fits x) := by
  constructor
  · exact r.fitsType_sound
  · intro hAll
    unfold fitsType
    exact decide_eq_true ⟨hAll r.lo r.lo_mem, hAll r.hi r.hi_mem⟩

/-- Synthesize the minimum-bit-width `IntegerType` capable of storing every integer in `r`. -/
def inferIntegerType (r : IntRange) : Option IntegerType :=
  if 0 ≤ r.lo then
    (IntegerWidth.ofNat? (minUnsignedBits r.hi.toNat)).map .unsigned
  else
    (IntegerWidth.ofNat? (minSignedBits r.lo r.hi)).map .signed

theorem inferIntegerType_fits {r : IntRange} {ty : IntegerType}
    (h : inferIntegerType r = some ty) : ∀ x, r.Contains x → ty.Fits x := by
  unfold inferIntegerType at h
  split at h
  · rename_i hNonneg
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨w, hOf, rfl⟩ := h
    have hwBits : w.bits = minUnsignedBits r.hi.toNat :=
      IntegerWidth.ofNat?_some_iff.mp hOf
    have hHiLt : r.hi < (2 : Int) ^ w.bits := by
      have hNat := lt_two_pow_minUnsignedBits r.hi.toNat
      have hInt := Int.ofNat_lt.mpr hNat
      rw [← hwBits] at hInt
      have hHiNonneg : 0 ≤ r.hi := Int.le_trans hNonneg r.valid
      have hToNat : (r.hi.toNat : Int) = r.hi := Int.toNat_of_nonneg hHiNonneg
      have hPow : ((2 ^ w.bits : Nat) : Int) = (2 : Int) ^ w.bits := by
        rw [Int.natCast_pow]; rfl
      rw [hToNat, hPow] at hInt
      exact hInt
    intro x hx
    simp only [IntegerType.Fits]
    exact ⟨Int.le_trans hNonneg hx.1, Int.lt_of_le_of_lt hx.2 hHiLt⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨w, hOf, rfl⟩ := h
    have hwBits : w.bits = minSignedBits r.lo r.hi :=
      IntegerWidth.ofNat?_some_iff.mp hOf
    have ⟨hLow, hHigh⟩ := minSignedBits_fits (lo := r.lo) (hi := r.hi)
    rw [← hwBits] at hLow hHigh
    intro x hx
    simp only [IntegerType.Fits]
    exact ⟨Int.le_trans hLow hx.1, Int.lt_of_le_of_lt hx.2 hHigh⟩

/-- Optimality theorem: any inferred `IntegerType` uses at most as many bits as *any*
other `IntegerType` (signed or unsigned) that covers the same interval `r`. -/
theorem inferIntegerType_minimal {r : IntRange} {ty : IntegerType}
    (h : inferIntegerType r = some ty) (other : IntegerType)
    (hOther : ∀ x, r.Contains x → other.Fits x) :
    ty.bits ≤ other.bits := by
  unfold inferIntegerType at h
  split at h
  · rename_i hNonneg
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨w, hOf, rfl⟩ := h
    have hwBits : w.bits = minUnsignedBits r.hi.toNat :=
      IntegerWidth.ofNat?_some_iff.mp hOf
    change w.bits ≤ other.bits
    rw [hwBits]
    have hHiFits := hOther r.hi r.hi_mem
    cases other with
    | unsigned w2 =>
      simp only [IntegerType.Fits] at hHiFits
      have hCast : (r.hi.toNat : Int) = r.hi := Int.toNat_of_nonneg (Int.le_trans hNonneg r.valid)
      have hPow : ((2 ^ w2.bits : Nat) : Int) = (2 : Int) ^ w2.bits := by
        rw [Int.natCast_pow]; rfl
      have hNat : r.hi.toNat < 2 ^ w2.bits :=
        Int.ofNat_lt.mp (by rw [hCast, hPow]; exact hHiFits.2)
      exact minUnsignedBits_minimal w2.pos hNat
    | signed w2 =>
      simp only [IntegerType.Fits] at hHiFits
      have hCast : (r.hi.toNat : Int) = r.hi := Int.toNat_of_nonneg (Int.le_trans hNonneg r.valid)
      have hPow : ((2 ^ (w2.bits - 1) : Nat) : Int) = (2 : Int) ^ (w2.bits - 1) := by
        rw [Int.natCast_pow]; rfl
      have hNat : r.hi.toNat < 2 ^ (w2.bits - 1) :=
        Int.ofNat_lt.mp (by rw [hCast, hPow]; exact hHiFits.2)
      have hBit : bitLength r.hi.toNat ≤ w2.bits - 1 := bitLength_le_of_lt_two_pow hNat
      have hPos : 0 < w2.bits := w2.pos
      dsimp only [minUnsignedBits, IntegerType.bits, IntegerType.width]
      omega
  · rename_i hNotNonneg
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨w, hOf, rfl⟩ := h
    have hwBits : w.bits = minSignedBits r.lo r.hi :=
      IntegerWidth.ofNat?_some_iff.mp hOf
    change w.bits ≤ other.bits
    rw [hwBits]
    have hLoFits := hOther r.lo r.lo_mem
    have hHiFits := hOther r.hi r.hi_mem
    cases other with
    | unsigned w2 =>
      simp only [IntegerType.Fits] at hLoFits
      exact False.elim (hNotNonneg hLoFits.1)
    | signed w2 =>
      simp only [IntegerType.Fits] at hLoFits hHiFits
      exact minSignedBits_minimal w2.pos hLoFits.1 hHiFits.2

/-! ## Interval Arithmetic & Branch Narrowing -/

def IntRange.singleton (c : Int) : IntRange :=
  ⟨c, c, Int.le_refl c⟩

theorem IntRange.singleton_sound (c : Int) : (IntRange.singleton c).Contains c :=
  ⟨Int.le_refl c, Int.le_refl c⟩

def IntRange.add (a b : IntRange) : IntRange :=
  ⟨a.lo + b.lo, a.hi + b.hi, Int.add_le_add a.valid b.valid⟩

theorem IntRange.add_sound {a b : IntRange} {x y : Int}
    (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x + y) :=
  ⟨Int.add_le_add hx.1 hy.1, Int.add_le_add hx.2 hy.2⟩

def IntRange.neg (a : IntRange) : IntRange :=
  ⟨-a.hi, -a.lo, Int.neg_le_neg a.valid⟩

theorem IntRange.neg_sound {a : IntRange} {x : Int}
    (hx : a.Contains x) : a.neg.Contains (-x) :=
  ⟨Int.neg_le_neg hx.2, Int.neg_le_neg hx.1⟩

def IntRange.sub (a b : IntRange) : IntRange :=
  ⟨a.lo - b.hi, a.hi - b.lo, by have := a.valid; have := b.valid; omega⟩

theorem IntRange.sub_sound {a b : IntRange} {x y : Int}
    (hx : a.Contains x) (hy : b.Contains y) : (a.sub b).Contains (x - y) := by
  simp only [Contains, sub]
  exact ⟨by have := hx.1; have := hy.2; omega, by have := hx.2; have := hy.1; omega⟩

private def min4 (a b c d : Int) : Int :=
  min (min a b) (min c d)

private def max4 (a b c d : Int) : Int :=
  max (max a b) (max c d)

private theorem min4_le_max4 (a b c d : Int) : min4 a b c d ≤ max4 a b c d := by
  unfold min4 max4
  omega

private theorem mul_endpoint_bounds {x y lo hi : Int} (hy : lo ≤ y ∧ y ≤ hi) :
    min (x * lo) (x * hi) ≤ x * y ∧ x * y ≤ max (x * lo) (x * hi) := by
  by_cases hx : 0 ≤ x
  · have hL := Int.mul_le_mul_of_nonneg_left hy.1 hx
    have hR := Int.mul_le_mul_of_nonneg_left hy.2 hx
    omega
  · have hxNeg : x ≤ 0 := by omega
    have hL := Int.mul_le_mul_of_nonpos_left hxNeg hy.2
    have hR := Int.mul_le_mul_of_nonpos_left hxNeg hy.1
    omega

private theorem endpoint_mul_bounds {x lo hi y : Int} (hx : lo ≤ x ∧ x ≤ hi) :
    min (lo * y) (hi * y) ≤ x * y ∧ x * y ≤ max (lo * y) (hi * y) := by
  by_cases hy : 0 ≤ y
  · have hL := Int.mul_le_mul_of_nonneg_right hx.1 hy
    have hR := Int.mul_le_mul_of_nonneg_right hx.2 hy
    omega
  · have hyNeg : y ≤ 0 := by omega
    have hL := Int.mul_le_mul_of_nonpos_right hx.2 hyNeg
    have hR := Int.mul_le_mul_of_nonpos_right hx.1 hyNeg
    omega

def IntRange.mul (a b : IntRange) : IntRange :=
  ⟨ min4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)
  , max4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)
  , min4_le_max4 _ _ _ _ ⟩

theorem IntRange.mul_sound {a b : IntRange} {x y : Int}
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x * y) := by
  have h1 := mul_endpoint_bounds (x := x) hy
  have hLo := endpoint_mul_bounds (y := b.lo) hx
  have hHi := endpoint_mul_bounds (y := b.hi) hx
  simp only [Contains, mul, min4, max4]
  constructor <;> omega

def IntRange.join (a b : IntRange) : IntRange :=
  ⟨min a.lo b.lo, max a.hi b.hi, by have := a.valid; have := b.valid; omega⟩

theorem IntRange.join_left {a b : IntRange} {x : Int}
    (hx : a.Contains x) : (a.join b).Contains x := by
  simp only [Contains, join]
  exact ⟨by have := hx.1; omega, by have := hx.2; omega⟩

theorem IntRange.join_right {a b : IntRange} {x : Int}
    (hx : b.Contains x) : (a.join b).Contains x := by
  simp only [Contains, join]
  exact ⟨by have := hx.1; omega, by have := hx.2; omega⟩

def IntRange.narrowUpper? (r : IntRange) (bound : Int) : Option IntRange :=
  if h : r.lo ≤ min r.hi bound then some ⟨r.lo, min r.hi bound, h⟩ else none

theorem IntRange.narrowUpper_sound {r narrowed : IntRange} {bound x : Int}
    (hNarrow : r.narrowUpper? bound = some narrowed)
    (hx : r.Contains x) (hLe : x ≤ bound) : narrowed.Contains x := by
  unfold narrowUpper? at hNarrow
  split at hNarrow
  · simp only [Option.some.injEq] at hNarrow
    subst hNarrow
    simp only [Contains]
    exact ⟨hx.1, by have := hx.2; omega⟩
  · contradiction

def IntRange.narrowLower? (r : IntRange) (bound : Int) : Option IntRange :=
  if h : max r.lo bound ≤ r.hi then some ⟨max r.lo bound, r.hi, h⟩ else none

theorem IntRange.narrowLower_sound {r narrowed : IntRange} {bound x : Int}
    (hNarrow : r.narrowLower? bound = some narrowed)
    (hx : r.Contains x) (hGe : bound ≤ x) : narrowed.Contains x := by
  unfold narrowLower? at hNarrow
  split at hNarrow
  · simp only [Option.some.injEq] at hNarrow
    subst hNarrow
    simp only [Contains]
    exact ⟨by have := hx.1; omega, hx.2⟩
  · contradiction

/-! ### Division, Remainder, and Shift Interval Bounds -/

def IntRange.excludesZero (b : IntRange) : Bool :=
  decide (b.hi < 0 ∨ 0 < b.lo)

theorem IntRange.excludesZero_sound {b : IntRange} (hEx : b.excludesZero = true)
    {y : Int} (hy : b.Contains y) : y ≠ 0 := by
  simp only [excludesZero, decide_eq_true_eq] at hEx
  have := hy.1
  have := hy.2
  omega

private theorem tdiv_antitone_pos_nonneg {x y₁ y₂ : Int}
    (hx : 0 ≤ x) (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) :
    x.tdiv y₂ ≤ x.tdiv y₁ := by
  have hy₂ : 0 < y₂ := by omega
  rw [Int.tdiv_eq_ediv_of_nonneg hx, Int.tdiv_eq_ediv_of_nonneg hx]
  have hNat : x.toNat / y₂.toNat ≤ x.toNat / y₁.toNat :=
    Nat.div_le_div_left (Int.toNat_le.mpr (by omega)) (by omega)
  have hxEq : (x.toNat : Int) = x := Int.toNat_of_nonneg hx
  have hy₁Eq : (y₁.toNat : Int) = y₁ := Int.toNat_of_nonneg (by omega)
  have hy₂Eq : (y₂.toNat : Int) = y₂ := Int.toNat_of_nonneg (by omega)
  have hInt : ((x.toNat / y₂.toNat : Nat) : Int) ≤ ((x.toNat / y₁.toNat : Nat) : Int) := by
    exact_mod_cast hNat
  rwa [Int.natCast_ediv, Int.natCast_ediv, hxEq, hy₁Eq, hy₂Eq] at hInt

private theorem tdiv_mono_pos_nonpos {x y₁ y₂ : Int}
    (hx : x ≤ 0) (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) :
    x.tdiv y₁ ≤ x.tdiv y₂ := by
  have hNeg : 0 ≤ -x := by omega
  have h := tdiv_antitone_pos_nonneg hNeg hy₁ hy
  rw [Int.neg_tdiv, Int.neg_tdiv] at h
  omega

private theorem tdiv_bounds_pos_denom {x y loX hiX loY hiY : Int}
    (hx : loX ≤ x ∧ x ≤ hiX) (hy : loY ≤ y ∧ y ≤ hiY) (hLoY : 0 < loY) :
    min4 (loX.tdiv loY) (loX.tdiv hiY) (hiX.tdiv loY) (hiX.tdiv hiY) ≤ x.tdiv y ∧
    x.tdiv y ≤ max4 (loX.tdiv loY) (loX.tdiv hiY) (hiX.tdiv loY) (hiX.tdiv hiY) := by
  have hyPos : 0 < y := by omega
  have h1 : loX.tdiv y ≤ x.tdiv y := Int.tdiv_le_tdiv hyPos hx.1
  have h2 : x.tdiv y ≤ hiX.tdiv y := Int.tdiv_le_tdiv hyPos hx.2
  have hLoBound : min (loX.tdiv loY) (loX.tdiv hiY) ≤ loX.tdiv y := by
    by_cases hSign : 0 ≤ loX
    · have := tdiv_antitone_pos_nonneg hSign hyPos hy.2
      exact Int.le_trans (Int.min_le_right _ _) this
    · have := tdiv_mono_pos_nonpos (by omega : loX ≤ 0) hLoY hy.1
      exact Int.le_trans (Int.min_le_left _ _) this
  have hHiBound : hiX.tdiv y ≤ max (hiX.tdiv loY) (hiX.tdiv hiY) := by
    by_cases hSign : 0 ≤ hiX
    · have := tdiv_antitone_pos_nonneg hSign hLoY hy.1
      exact Int.le_trans this (Int.le_max_left _ _)
    · have := tdiv_mono_pos_nonpos (by omega : hiX ≤ 0) hyPos hy.2
      exact Int.le_trans this (Int.le_max_right _ _)
  simp only [min4, max4]
  constructor <;> omega

def IntRange.tdiv? (a b : IntRange) : Option IntRange :=
  if b.excludesZero then
    let c1 := a.lo.tdiv b.lo
    let c2 := a.lo.tdiv b.hi
    let c3 := a.hi.tdiv b.lo
    let c4 := a.hi.tdiv b.hi
    some ⟨min4 c1 c2 c3 c4, max4 c1 c2 c3 c4, min4_le_max4 _ _ _ _⟩
  else
    none

theorem IntRange.tdiv?_sound {a b r : IntRange} {x y : Int}
    (hDiv : a.tdiv? b = some r) (hx : a.Contains x) (hy : b.Contains y) :
    y ≠ 0 ∧ r.Contains (x.tdiv y) := by
  unfold tdiv? at hDiv
  cases hEx : b.excludesZero with
  | false => simp [hEx] at hDiv
  | true =>
    simp only [hEx, ↓reduceIte, Option.some.injEq] at hDiv
    subst hDiv
    refine ⟨excludesZero_sound hEx hy, ?_⟩
    simp only [excludesZero, decide_eq_true_eq] at hEx
    rcases hEx with hNeg | hPos
    · have hyl := hy.1
      have hyh := hy.2
      have hNegY : -b.hi ≤ -y ∧ -y ≤ -b.lo := ⟨by omega, by omega⟩
      have hNegHiPos : 0 < -b.hi := by omega
      have hb := tdiv_bounds_pos_denom hx hNegY hNegHiPos
      simp only [Int.tdiv_neg, Contains, min4, max4] at hb ⊢
      constructor <;> omega
    · exact tdiv_bounds_pos_denom hx hy hPos

def IntRange.tmod? (a b : IntRange) : Option IntRange :=
  if h : b.excludesZero then
    let m : Int := (max b.lo.natAbs b.hi.natAbs : Nat)
    let lo : Int := if 0 ≤ a.lo then 0 else max a.lo (-(m - 1))
    let hi : Int := if a.hi ≤ 0 then 0 else min a.hi (m - 1)
    some ⟨lo, hi, by
      have hmPos : 1 ≤ max b.lo.natAbs b.hi.natAbs := by
        simp only [excludesZero, decide_eq_true_eq] at h
        have : 1 ≤ b.lo.natAbs ∨ 1 ≤ b.hi.natAbs := by omega
        omega
      have hm : (1 : Int) ≤ m := Int.ofNat_le.mpr hmPos
      have ha : a.lo ≤ a.hi := a.valid
      dsimp only [lo, hi]
      split <;> split <;> omega⟩
  else
    none

theorem IntRange.tmod?_sound {a b r : IntRange} {x y : Int}
    (hMod : a.tmod? b = some r) (hx : a.Contains x) (hy : b.Contains y) :
    y ≠ 0 ∧ r.Contains (x.tmod y) := by
  unfold tmod? at hMod
  split at hMod
  · next hEx =>
    simp only [Option.some.injEq] at hMod
    subst hMod
    have hyNe : y ≠ 0 := excludesZero_sound hEx hy
    refine ⟨hyNe, ?_⟩
    have hyNatPos : 0 < y.natAbs := Int.natAbs_pos.mpr hyNe
    have hYleMax : y.natAbs ≤ max b.lo.natAbs b.hi.natAbs := by
      have h1 : y.natAbs ≤ b.lo.natAbs ∨ y.natAbs ≤ b.hi.natAbs := by
        have := hy.1; have := hy.2; omega
      rcases h1 with h1 | h1
      · exact Nat.le_trans h1 (Nat.le_max_left _ _)
      · exact Nat.le_trans h1 (Nat.le_max_right _ _)
    have hAbsModLt : (x.tmod y).natAbs < max b.lo.natAbs b.hi.natAbs := by
      rw [Int.natAbs_tmod]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt x.natAbs hyNatPos) hYleMax
    have hAbsModLeX : (x.tmod y).natAbs ≤ x.natAbs := by
      rw [Int.natAbs_tmod]
      exact Nat.mod_le x.natAbs y.natAbs
    have hmBound : (x.tmod y).natAbs ≤ max b.lo.natAbs b.hi.natAbs - 1 := by omega
    have hmBoundInt : ((x.tmod y).natAbs : Int) ≤ ((max b.lo.natAbs b.hi.natAbs : Nat) : Int) - 1 := by
      omega
    have hSignNonneg : 0 ≤ x → 0 ≤ x.tmod y ∧ x.tmod y ≤ x := fun hx0 => by
      have h1 : 0 ≤ x.tmod y := Int.tmod_nonneg y hx0
      have h2 : (x.tmod y).natAbs ≤ x.natAbs := hAbsModLeX
      omega
    have hSignNonpos : x ≤ 0 → x ≤ x.tmod y ∧ x.tmod y ≤ 0 := fun hx0 => by
      have hNegX : 0 ≤ -x := by omega
      have h1 : 0 ≤ (-x).tmod y := Int.tmod_nonneg y hNegX
      rw [Int.neg_tmod] at h1
      have h2 : (x.tmod y).natAbs ≤ x.natAbs := hAbsModLeX
      omega
    have hax1 := hx.1
    have hax2 := hx.2
    simp only [Contains]
    constructor
    · split
      · next ha0 => exact (hSignNonneg (by omega)).1
      · by_cases hx0 : 0 ≤ x
        · have := (hSignNonneg hx0).1; omega
        · have := (hSignNonpos (by omega)).1; omega
    · split
      · next ha0 => exact (hSignNonpos (by omega)).2
      · by_cases hx0 : x ≤ 0
        · have := (hSignNonpos hx0).2; omega
        · have := (hSignNonneg (by omega)).2; omega
  · simp at hMod

private theorem two_pow_le_two_pow {m n : Nat} (h : m ≤ n) :
    (2 : Int) ^ m ≤ (2 : Int) ^ n := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h

def IntRange.shl? (a b : IntRange) : Option IntRange :=
  if 0 ≤ b.lo ∧ b.hi < maxIntegerBits then
    let powLo : Int := (2 : Int) ^ b.lo.toNat
    let powHi : Int := (2 : Int) ^ b.hi.toNat
    let factors : IntRange := ⟨powLo, powHi,
      two_pow_le_two_pow (Int.toNat_le_toNat b.valid)⟩
    some (a.mul factors)
  else
    none

theorem IntRange.shl?_sound {a b r : IntRange} {x y : Int}
    (hShl : a.shl? b = some r) (hx : a.Contains x) (hy : b.Contains y) :
    0 ≤ y ∧ y < maxIntegerBits ∧ r.Contains (x <<< y.toNat) := by
  unfold shl? at hShl
  split at hShl
  · next hB =>
    simp only [Option.some.injEq] at hShl
    subst hShl
    have hy0 : 0 ≤ y := by have := hy.1; omega
    have hyMax : y < maxIntegerBits := by have := hy.2; omega
    refine ⟨hy0, hyMax, ?_⟩
    rw [Int.shiftLeft_eq]
    have hPow : (⟨(2 : Int) ^ b.lo.toNat, (2 : Int) ^ b.hi.toNat,
        two_pow_le_two_pow (Int.toNat_le_toNat b.valid)⟩ : IntRange).Contains
        ((2 : Int) ^ y.toNat) := by
      simp only [Contains]
      exact ⟨two_pow_le_two_pow (Int.toNat_le_toNat hy.1),
        two_pow_le_two_pow (Int.toNat_le_toNat hy.2)⟩
    exact a.mul_sound hx hPow
  · simp at hShl

private theorem shiftRight_step_nonneg {x : Int} (hx : 0 ≤ x) (n : Nat) :
    x >>> (n + 1) ≤ x >>> n := by
  rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
  have hp : (0 : Int) < ((2 ^ n : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  have hNonneg : 0 ≤ x / ((2 ^ n : Nat) : Int) := Int.ediv_nonneg hx (by omega)
  have hPowSucc : ((2 ^ (n + 1) : Nat) : Int) = ((2 ^ n : Nat) : Int) * 2 := by
    push_cast [Nat.pow_succ]
    rfl
  rw [hPowSucc, ← Int.ediv_ediv_of_nonneg (by omega)]
  exact Int.ediv_le_self 2 hNonneg

private theorem shiftRight_antitone_nonneg {x : Int} (hx : 0 ≤ x) :
    ∀ {n₁ n₂ : Nat}, n₁ ≤ n₂ → x >>> n₂ ≤ x >>> n₁ := by
  intro n₁ n₂ hLe
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hLe
  induction k with
  | zero => simp
  | succ k ih =>
    exact Int.le_trans (shiftRight_step_nonneg hx (n₁ + k)) (ih (Nat.le_add_right n₁ k))

private theorem shiftRight_step_nonpos {x : Int} (hx : x ≤ 0) (n : Nat) :
    x >>> n ≤ x >>> (n + 1) := by
  rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
  have hp : (0 : Int) < ((2 ^ n : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  have hNonpos : x / ((2 ^ n : Nat) : Int) ≤ 0 := by
    by_cases hGt : 0 < x / ((2 ^ n : Nat) : Int)
    · exfalso
      have hMul : 1 * ((2 ^ n : Nat) : Int) ≤ x :=
        (Int.le_ediv_iff_mul_le hp).mp hGt
      omega
    · omega
  have hPowSucc : ((2 ^ (n + 1) : Nat) : Int) = ((2 ^ n : Nat) : Int) * 2 := by
    push_cast [Nat.pow_succ]
    rfl
  rw [hPowSucc, ← Int.ediv_ediv_of_nonneg (by omega)]
  have hStep : x / ((2 ^ n : Nat) : Int) ≤ (x / ((2 ^ n : Nat) : Int)) >>> 1 :=
    Int.le_shiftRight_of_nonpos hNonpos
  rwa [Int.shiftRight_eq_div_pow] at hStep

private theorem shiftRight_mono_nonpos {x : Int} (hx : x ≤ 0) :
    ∀ {n₁ n₂ : Nat}, n₁ ≤ n₂ → x >>> n₁ ≤ x >>> n₂ := by
  intro n₁ n₂ hLe
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hLe
  induction k with
  | zero => simp
  | succ k ih =>
    exact Int.le_trans (ih (Nat.le_add_right n₁ k)) (shiftRight_step_nonpos hx (n₁ + k))

private theorem shiftRight_mono_left {x₁ x₂ : Int} (hx : x₁ ≤ x₂) (n : Nat) :
    x₁ >>> n ≤ x₂ >>> n := by
  rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
  have hp : (0 : Int) < ((2 ^ n : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  exact Int.ediv_le_ediv hp hx

def IntRange.shr? (a b : IntRange) : Option IntRange :=
  if 0 ≤ b.lo ∧ b.hi < maxIntegerBits then
    let c1 := a.lo >>> b.lo.toNat
    let c2 := a.lo >>> b.hi.toNat
    let c3 := a.hi >>> b.lo.toNat
    let c4 := a.hi >>> b.hi.toNat
    some ⟨min4 c1 c2 c3 c4, max4 c1 c2 c3 c4, min4_le_max4 _ _ _ _⟩
  else
    none

theorem IntRange.shr?_sound {a b r : IntRange} {x y : Int}
    (hShr : a.shr? b = some r) (hx : a.Contains x) (hy : b.Contains y) :
    0 ≤ y ∧ y < maxIntegerBits ∧ r.Contains (x >>> y.toNat) := by
  unfold shr? at hShr
  split at hShr
  · next hB =>
    simp only [Option.some.injEq] at hShr
    subst hShr
    have hy0 : 0 ≤ y := by have := hy.1; omega
    have hyMax : y < maxIntegerBits := by have := hy.2; omega
    refine ⟨hy0, hyMax, ?_⟩
    have hYlo : b.lo.toNat ≤ y.toNat := Int.toNat_le_toNat hy.1
    have hYhi : y.toNat ≤ b.hi.toNat := Int.toNat_le_toNat hy.2
    have h1 : a.lo >>> y.toNat ≤ x >>> y.toNat := shiftRight_mono_left hx.1 y.toNat
    have h2 : x >>> y.toNat ≤ a.hi >>> y.toNat := shiftRight_mono_left hx.2 y.toNat
    have hLoBound : min (a.lo >>> b.lo.toNat) (a.lo >>> b.hi.toNat) ≤ a.lo >>> y.toNat := by
      by_cases hSign : 0 ≤ a.lo
      · exact Int.le_trans (Int.min_le_right _ _) (shiftRight_antitone_nonneg hSign hYhi)
      · exact Int.le_trans (Int.min_le_left _ _) (shiftRight_mono_nonpos (by omega) hYlo)
    have hHiBound : a.hi >>> y.toNat ≤ max (a.hi >>> b.lo.toNat) (a.hi >>> b.hi.toNat) := by
      by_cases hSign : 0 ≤ a.hi
      · exact Int.le_trans (shiftRight_antitone_nonneg hSign hYlo) (Int.le_max_left _ _)
      · exact Int.le_trans (shiftRight_mono_nonpos (by omega) hYhi) (Int.le_max_right _ _)
    simp only [Contains, min4, max4]
    constructor <;> omega
  · simp at hShr

/-! ## Total Saturating, Explicit Wrapping & Fallible Checked Arithmetic -/

/-- Clamp any mathematical integer to the exact bounds of `ty` (semantics for `+|`, `-|`, `*|` casts). -/
def clampToType (ty : IntegerType) (x : Int) : Int :=
  max (IntRange.minValue ty) (min (IntRange.maxValue ty) x)

theorem clampToType_fits (ty : IntegerType) (x : Int) :
    ty.Fits (clampToType ty x) := by
  have hMinMax := IntRange.minValue_le_maxValue ty
  apply (IntRange.ofType_contains_iff ty _).mp
  simp only [clampToType, IntRange.ofType, IntRange.Contains]
  constructor <;> omega

theorem clampToType_id_of_fits {ty : IntegerType} {x : Int} (h : ty.Fits x) :
    clampToType ty x = x := by
  have hx := (IntRange.ofType_contains_iff ty x).mpr h
  simp only [IntRange.ofType, IntRange.Contains] at hx
  simp only [clampToType]
  omega

/-- Wrap any mathematical integer modulo `2^bits` into `ty`'s range (semantics for `+%`, `-%`, `*%`). -/
def wrapToType (ty : IntegerType) (x : Int) : Int :=
  match ty with
  | .unsigned w => x % (2 : Int) ^ w.bits
  | .signed w => x.bmod (2 ^ w.bits)

theorem wrapToType_fits (ty : IntegerType) (x : Int) :
    ty.Fits (wrapToType ty x) := by
  cases ty with
  | unsigned w =>
    have hPowPos : (0 : Int) < (2 : Int) ^ w.bits := by
      have hNat := Nat.two_pow_pos w.bits
      have hCast := Int.ofNat_lt.mpr hNat
      simpa [Int.natCast_pow] using hCast
    exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hPowPos), Int.emod_lt_of_pos _ hPowPos⟩
  | signed w =>
    unfold wrapToType IntegerType.Fits
    have hwEq : w.bits = (w.bits - 1) + 1 := (Nat.sub_add_cancel w.pos).symm
    have hModNatPos : 0 < 2 ^ w.bits := Nat.two_pow_pos w.bits
    have hModEq : 2 ^ w.bits = 2 * 2 ^ (w.bits - 1) := by
      calc
        2 ^ w.bits = 2 ^ ((w.bits - 1) + 1) := by rw [← hwEq]
        _ = 2 ^ (w.bits - 1) * 2 := Nat.pow_succ _ _
        _ = 2 * 2 ^ (w.bits - 1) := Nat.mul_comm _ _
    have hModCast : ((2 ^ w.bits : Nat) : Int) = 2 * ((2 ^ (w.bits - 1) : Nat) : Int) := by
      rw [hModEq, Int.natCast_mul]; rfl
    have hNatCast : ((2 ^ (w.bits - 1) : Nat) : Int) = (2 : Int) ^ (w.bits - 1) := by
      rw [Int.natCast_pow]; rfl
    have hLow := Int.le_bmod hModNatPos (x := x)
    have hHigh := Int.bmod_lt hModNatPos (x := x)
    dsimp only [wrapToType, IntegerType.Fits]
    omega

/-- Checked runtime arithmetic returning `Option Int` (`none` iff result overflows `ty`). -/
def checkedValue (ty : IntegerType) (x : Int) : Option Int :=
  if ty.Fits x then some x else none

def checkedAdd (ty : IntegerType) (a b : Int) : Option Int := checkedValue ty (a + b)
def checkedSub (ty : IntegerType) (a b : Int) : Option Int := checkedValue ty (a - b)
def checkedMul (ty : IntegerType) (a b : Int) : Option Int := checkedValue ty (a * b)

theorem checkedAdd_sound (ty : IntegerType) (a b : Int) :
    (∀ res, checkedAdd ty a b = some res → ty.Fits res ∧ res = a + b) ∧
    (checkedAdd ty a b = none ↔ ¬ ty.Fits (a + b)) := by
  unfold checkedAdd checkedValue
  by_cases h : ty.Fits (a + b) <;> simp [h]

theorem checkedSub_sound (ty : IntegerType) (a b : Int) :
    (∀ res, checkedSub ty a b = some res → ty.Fits res ∧ res = a - b) ∧
    (checkedSub ty a b = none ↔ ¬ ty.Fits (a - b)) := by
  unfold checkedSub checkedValue
  by_cases h : ty.Fits (a - b) <;> simp [h]

theorem checkedMul_sound (ty : IntegerType) (a b : Int) :
    (∀ res, checkedMul ty a b = some res → ty.Fits res ∧ res = a * b) ∧
    (checkedMul ty a b = none ↔ ¬ ty.Fits (a * b)) := by
  unfold checkedMul checkedValue
  by_cases h : ty.Fits (a * b) <;> simp [h]

def checkedDiv (ty : IntegerType) (a b : Int) : Option Int :=
  if b == 0 then none else checkedValue ty (a.tdiv b)

def checkedRem (ty : IntegerType) (a b : Int) : Option Int :=
  if b == 0 then none else checkedValue ty (a.tmod b)

theorem checkedDiv_sound (ty : IntegerType) (a b : Int) :
    (∀ res, checkedDiv ty a b = some res → b ≠ 0 ∧ ty.Fits res ∧ res = a.tdiv b) ∧
    (checkedDiv ty a b = none ↔ b = 0 ∨ ¬ ty.Fits (a.tdiv b)) := by
  unfold checkedDiv checkedValue
  by_cases hb : b = 0
  · simp [hb]
  · by_cases h : ty.Fits (a.tdiv b) <;> simp [hb, h]

theorem checkedRem_sound (ty : IntegerType) (a b : Int) :
    (∀ res, checkedRem ty a b = some res → b ≠ 0 ∧ ty.Fits res ∧ res = a.tmod b) ∧
    (checkedRem ty a b = none ↔ b = 0 ∨ ¬ ty.Fits (a.tmod b)) := by
  unfold checkedRem checkedValue
  by_cases hb : b = 0
  · simp [hb]
  · by_cases h : ty.Fits (a.tmod b) <;> simp [hb, h]

/-! ## Compile-Time Overflow-Free Expression Checker & Automatic Inference -/

inductive BitwiseOp where
  | and | or | xor
  deriving Repr, DecidableEq

def BitwiseOp.apply {w : Nat} (op : BitwiseOp) (x y : BitVec w) : BitVec w :=
  match op with
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y

def BitwiseOp.applyNat (op : BitwiseOp) (x y : Nat) : Nat :=
  match op with
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y

/-- Width-indexed two's-complement bitwise semantics, independent of interval analysis. -/
def bitwiseValue (op : BitwiseOp) (ty : IntegerType) (x y : Int) : Int :=
  let bits := op.apply (BitVec.ofInt ty.bits x) (BitVec.ofInt ty.bits y)
  match ty with
  | .unsigned _ => bits.toNat
  | .signed _ => bits.toInt

theorem bitwiseValue_fits (op : BitwiseOp) (ty : IntegerType) (x y : Int) :
    ty.Fits (bitwiseValue op ty x y) := by
  cases ty with
  | unsigned w =>
    simp only [bitwiseValue, IntegerType.Fits]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr
      (BitVec.toNat_lt_twoPow_of_le (Nat.le_refl _))⟩
  | signed w =>
    simp only [bitwiseValue, IntegerType.Fits]
    exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩

theorem bitwiseValue_unsigned (op : BitwiseOp) (w : IntegerWidth) {x y : Int}
    (hx : 0 ≤ x) (hxb : x < (2 : Int) ^ w.bits)
    (hy : 0 ≤ y) (hyb : y < (2 : Int) ^ w.bits) :
    bitwiseValue op (.unsigned w) x y = op.applyNat x.toNat y.toNat := by
  have hxmod : x % (2 : Int) ^ w.bits = x := Int.emod_eq_of_lt hx hxb
  have hymod : y % (2 : Int) ^ w.bits = y := Int.emod_eq_of_lt hy hyb
  change ((op.apply (BitVec.ofInt w.bits x) (BitVec.ofInt w.bits y)).toNat : Int) =
    (op.applyNat x.toNat y.toNat : Int)
  cases op <;> simp [BitwiseOp.apply, BitwiseOp.applyNat, hxmod, hymod]

def bitwiseRange (op : BitwiseOp) (ty : IntegerType) (a b : IntRange) : IntRange :=
  match ty with
  | .signed _ => IntRange.ofType ty
  | .unsigned _ =>
    if h : 0 ≤ a.lo ∧ 0 ≤ b.lo then
      if op == .and then
        ⟨0, min a.hi b.hi, by have := a.valid; have := b.valid; omega⟩
      else
        let k := bitLength (max a.hi.toNat b.hi.toNat)
        ⟨0, (2 : Int) ^ k - 1, by
          have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
          omega⟩
    else IntRange.ofType ty

theorem bitwiseRange_sound (op : BitwiseOp) (ty : IntegerType) (a b : IntRange)
    (ha : a.fitsType ty = true) (hb : b.fitsType ty = true)
    {x y : Int} (hx : a.Contains x) (hy : b.Contains y) :
    (bitwiseRange op ty a b).Contains (bitwiseValue op ty x y) := by
  cases ty with
  | signed w =>
    simpa [bitwiseRange] using
      (IntRange.ofType_contains_iff (.signed w) _).mpr (bitwiseValue_fits op (.signed w) x y)
  | unsigned w =>
    have hax := a.fitsType_sound ha x hx
    have hby := b.fitsType_sound hb y hy
    have hal := a.fitsType_sound ha a.lo a.lo_mem
    have hbl := b.fitsType_sound hb b.lo b.lo_mem
    have hNonneg : 0 ≤ a.lo ∧ 0 ≤ b.lo := ⟨hal.1, hbl.1⟩
    have hVal := bitwiseValue_unsigned op w hax.1 hax.2 hby.1 hby.2
    have hAhi : (a.hi.toNat : Int) = a.hi := Int.toNat_of_nonneg (by have := a.valid; omega)
    have hBhi : (b.hi.toNat : Int) = b.hi := Int.toNat_of_nonneg (by have := b.valid; omega)
    have hX : x.toNat ≤ a.hi.toNat := Int.toNat_le.mpr (by rw [hAhi]; exact hx.2)
    have hY : y.toNat ≤ b.hi.toNat := Int.toNat_le.mpr (by rw [hBhi]; exact hy.2)
    by_cases hop : op = .and
    · have hlo : (bitwiseRange op (.unsigned w) a b).lo = 0 := by
        simp [bitwiseRange, hNonneg, hop]
      have hhi : (bitwiseRange op (.unsigned w) a b).hi = min a.hi b.hi := by
        simp [bitwiseRange, hNonneg, hop]
      simp only [IntRange.Contains, hlo, hhi]
      subst op
      simp only [BitwiseOp.applyNat] at hVal
      rw [hVal]
      have hA : x.toNat &&& y.toNat ≤ x.toNat := Nat.and_le_left
      have hB : x.toNat &&& y.toNat ≤ y.toNat := Nat.and_le_right
      constructor
      · exact Int.natCast_nonneg _
      · apply Int.le_min.mpr
        constructor
        · rw [← hAhi]; exact_mod_cast Nat.le_trans hA hX
        · rw [← hBhi]; exact_mod_cast Nat.le_trans hB hY
    · have hlo : (bitwiseRange op (.unsigned w) a b).lo = 0 := by
        simp [bitwiseRange, hNonneg, hop]
      have hhi : (bitwiseRange op (.unsigned w) a b).hi =
          (2 : Int) ^ bitLength (max a.hi.toNat b.hi.toNat) - 1 := by
        simp [bitwiseRange, hNonneg, hop]
      simp only [IntRange.Contains, hlo, hhi]
      let k := bitLength (max a.hi.toNat b.hi.toNat)
      have hMax : max a.hi.toNat b.hi.toNat < 2 ^ k := lt_two_pow_bitLength _
      have hXLt : x.toNat < 2 ^ k := Nat.lt_of_le_of_lt (Nat.le_trans hX (Nat.le_max_left _ _)) hMax
      have hYLt : y.toNat < 2 ^ k := Nat.lt_of_le_of_lt (Nat.le_trans hY (Nat.le_max_right _ _)) hMax
      have hOut : op.applyNat x.toNat y.toNat < 2 ^ k := by
        cases op with
        | and => simp at hop
        | or => exact Nat.or_lt_two_pow hXLt hYLt
        | xor => exact Nat.xor_lt_two_pow hXLt hYLt
      rw [hVal]
      constructor
      · exact Int.natCast_nonneg _
      · have hInt : (op.applyNat x.toNat y.toNat : Int) < (2 : Int) ^ k := by
          exact_mod_cast hOut
        have hBound : (op.applyNat x.toNat y.toNat : Int) <
            (2 : Int) ^ bitLength (max a.hi.toNat b.hi.toNat) := by
          simpa only [k] using hInt
        omega

inductive IntExpr where
  | const (value : Int)
  | var (id : Nat)
  | add (left right : IntExpr)
  | sub (left right : IntExpr)
  | mul (left right : IntExpr)
  | tdiv (left right : IntExpr)
  | tmod (left right : IntExpr)
  | shl (left right : IntExpr)
  | shr (left right : IntExpr)
  | bitwise (op : BitwiseOp) (width : IntegerType) (left right : IntExpr)
  | neg (inner : IntExpr)
  | checkedCast (target : IntegerType) (inner : IntExpr)
  | satCast (target : IntegerType) (inner : IntExpr)
  | wrapCast (target : IntegerType) (inner : IntExpr)
  deriving Repr, DecidableEq

/-- Exact operational semantics of integer expressions. `checkedCast` evaluates the underlying
integer directly because static verification forbids runtime overflow. -/
def IntExpr.eval (ρ : Nat → Int) : IntExpr → Int
  | .const c => c
  | .var id => ρ id
  | .add l r => l.eval ρ + r.eval ρ
  | .sub l r => l.eval ρ - r.eval ρ
  | .mul l r => l.eval ρ * r.eval ρ
  | .tdiv l r => (l.eval ρ).tdiv (r.eval ρ)
  | .tmod l r => (l.eval ρ).tmod (r.eval ρ)
  | .shl l r => l.eval ρ <<< (r.eval ρ).toNat
  | .shr l r => l.eval ρ >>> (r.eval ρ).toNat
  | .bitwise op width l r => bitwiseValue op width (l.eval ρ) (r.eval ρ)
  | .neg e => -(e.eval ρ)
  | .checkedCast _ e => e.eval ρ
  | .satCast target e => clampToType target (e.eval ρ)
  | .wrapCast target e => wrapToType target (e.eval ρ)

/-- Independent semantic invariant asserting that no unchecked overflow occurs anywhere in `e`. -/
def IntExpr.NoOverflow (ρ : Nat → Int) : IntExpr → Prop
  | .const _ | .var _ => True
  | .add l r | .sub l r | .mul l r => l.NoOverflow ρ ∧ r.NoOverflow ρ
  | .tdiv l r | .tmod l r => l.NoOverflow ρ ∧ r.NoOverflow ρ ∧ r.eval ρ ≠ 0
  | .shl l r | .shr l r => l.NoOverflow ρ ∧ r.NoOverflow ρ ∧ 0 ≤ r.eval ρ ∧ r.eval ρ < maxIntegerBits
  | .bitwise _ width l r => l.NoOverflow ρ ∧ r.NoOverflow ρ ∧
      width.Fits (l.eval ρ) ∧ width.Fits (r.eval ρ)
  | .neg e | .satCast _ e | .wrapCast _ e => e.NoOverflow ρ
  | .checkedCast target e => e.NoOverflow ρ ∧ target.Fits (e.eval ρ)

def EnvValid (Γ : Nat → Option IntRange) (ρ : Nat → Int) : Prop :=
  ∀ id r, Γ id = some r → r.Contains (ρ id)

def EnvValid.ofTypes (Δ : Nat → Option IntegerType) : Nat → Option IntRange :=
  fun id => (Δ id).map IntRange.ofType

theorem EnvValid.ofTypes_sound {Δ : Nat → Option IntegerType} {ρ : Nat → Int}
    (h : ∀ id ty, Δ id = some ty → ty.Fits (ρ id)) :
    EnvValid (EnvValid.ofTypes Δ) ρ := by
  intro id r hr
  simp only [ofTypes, Option.map_eq_some_iff] at hr
  obtain ⟨ty, hTy, rfl⟩ := hr
  exact (IntRange.ofType_contains_iff ty (ρ id)).mpr (h id ty hTy)

inductive OverflowError where
  | unboundVar (id : Nat)
  | potentialOverflow (target : IntegerType) (actualLo actualHi : Int)
  | widthExceeded (lo hi : Int)
  | possibleDivByZero (lo hi : Int)
  | invalidShift (lo hi : Int)
  deriving Repr, DecidableEq

/-- Compile-time range analyzer: rejects expressions that may overflow a target annotation
and propagates sound intervals for unannotated subexpressions. -/
def checkExpr (Γ : Nat → Option IntRange) : IntExpr → Except OverflowError IntRange
  | .const c => .ok (IntRange.singleton c)
  | .var id =>
    match Γ id with
    | some r => .ok r
    | none => .error (.unboundVar id)
  | .add l r => return (← checkExpr Γ l).add (← checkExpr Γ r)
  | .sub l r => return (← checkExpr Γ l).sub (← checkExpr Γ r)
  | .mul l r => return (← checkExpr Γ l).mul (← checkExpr Γ r)
  | .tdiv l r => do
    let rl ← checkExpr Γ l
    let rr ← checkExpr Γ r
    match rl.tdiv? rr with
    | some res => return res
    | none => .error (.possibleDivByZero rr.lo rr.hi)
  | .tmod l r => do
    let rl ← checkExpr Γ l
    let rr ← checkExpr Γ r
    match rl.tmod? rr with
    | some res => return res
    | none => .error (.possibleDivByZero rr.lo rr.hi)
  | .shl l r => do
    let rl ← checkExpr Γ l
    let rr ← checkExpr Γ r
    match rl.shl? rr with
    | some res => return res
    | none => .error (.invalidShift rr.lo rr.hi)
  | .shr l r => do
    let rl ← checkExpr Γ l
    let rr ← checkExpr Γ r
    match rl.shr? rr with
    | some res => return res
    | none => .error (.invalidShift rr.lo rr.hi)
  | .bitwise op width l r => do
    let rl ← checkExpr Γ l
    let rr ← checkExpr Γ r
    if !rl.fitsType width then
      .error (.potentialOverflow width rl.lo rl.hi)
    else if !rr.fitsType width then
      .error (.potentialOverflow width rr.lo rr.hi)
    else
      return bitwiseRange op width rl rr
  | .neg e => return (← checkExpr Γ e).neg
  | .checkedCast target e => do
    let r ← checkExpr Γ e
    if r.fitsType target then
      return r
    else
      .error (.potentialOverflow target r.lo r.hi)
  | .satCast target e => do
    let _ ← checkExpr Γ e
    return IntRange.ofType target
  | .wrapCast target e => do
    let _ ← checkExpr Γ e
    return IntRange.ofType target

/-- Infer both the propagated interval and the bit-minimal `IntegerType` for any
overflow-free expression. -/
def inferExprType (Γ : Nat → Option IntRange) (e : IntExpr) :
    Except OverflowError (IntRange × IntegerType) := do
  let r ← checkExpr Γ e
  match inferIntegerType r with
  | some ty => .ok (r, ty)
  | none => .error (.widthExceeded r.lo r.hi)

theorem checkExpr_sound {Γ : Nat → Option IntRange} {ρ : Nat → Int}
    {e : IntExpr} {r : IntRange} (hEnv : EnvValid Γ ρ)
    (hCheck : checkExpr Γ e = .ok r) :
    r.Contains (e.eval ρ) ∧ e.NoOverflow ρ := by
  induction e generalizing r with
  | const c =>
    cases hCheck
    exact ⟨IntRange.singleton_sound c, trivial⟩
  | var id =>
    unfold checkExpr at hCheck
    cases hLookup : Γ id with
    | none => simp [hLookup] at hCheck
    | some range =>
      simp only [hLookup, Except.ok.injEq] at hCheck
      rcases hCheck with rfl
      exact ⟨hEnv id _ hLookup, trivial⟩
  | add l rExpr ihl ihr =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hl : checkExpr Γ l with
    | error err => simp [hl] at hCheck
    | ok rl =>
      cases hr : checkExpr Γ rExpr with
      | error err => simp [hl, hr] at hCheck
      | ok rr =>
        simp only [hl, hr, pure, Except.pure, Except.ok.injEq] at hCheck
        subst hCheck
        obtain ⟨hlC, hlN⟩ := ihl hl
        obtain ⟨hrC, hrN⟩ := ihr hr
        exact ⟨rl.add_sound hlC hrC, ⟨hlN, hrN⟩⟩
  | sub l rExpr ihl ihr =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hl : checkExpr Γ l with
    | error err => simp [hl] at hCheck
    | ok rl =>
      cases hr : checkExpr Γ rExpr with
      | error err => simp [hl, hr] at hCheck
      | ok rr =>
        simp only [hl, hr, pure, Except.pure, Except.ok.injEq] at hCheck
        subst hCheck
        obtain ⟨hlC, hlN⟩ := ihl hl
        obtain ⟨hrC, hrN⟩ := ihr hr
        exact ⟨rl.sub_sound hlC hrC, ⟨hlN, hrN⟩⟩
  | mul l rExpr ihl ihr =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hl : checkExpr Γ l with
    | error err => simp [hl] at hCheck
    | ok rl =>
      cases hr : checkExpr Γ rExpr with
      | error err => simp [hl, hr] at hCheck
      | ok rr =>
        simp only [hl, hr, pure, Except.pure, Except.ok.injEq] at hCheck
        subst hCheck
        obtain ⟨hlC, hlN⟩ := ihl hl
        obtain ⟨hrC, hrN⟩ := ihr hr
        exact ⟨rl.mul_sound hlC hrC, ⟨hlN, hrN⟩⟩
  | tdiv l rExpr ihl ihr =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hl : checkExpr Γ l with
    | error err => simp [hl] at hCheck
    | ok rl =>
      cases hr : checkExpr Γ rExpr with
      | error err => simp [hl, hr] at hCheck
      | ok rr =>
        simp only [hl, hr] at hCheck
        cases hDiv : rl.tdiv? rr with
        | none => simp [hDiv] at hCheck
        | some res =>
          simp only [hDiv, pure, Except.pure, Except.ok.injEq] at hCheck
          subst hCheck
          obtain ⟨hlC, hlN⟩ := ihl hl
          obtain ⟨hrC, hrN⟩ := ihr hr
          obtain ⟨hyNe, hRes⟩ := rl.tdiv?_sound hDiv hlC hrC
          exact ⟨hRes, ⟨hlN, hrN, hyNe⟩⟩
  | tmod l rExpr ihl ihr =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hl : checkExpr Γ l with
    | error err => simp [hl] at hCheck
    | ok rl =>
      cases hr : checkExpr Γ rExpr with
      | error err => simp [hl, hr] at hCheck
      | ok rr =>
        simp only [hl, hr] at hCheck
        cases hMod : rl.tmod? rr with
        | none => simp [hMod] at hCheck
        | some res =>
          simp only [hMod, pure, Except.pure, Except.ok.injEq] at hCheck
          subst hCheck
          obtain ⟨hlC, hlN⟩ := ihl hl
          obtain ⟨hrC, hrN⟩ := ihr hr
          obtain ⟨hyNe, hRes⟩ := rl.tmod?_sound hMod hlC hrC
          exact ⟨hRes, ⟨hlN, hrN, hyNe⟩⟩
  | shl l rExpr ihl ihr =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hl : checkExpr Γ l with
    | error err => simp [hl] at hCheck
    | ok rl =>
      cases hr : checkExpr Γ rExpr with
      | error err => simp [hl, hr] at hCheck
      | ok rr =>
        simp only [hl, hr] at hCheck
        cases hShl : rl.shl? rr with
        | none => simp [hShl] at hCheck
        | some res =>
          simp only [hShl, pure, Except.pure, Except.ok.injEq] at hCheck
          subst hCheck
          obtain ⟨hlC, hlN⟩ := ihl hl
          obtain ⟨hrC, hrN⟩ := ihr hr
          obtain ⟨hy0, hyMax, hRes⟩ := rl.shl?_sound hShl hlC hrC
          exact ⟨hRes, ⟨hlN, hrN, hy0, hyMax⟩⟩
  | shr l rExpr ihl ihr =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hl : checkExpr Γ l with
    | error err => simp [hl] at hCheck
    | ok rl =>
      cases hr : checkExpr Γ rExpr with
      | error err => simp [hl, hr] at hCheck
      | ok rr =>
        simp only [hl, hr] at hCheck
        cases hShr : rl.shr? rr with
        | none => simp [hShr] at hCheck
        | some res =>
          simp only [hShr, pure, Except.pure, Except.ok.injEq] at hCheck
          subst hCheck
          obtain ⟨hlC, hlN⟩ := ihl hl
          obtain ⟨hrC, hrN⟩ := ihr hr
          obtain ⟨hy0, hyMax, hRes⟩ := rl.shr?_sound hShr hlC hrC
          exact ⟨hRes, ⟨hlN, hrN, hy0, hyMax⟩⟩
  | bitwise op width l rExpr ihl ihr =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hl : checkExpr Γ l with
    | error err => simp [hl] at hCheck
    | ok rl =>
      cases hr : checkExpr Γ rExpr with
      | error err => simp [hl, hr] at hCheck
      | ok rr =>
        simp only [hl, hr] at hCheck
        by_cases hFitL : rl.fitsType width = true
        · by_cases hFitR : rr.fitsType width = true
          · simp [hFitL, hFitR, pure, Except.pure] at hCheck
            cases hCheck
            obtain ⟨hlC, hlN⟩ := ihl hl
            obtain ⟨hrC, hrN⟩ := ihr hr
            exact ⟨bitwiseRange_sound op width rl rr hFitL hFitR hlC hrC,
              ⟨hlN, hrN, rl.fitsType_sound hFitL _ hlC, rr.fitsType_sound hFitR _ hrC⟩⟩
          · simp [hFitL, hFitR] at hCheck
        · simp [hFitL] at hCheck
  | neg inner ih =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hi : checkExpr Γ inner with
    | error err => simp [hi] at hCheck
    | ok ri =>
      simp only [hi, pure, Except.pure, Except.ok.injEq] at hCheck
      subst hCheck
      obtain ⟨hC, hN⟩ := ih hi
      exact ⟨ri.neg_sound hC, hN⟩
  | checkedCast target inner ih =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hi : checkExpr Γ inner with
    | error err => simp [hi] at hCheck
    | ok ri =>
      simp only [hi] at hCheck
      by_cases hFit : ri.fitsType target = true
      · simp only [hFit, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCheck
        subst hCheck
        obtain ⟨hC, hN⟩ := ih hi
        exact ⟨hC, ⟨hN, ri.fitsType_sound hFit _ hC⟩⟩
      · simp [hFit] at hCheck
  | satCast target inner ih =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hi : checkExpr Γ inner with
    | error err => simp [hi] at hCheck
    | ok ri =>
      simp only [hi, pure, Except.pure, Except.ok.injEq] at hCheck
      subst hCheck
      obtain ⟨_, hN⟩ := ih hi
      exact ⟨(IntRange.ofType_contains_iff target _).mpr (clampToType_fits target _), hN⟩
  | wrapCast target inner ih =>
    simp only [checkExpr, bind, Except.bind] at hCheck
    cases hi : checkExpr Γ inner with
    | error err => simp [hi] at hCheck
    | ok ri =>
      simp only [hi, pure, Except.pure, Except.ok.injEq] at hCheck
      subst hCheck
      obtain ⟨_, hN⟩ := ih hi
      exact ⟨(IntRange.ofType_contains_iff target _).mpr (wrapToType_fits target _), hN⟩

theorem inferExprType_sound {Γ : Nat → Option IntRange} {ρ : Nat → Int}
    {e : IntExpr} {r : IntRange} {ty : IntegerType}
    (hEnv : EnvValid Γ ρ) (hInfer : inferExprType Γ e = .ok (r, ty)) :
    r.Contains (e.eval ρ) ∧
    e.NoOverflow ρ ∧
    ty.Fits (e.eval ρ) ∧
    (∀ other : IntegerType, (∀ x, r.Contains x → other.Fits x) → ty.bits ≤ other.bits) := by
  simp only [inferExprType, bind, Except.bind] at hInfer
  cases hCheck : checkExpr Γ e with
  | error err => simp [hCheck] at hInfer
  | ok range =>
    simp only [hCheck] at hInfer
    cases hTy : inferIntegerType range with
    | none => simp [hTy] at hInfer
    | some inferred =>
      simp only [hTy, Except.ok.injEq, Prod.mk.injEq] at hInfer
      obtain ⟨rfl, rfl⟩ := hInfer
      obtain ⟨hContains, hNoOv⟩ := checkExpr_sound hEnv hCheck
      exact ⟨hContains, hNoOv, inferIntegerType_fits hTy _ hContains,
        inferIntegerType_minimal hTy⟩

/-! ## Named Proved Examples & Overflow Counterexamples -/

private def envI7I7 : Nat → Option IntRange :=
  EnvValid.ofTypes fun
    | 0 | 1 => some (.signed .w7)
    | _ => none

theorem i7_add_infers_i8 :
    (inferExprType envI7I7 (.add (.var 0) (.var 1))).map Prod.snd = .ok (.signed .w8) := by
  rfl

private def envU3U4 : Nat → Option IntRange :=
  EnvValid.ofTypes fun
    | 0 => some (.unsigned .w3)
    | 1 => some (.unsigned .w4)
    | _ => none

theorem u3_mul_u4_infers_u7 :
    (inferExprType envU3U4 (.mul (.var 0) (.var 1))).map Prod.snd = .ok (.unsigned .w7) := by
  rfl

private def envU8U8 : Nat → Option IntRange :=
  EnvValid.ofTypes fun
    | 0 | 1 => some (.unsigned .w8)
    | _ => none

theorem u8_add_overflow_rejected :
    (checkExpr envU8U8 (.checkedCast (.unsigned .w8) (.add (.var 0) (.var 1)))) =
      .error (.potentialOverflow (.unsigned .w8) 0 510) := by
  rfl

theorem i7_sub_underflow_rejected :
    (checkExpr envI7I7 (.checkedCast (.signed .w7) (.sub (.var 0) (.var 1)))) =
      .error (.potentialOverflow (.signed .w7) (-127) 127) := by
  rfl

private def envGuardedU8 : Nat → Option IntRange
  | 0 => some ⟨0, 100, by decide⟩
  | 1 => some ⟨0, 150, by decide⟩
  | _ => none

theorem guarded_u8_add_accepted :
    checkExpr envGuardedU8 (.checkedCast (.unsigned .w8) (.add (.var 0) (.var 1))) =
      .ok ⟨0, 250, by decide⟩ := by
  rfl

theorem i24_natural_slot_aligned :
    TargetIntegerABI.natural.slot (.signed .w24) = ⟨4, 4⟩ := by
  decide

end Aethel.IntInference

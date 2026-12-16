import Init.Data.Float.Model.Float
import Init.Data.Float.Model.Float32

/-!
Strict scalar semantics over raw IEEE encodings. Lean's logical model operates on
signed integer significands and binary exponents, retaining quotient remainders for
division. It uses round-to-nearest with ties to even. No host float operations enter
this model. Raw moves preserve every bit. Arithmetic canonicalizes NaNs and has no
observable exception flags. Each binary operation rounds separately.
-/
namespace Aethel.StrictFloat

open Float.Model (Format UnpackedFloat)

inductive Kind where
  | f32 | f64
  deriving DecidableEq, Repr

def Kind.format : Kind → Format
  | .f32 => .binary32
  | .f64 => .binary64

abbrev Bits (k : Kind) := BitVec k.format.numBits

inductive BinOp where
  | add | sub | mul | div
  deriving DecidableEq, Repr

def arithmetic (k : Kind) : BinOp → UnpackedFloat → UnpackedFloat → UnpackedFloat
  | .add => .add k.format
  | .sub => .sub k.format
  | .mul => .mul k.format
  | .div => .div k.format

def decode (k : Kind) : Bits k → UnpackedFloat := .unpack k.format

def eval (k : Kind) (op : BinOp) (x y : Bits k) : Bits k :=
  (arithmetic k op (decode k x) (decode k y)).pack k.format

/-- Nat-valued bridge used by the point-flow environment. Inputs and outputs are
    raw IEEE encodings, so no host floating-point operation is involved. -/
def evalNat (k : Kind) (op : BinOp) (x y : Nat) : Nat :=
  (eval k op (BitVec.ofNat k.format.numBits x) (BitVec.ofNat k.format.numBits y)).toNat

theorem evalNat_lt (k : Kind) (op : BinOp) (x y : Nat) :
    evalNat k op x y < 2 ^ k.format.numBits := by
  exact BitVec.isLt _

/-- Unordered is distinct from equality, including when both operands are NaN. -/
def cmp (k : Kind) (x y : Bits k) : Option Ordering :=
  (decode k x).compare (decode k y)

def convert (src dst : Kind) (x : Bits src) : Bits dst :=
  let rounded := match decode src x with
    | .finite s m e _ => UnpackedFloat.round dst.format s m e
    | special => special
  rounded.pack dst.format

def ofInt (k : Kind) (n : Int) : Bits k :=
  (UnpackedFloat.ofInt k.format n).pack k.format

/-- Truncate toward zero, then reject anything outside the inclusive integer range. -/
def toInt? (k : Kind) (lo hi : Int) (x : Bits k) : Option Int :=
  let v := decode k x
  let n := v.toInt 0 0
  if v.isFinite ∧ lo ≤ n ∧ n ≤ hi then some n else none

theorem third64 : eval .f64 .div 0x3ff0000000000000 0x4008000000000000 =
    0x3fd5555555555555 := rfl

/-- The selected neighbor lies within half a unit, with even parity at a tie.
The exact input is q + r/d, for r the remainder of an integer division. -/
def NearestEven (q r d n : Nat) : Prop :=
  (n = q ∧ 2 * r ≤ d ∨ n = q + 1 ∧ d ≤ 2 * r) ∧
  (2 * r = d → n % 2 = 0)

theorem nearestEven_fraction (q r d : Nat) (hr : r < d) :
    NearestEven q r d ((UnpackedFloat.accuracyOfFraction r d).roundToNearestEven q) := by
  simp only [NearestEven, UnpackedFloat.accuracyOfFraction, Nat.compare_eq_ite_lt,
    UnpackedFloat.Accuracy.roundToNearestEven]
  grind

theorem toInt?_spec (k : Kind) (lo hi : Int) (x : Bits k) (n : Int) :
    toInt? k lo hi x = some n ↔
      (decode k x).isFinite ∧ (decode k x).toInt 0 0 = n ∧ lo ≤ n ∧ n ≤ hi := by
  simp [toInt?]
  grind

theorem nan_unordered (k : Kind) (x y : Bits k) (hx : decode k x = .notANumber) :
    cmp k x y = none ∧ cmp k y x = none := by
  simp [cmp, hx]
  cases decode k y <;> exact ⟨rfl, rfl⟩

theorem nan_arithmetic (k : Kind) (op : BinOp) (x y : Bits k)
    (hx : decode k x = .notANumber) :
    eval k op x y = UnpackedFloat.packedNaN k.format ∧
    eval k op y x = UnpackedFloat.packedNaN k.format := by
  simp [eval, hx]
  cases op <;> cases decode k y <;> exact ⟨rfl, rfl⟩

theorem eval_valid (k : Kind) (op : BinOp) (x y : Bits k) :
    k.format.Valid (eval k op x y) :=
  UnpackedFloat.valid_pack

/-- Raw equality distinguishes these zeros even though numerical comparison does not. -/
theorem signedZero (k : Kind) :
    let neg := UnpackedFloat.packedZero k.format .negative
    let pos := UnpackedFloat.packedZero k.format .positive
    neg ≠ pos ∧ cmp k neg pos = some .eq ∧ eval k .add neg pos = pos ∧
      eval k .add neg neg = neg := by
  cases k <;> decide

/-- The product rounds to one before subtraction. A contraction changes the answer. -/
theorem contraction_changes_result :
    eval .f32 .sub (eval .f32 .mul 0x3f800001 0x3f7ffffe) 0x3f800000 = 0 ∧
    (UnpackedFloat.fma .binary32 (decode .f32 0x3f800001) (decode .f32 0x3f7ffffe)
      (decode .f32 0xbf800000)).pack .binary32 = 0xa8800000 :=
  ⟨rfl, rfl⟩

theorem gradual_underflow :
    eval .f32 .div 0x00800000 0x40000000 = 0x00400000 ∧
    eval .f32 .div 0x80000001 0x40000000 = 0x80000000 ∧
    eval .f64 .add 1 1 = 2 ∧
    eval .f64 .div 3 0x4000000000000000 = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem exceptional_results :
    eval .f32 .div 0x3f800000 0x80000000 = 0xff800000 ∧
    eval .f32 .mul 0x7f7fffff 0x40000000 = 0x7f800000 ∧
    eval .f32 .add 0x7f800000 0xff800000 = 0x7fc00000 ∧
    eval .f64 .mul 0 0x7ff0000000000000 = 0x7ff8000000000000 ∧
    eval .f64 .sub 0xfff0000000000001 0 = 0x7ff8000000000000 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem conversion_boundaries :
    ofInt .f32 16777217 = 0x4b800000 ∧
    ofInt .f32 16777219 = 0x4b800002 ∧
    convert .f64 .f32 0x3ff0000010000000 = 0x3f800000 ∧
    convert .f32 .f64 1 = 0x36a0000000000000 ∧
    toInt? .f32 (-128) 127 0xbfc00000 = some (-1) ∧
    toInt? .f32 (-128) 127 0x43000000 = none ∧
    toInt? .f64 0 255 0x7ff8000000000000 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aethel.StrictFloat

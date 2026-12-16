import Aethel.Laws.PointLaws
import Aethel.Laws.StrictFloat
import Aethel.Layout.IntegerTypes

namespace Aethel.PointLaws

open LawAutoProver

inductive Width where
  | u8 | u16 | u32 | u64
  | integer (kind : IntegerType)
  | float (kind : Aethel.StrictFloat.Kind)
  deriving DecidableEq, Repr, BEq

abbrev Width.f32 : Width := .float .f32
abbrev Width.f64 : Width := .float .f64

def Width.bits : Width → Nat
  | .u8 => 8
  | .u16 => 16
  | .u32 => 32
  | .u64 => 64
  | .integer kind => kind.bits
  | .float kind => kind.format.numBits

theorem Width.bits_pos (width : Width) : 0 < width.bits := by
  cases width with
  | u8 => decide
  | u16 => decide
  | u32 => decide
  | u64 => decide
  | integer kind => exact kind.bits_pos
  | float kind => cases kind <;> decide

def Width.isFloat : Width → Bool
  | .float _ => true
  | _ => false

def Width.isSigned : Width → Bool
  | .integer (.signed _) => true
  | _ => false

def Width.signedRank (width : Width) (raw : Nat) : Nat :=
  (raw + (if width.isSigned then 2 ^ (width.bits - 1) else 0)) % 2 ^ width.bits

def signedInterpret (bits raw : Nat) : Int :=
  if raw < 2 ^ (bits - 1) then (raw : Int) else (raw : Int) - 2 ^ bits

theorem signedInterpret_eq_bitvec_toInt {bits raw : Nat} (bitsPos : 0 < bits)
    (rawBound : raw < 2 ^ bits) :
    signedInterpret bits raw = (BitVec.ofNat bits raw).toInt := by
  have fullEq : 2 ^ bits = 2 ^ (bits - 1) * 2 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have threshold : (2 ^ bits + 1) / 2 = 2 ^ (bits - 1) := by omega
  have rawMod : (raw : Int) % ((2 ^ bits : Nat) : Int) = raw := by
    exact_mod_cast Nat.mod_eq_of_lt rawBound
  have thresholdInt : (((2 ^ bits : Nat) : Int) + 1) / 2 = (2 ^ (bits - 1) : Nat) := by
    exact_mod_cast threshold
  rw [BitVec.toInt_ofNat', Int.bmod_eq_emod, rawMod, thresholdInt]
  by_cases h : raw < 2 ^ (bits - 1)
  · have hnot : ¬ (raw : Int) ≥ (2 ^ (bits - 1) : Nat) := by
      exact_mod_cast Nat.not_le_of_gt h
    rw [ite_eq_right hnot]
    simp [signedInterpret, h]
  · have hge : (raw : Int) ≥ (2 ^ (bits - 1) : Nat) := by
      exact_mod_cast Nat.le_of_not_gt h
    rw [ite_eq_left hge]
    simp [signedInterpret, h]

def signedRank (bits raw : Nat) : Nat :=
  if raw < 2 ^ (bits - 1) then raw + 2 ^ (bits - 1) else raw - 2 ^ (bits - 1)

/-- The sign-bit rotation gives the same order as two's-complement interpretation,
    for every raw value in an arbitrary positive bit width. -/
theorem signedRank_lt_iff_signedInterpret_lt {bits left right : Nat}
    (bitsPos : 0 < bits) (leftBound : left < 2 ^ bits) (rightBound : right < 2 ^ bits) :
    signedRank bits left < signedRank bits right ↔
      signedInterpret bits left < signedInterpret bits right := by
  have halfPos : 0 < 2 ^ (bits - 1) := Nat.pow_pos (by decide)
  have fullEq : 2 ^ bits = 2 ^ (bits - 1) * 2 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have fullEqInt : (2 ^ bits : Int) = (2 ^ (bits - 1) : Int) * 2 := by
    exact_mod_cast fullEq
  unfold signedRank signedInterpret
  rw [fullEqInt]
  rw [fullEq] at leftBound rightBound
  by_cases hl : left < 2 ^ (bits - 1)
  · by_cases hr : right < 2 ^ (bits - 1)
    · rw [ite_eq_left hl, ite_eq_left hr]
      omega
    · have rightGe : 2 ^ (bits - 1) ≤ right := Nat.le_of_not_gt hr
      have rightSub : right - 2 ^ (bits - 1) + 2 ^ (bits - 1) = right :=
        Nat.sub_add_cancel rightGe
      rw [ite_eq_left hl, ite_eq_right hr]
      have rightRankLt : right - 2 ^ (bits - 1) < 2 ^ (bits - 1) :=
        Nat.sub_lt_left_of_lt_add rightGe (by omega)
      have rightLtFull : (right : Int) < 2 * (2 ^ (bits - 1) : Int) := by
        exact_mod_cast (by simpa [Nat.mul_comm] using rightBound)
      have rightSignedLt : (right : Int) - 2 * (2 ^ (bits - 1) : Int) < 0 := by omega
      omega
  · have leftGe : 2 ^ (bits - 1) ≤ left := Nat.le_of_not_gt hl
    have leftSub : left - 2 ^ (bits - 1) + 2 ^ (bits - 1) = left :=
      Nat.sub_add_cancel leftGe
    by_cases hr : right < 2 ^ (bits - 1)
    · rw [ite_eq_right hl, ite_eq_left hr]
      have leftRankLt : left - 2 ^ (bits - 1) < 2 ^ (bits - 1) :=
        Nat.sub_lt_left_of_lt_add leftGe (by omega)
      have leftLtFull : (left : Int) < 2 * (2 ^ (bits - 1) : Int) := by
        exact_mod_cast (by simpa [Nat.mul_comm] using leftBound)
      have leftSignedLt : (left : Int) - 2 * (2 ^ (bits - 1) : Int) < 0 := by omega
      omega
    · have rightGe : 2 ^ (bits - 1) ≤ right := Nat.le_of_not_gt hr
      have rightSub : right - 2 ^ (bits - 1) + 2 ^ (bits - 1) = right :=
        Nat.sub_add_cancel rightGe
      rw [ite_eq_right hl, ite_eq_right hr]
      omega

theorem signedRank_mod_eq_split {bits raw : Nat} (bitsPos : 0 < bits)
    (rawBound : raw < 2 ^ bits) :
    (raw + 2 ^ (bits - 1)) % 2 ^ bits = signedRank bits raw := by
  have fullEq : 2 ^ bits = 2 ^ (bits - 1) * 2 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have halfPos : 0 < 2 ^ (bits - 1) := Nat.pow_pos (by decide)
  unfold signedRank
  rw [fullEq]
  by_cases h : raw < 2 ^ (bits - 1)
  · rw [ite_eq_left h]
    rw [Nat.mod_eq_of_lt]
    omega
  · have halfLe : 2 ^ (bits - 1) ≤ raw := Nat.le_of_not_gt h
    have sumGe : 2 ^ (bits - 1) * 2 ≤ raw + 2 ^ (bits - 1) := by omega
    rw [ite_eq_right h, Nat.mod_eq_sub_mod sumGe]
    have subEq : raw + 2 ^ (bits - 1) - 2 ^ (bits - 1) * 2 =
        raw - 2 ^ (bits - 1) := by omega
    rw [subEq, Nat.mod_eq_of_lt]
    omega

/-- The symbolic modulo rank used by source law elaboration equals the split
    sign-bit rotation proved to preserve two's-complement ordering. -/
theorem Width.signedRank_order {width : Width} (signed : width.isSigned = true)
    {left right : Nat} (leftBound : left < 2 ^ width.bits) (rightBound : right < 2 ^ width.bits) :
    width.signedRank left < width.signedRank right ↔
      signedInterpret width.bits left < signedInterpret width.bits right := by
  simp [Width.signedRank, signed, signedRank_mod_eq_split width.bits_pos leftBound,
    signedRank_mod_eq_split width.bits_pos rightBound]
  exact signedRank_lt_iff_signedInterpret_lt width.bits_pos leftBound rightBound

/-- Scalar expressions are homogeneous. The source elaborator must check each
    variable occurrence against its declaration before constructing an expression. -/
inductive Scalar (width : Width) where
  | local (id : Nat)
  | literal (value : BitVec width.bits)
  | subSat (lhs rhs : Scalar width)
  | sub (lhs rhs : Scalar width)
  | add (lhs rhs : Scalar width)
  | addSat (lhs rhs : Scalar width)
  | addWrap (lhs rhs : Scalar width)
  | subWrap (lhs rhs : Scalar width)
  | mul (lhs rhs : Scalar width)
  | mulWrap (lhs rhs : Scalar width)
  | mulSat (lhs rhs : Scalar width)
  | div (lhs rhs : Scalar width)
  | rem (lhs rhs : Scalar width)
  | bitAnd (lhs rhs : Scalar width)
  | bitOr (lhs rhs : Scalar width)
  | bitXor (lhs rhs : Scalar width)
  | shiftLeft (lhs rhs : Scalar width)
  | shiftRight (lhs rhs : Scalar width)
  | minVal (lhs rhs : Scalar width)
  | maxVal (lhs rhs : Scalar width)
  deriving DecidableEq

abbrev ScalarEnv (width : Width) := Nat → BitVec width.bits

/-- Independent fixed-width evaluator. Ordinary addition and subtraction are checked. -/
def Scalar.eval (env : ScalarEnv width) : Scalar width → Option (BitVec width.bits)
  | .local id => some (env id)
  | .literal v => some v
  | .subSat lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return BitVec.ofNat width.bits (l.toNat - r.toNat)
  | .sub lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    if r.toNat ≤ l.toNat then some (l - r) else none
  | .add lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    if l.toNat + r.toNat < 2 ^ width.bits then some (l + r) else none
  | .addSat lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return BitVec.ofNat width.bits (Nat.min (l.toNat + r.toNat) (2 ^ width.bits - 1))
  | .addWrap lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return BitVec.ofNat width.bits (l.toNat + r.toNat)
  | .subWrap lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return BitVec.ofNat width.bits (l.toNat + 2 ^ width.bits - r.toNat)
  | .mul lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    if l.toNat * r.toNat < 2 ^ width.bits then some (l * r) else none
  | .mulWrap lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return BitVec.ofNat width.bits (l.toNat * r.toNat)
  | .mulSat lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return BitVec.ofNat width.bits (Nat.min (l.toNat * r.toNat) (2 ^ width.bits - 1))
  | .div lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    if r.toNat == 0 then none else some (l / r)
  | .rem lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    if r.toNat == 0 then none else some (l % r)
  | .bitAnd lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return l &&& r
  | .bitOr lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return l ||| r
  | .bitXor lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return l ^^^ r
  | .shiftLeft lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return l <<< r.toNat
  | .shiftRight lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return l >>> r.toNat
  | .minVal lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return BitVec.ofNat width.bits (Nat.min l.toNat r.toNat)
  | .maxVal lhs rhs => do
    let l ← lhs.eval env
    let r ← rhs.eval env
    return BitVec.ofNat width.bits (Nat.max l.toNat r.toNat)

/-- Inline a helper body using scalar expressions for its formal parameters. -/
def Scalar.instantiate (arguments : Nat → Scalar width) : Scalar width → Scalar width
  | .local id => arguments id
  | .literal v => .literal v
  | .subSat lhs rhs => .subSat (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .sub lhs rhs => .sub (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .add lhs rhs => .add (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .addSat lhs rhs => .addSat (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .addWrap lhs rhs => .addWrap (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .subWrap lhs rhs => .subWrap (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .mul lhs rhs => .mul (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .mulWrap lhs rhs => .mulWrap (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .mulSat lhs rhs => .mulSat (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .div lhs rhs => .div (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .rem lhs rhs => .rem (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .bitAnd lhs rhs => .bitAnd (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .bitOr lhs rhs => .bitOr (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .bitXor lhs rhs => .bitXor (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .shiftLeft lhs rhs => .shiftLeft (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .shiftRight lhs rhs => .shiftRight (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .minVal lhs rhs => .minVal (lhs.instantiate arguments) (rhs.instantiate arguments)
  | .maxVal lhs rhs => .maxVal (lhs.instantiate arguments) (rhs.instantiate arguments)

theorem Scalar.instantiate_eval (body : Scalar width) (arguments : Nat → Scalar width)
    (caller callee : ScalarEnv width)
    (evaluated : ∀ id, (arguments id).eval caller = some (callee id)) :
    (body.instantiate arguments).eval caller = body.eval callee := by
  induction body with
  | «local» id => exact evaluated id
  | literal value => rfl
  | subSat lhs rhs ihL ihR => simp only [Scalar.instantiate, Scalar.eval, ihL, ihR]
  | sub lhs rhs ihL ihR => simp only [Scalar.instantiate, Scalar.eval, ihL, ihR]
  | add lhs rhs ihL ihR => simp only [Scalar.instantiate, Scalar.eval, ihL, ihR]
  | addSat lhs rhs ihL ihR => simp only [Scalar.instantiate, Scalar.eval, ihL, ihR]
  | addWrap lhs rhs ihL ihR | subWrap lhs rhs ihL ihR =>
    simp only [Scalar.instantiate, Scalar.eval, ihL, ihR]
  | mul lhs rhs ihL ihR | mulWrap lhs rhs ihL ihR | mulSat lhs rhs ihL ihR
  | div lhs rhs ihL ihR | rem lhs rhs ihL ihR
  | bitAnd lhs rhs ihL ihR | bitOr lhs rhs ihL ihR | bitXor lhs rhs ihL ihR
  | shiftLeft lhs rhs ihL ihR | shiftRight lhs rhs ihL ihR =>
    simp only [Scalar.instantiate, Scalar.eval, ihL, ihR]
  | minVal lhs rhs ihL ihR => simp only [Scalar.instantiate, Scalar.eval, ihL, ihR]
  | maxVal lhs rhs ihL ihR => simp only [Scalar.instantiate, Scalar.eval, ihL, ihR]

def Scalar.symbolic : Scalar width → LawExpr
  | .local id => .var id
  | .literal v => .const v.toNat
  | .subSat lhs rhs => .sub lhs.symbolic rhs.symbolic
  | .sub lhs rhs => .sub lhs.symbolic rhs.symbolic
  | .add lhs rhs => .add lhs.symbolic rhs.symbolic
  | .addSat lhs rhs => .min (.add lhs.symbolic rhs.symbolic) (.const (2 ^ width.bits - 1))
  | .addWrap lhs rhs => .wrap width.bits (.add lhs.symbolic rhs.symbolic)
  | .subWrap lhs rhs => .wrap width.bits
      (.sub (.add lhs.symbolic (.const (2 ^ width.bits))) rhs.symbolic)
  | .mul lhs rhs => .mul lhs.symbolic rhs.symbolic
  | .mulWrap lhs rhs => .wrap width.bits (.mul lhs.symbolic rhs.symbolic)
  | .mulSat lhs rhs => .min (.mul lhs.symbolic rhs.symbolic) (.const (2 ^ width.bits - 1))
  | .div lhs rhs => .div lhs.symbolic rhs.symbolic
  | .rem lhs rhs => .mod lhs.symbolic rhs.symbolic
  | .bitAnd lhs rhs => .bitAnd lhs.symbolic rhs.symbolic
  | .bitOr lhs rhs => .bitOr lhs.symbolic rhs.symbolic
  | .bitXor lhs rhs => .bitXor lhs.symbolic rhs.symbolic
  | .shiftLeft lhs rhs => .wrap width.bits (.shiftLeft lhs.symbolic rhs.symbolic)
  | .shiftRight lhs rhs => .wrap width.bits (.shiftRight lhs.symbolic rhs.symbolic)
  | .minVal lhs rhs => .min lhs.symbolic rhs.symbolic
  | .maxVal lhs rhs => .max lhs.symbolic rhs.symbolic

def Scalar.obligations : Scalar width → List LawProp
  | .local _ | .literal _ => []
  | .subSat lhs rhs | .addSat lhs rhs | .addWrap lhs rhs | .subWrap lhs rhs
  | .mulWrap lhs rhs | .mulSat lhs rhs
  | .bitAnd lhs rhs | .bitOr lhs rhs | .bitXor lhs rhs | .shiftLeft lhs rhs
  | .shiftRight lhs rhs | .minVal lhs rhs | .maxVal lhs rhs =>
    lhs.obligations ++ rhs.obligations
  | .sub lhs rhs =>
    .le rhs.symbolic lhs.symbolic :: (lhs.obligations ++ rhs.obligations)
  | .add lhs rhs =>
    .lt (.add lhs.symbolic rhs.symbolic) (.const (2 ^ width.bits)) ::
      (lhs.obligations ++ rhs.obligations)
  | .mul lhs rhs =>
    .lt (.mul lhs.symbolic rhs.symbolic) (.const (2 ^ width.bits)) ::
      (lhs.obligations ++ rhs.obligations)
  | .div lhs rhs | .rem lhs rhs =>
    .ne rhs.symbolic (.const 0) :: (lhs.obligations ++ rhs.obligations)

def ScalarEnv.logical (env : ScalarEnv width) : Env := fun id => (env id).toNat

theorem Scalar.symbolic_correct (e : Scalar width) (env : ScalarEnv width)
    (bounds : ∀ p ∈ e.obligations, p.Holds env.logical) :
    ∃ value, e.eval env = some value ∧ value.toNat = e.symbolic.eval env.logical := by
  induction e with
  | «local» id => exact ⟨env id, rfl, rfl⟩
  | literal v => exact ⟨v, rfl, rfl⟩
  | subSat lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p (List.mem_append_left _ hp))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p (List.mem_append_right _ hp))
    refine ⟨BitVec.ofNat width.bits (l.toNat - r.toNat), ?_, ?_⟩
    · simp [Scalar.eval, el, er]
    · simp only [BitVec.toNat_ofNat, Scalar.symbolic, LawExpr.eval, ← hl, ← hr]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) l.isLt)
  | sub lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p
      (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p
      (List.mem_cons_of_mem _ (List.mem_append_right _ hp)))
    have noUnderflow : r.toNat ≤ l.toNat := by
      rw [hl, hr]
      exact bounds _ (List.mem_cons_self ..)
    refine ⟨l - r, ?_, ?_⟩
    · simp [Scalar.eval, el, er, noUnderflow]
    · rw [BitVec.toNat_sub]
      have hLlt : l.toNat < 2 ^ width.bits := l.isLt
      have hSub : 2 ^ width.bits - r.toNat + l.toNat = 2 ^ width.bits + (l.toNat - r.toNat) := by
        omega
      rw [hSub, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) hLlt), hl, hr]
      rfl
  | add lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p
      (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p
      (List.mem_cons_of_mem _ (List.mem_append_right _ hp)))
    have fits : l.toNat + r.toNat < 2 ^ width.bits := by
      rw [hl, hr]
      exact bounds _ (List.mem_cons_self ..)
    refine ⟨l + r, ?_, ?_⟩
    · simp [Scalar.eval, el, er, fits]
    · rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits, hl, hr]
      rfl
  | addSat lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p (List.mem_append_left _ hp))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p (List.mem_append_right _ hp))
    refine ⟨BitVec.ofNat width.bits (Nat.min (l.toNat + r.toNat) (2 ^ width.bits - 1)), ?_, ?_⟩
    · simp [Scalar.eval, el, er]
    · simp only [BitVec.toNat_ofNat, Scalar.symbolic, LawExpr.eval, ← hl, ← hr]
      have hPowPos : 0 < 2 ^ width.bits := Nat.pow_pos (by decide : 0 < 2)
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right ..) (Nat.sub_lt hPowPos (by decide)))
  | addWrap lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p (List.mem_append_left _ hp))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p (List.mem_append_right _ hp))
    refine ⟨BitVec.ofNat width.bits (l.toNat + r.toNat), ?_, ?_⟩
    · simp [Scalar.eval, el, er]
    · simp [Scalar.symbolic, LawExpr.eval, ← hl, ← hr]
  | subWrap lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p (List.mem_append_left _ hp))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p (List.mem_append_right _ hp))
    refine ⟨BitVec.ofNat width.bits (l.toNat + 2 ^ width.bits - r.toNat), ?_, ?_⟩
    · simp [Scalar.eval, el, er]
    · simp [Scalar.symbolic, LawExpr.eval, ← hl, ← hr]
  | mul lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p
      (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p
      (List.mem_cons_of_mem _ (List.mem_append_right _ hp)))
    have fits : l.toNat * r.toNat < 2 ^ width.bits := by
      rw [hl, hr]
      exact bounds _ (List.mem_cons_self ..)
    refine ⟨l * r, ?_, ?_⟩
    · simp [Scalar.eval, el, er, fits]
    · rw [BitVec.toNat_mul, Nat.mod_eq_of_lt fits, hl, hr]
      rfl
  | mulWrap lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p (List.mem_append_left _ hp))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p (List.mem_append_right _ hp))
    refine ⟨BitVec.ofNat width.bits (l.toNat * r.toNat), ?_, ?_⟩
    · simp [Scalar.eval, el, er]
    · simp only [BitVec.toNat_ofNat, Scalar.symbolic, LawExpr.eval, ← hl, ← hr]
  | mulSat lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p (List.mem_append_left _ hp))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p (List.mem_append_right _ hp))
    refine ⟨BitVec.ofNat width.bits (Nat.min (l.toNat * r.toNat) (2 ^ width.bits - 1)), ?_, ?_⟩
    · simp [Scalar.eval, el, er]
    · simp only [BitVec.toNat_ofNat, Scalar.symbolic, LawExpr.eval, ← hl, ← hr]
      have hPowPos : 0 < 2 ^ width.bits := Nat.pow_pos (by decide : 0 < 2)
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right ..) (Nat.sub_lt hPowPos (by decide)))
  | div lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p
      (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p
      (List.mem_cons_of_mem _ (List.mem_append_right _ hp)))
    have nz : r.toNat ≠ 0 := by
      rw [hr]
      exact (bounds _ (List.mem_cons_self ..))
    refine ⟨l / r, ?_, ?_⟩
    · simp [Scalar.eval, el, er, nz]
    · simp [Scalar.symbolic, LawExpr.eval, ← hl, ← hr, BitVec.toNat_udiv]
  | rem lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p
      (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p
      (List.mem_cons_of_mem _ (List.mem_append_right _ hp)))
    have nz : r.toNat ≠ 0 := by
      rw [hr]
      exact (bounds _ (List.mem_cons_self ..))
    refine ⟨l % r, ?_, ?_⟩
    · simp [Scalar.eval, el, er, nz]
    · simp [Scalar.symbolic, LawExpr.eval, ← hl, ← hr, BitVec.toNat_umod]
  | bitAnd lhs rhs ihL ihR | bitOr lhs rhs ihL ihR | bitXor lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p (List.mem_append_left _ hp))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p (List.mem_append_right _ hp))
    simp [Scalar.eval, Scalar.symbolic, LawExpr.eval, el, er, hl, hr]
  | shiftLeft lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p (List.mem_append_left _ hp))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p (List.mem_append_right _ hp))
    simp [Scalar.eval, Scalar.symbolic, LawExpr.eval, el, er, hl, hr,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  | shiftRight lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p (List.mem_append_left _ hp))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p (List.mem_append_right _ hp))
    refine ⟨l >>> r.toNat, ?_, ?_⟩
    · simp [Scalar.eval, el, er]
    · rw [BitVec.toNat_ushiftRight]
      simp only [Scalar.symbolic, LawExpr.eval, Nat.shiftRight_eq_div_pow]
      rw [← hl, ← hr]
      exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) l.isLt)).symm
  | minVal lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p (List.mem_append_left _ hp))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p (List.mem_append_right _ hp))
    refine ⟨BitVec.ofNat width.bits (Nat.min l.toNat r.toNat), ?_, ?_⟩
    · simp [Scalar.eval, el, er]
    · simp only [BitVec.toNat_ofNat, Scalar.symbolic, LawExpr.eval, ← hl, ← hr]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left ..) l.isLt)
  | maxVal lhs rhs ihL ihR =>
    obtain ⟨l, el, hl⟩ := ihL (fun p hp => bounds p (List.mem_append_left _ hp))
    obtain ⟨r, er, hr⟩ := ihR (fun p hp => bounds p (List.mem_append_right _ hp))
    refine ⟨BitVec.ofNat width.bits (Nat.max l.toNat r.toNat), ?_, ?_⟩
    · simp [Scalar.eval, el, er]
    · simp only [BitVec.toNat_ofNat, Scalar.symbolic, LawExpr.eval, ← hl, ← hr]
      exact Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨l.isLt, r.isLt⟩)

def Scalar.check (e : Scalar width) (facts : List LawProp) : Bool :=
  e.obligations.all (provePoint facts)

theorem Scalar.check_sound (e : Scalar width) (facts : List LawProp)
    (env : ScalarEnv width) (accepted : e.check facts = true)
    (valid : ∀ p ∈ facts, p.Holds env.logical) :
    ∃ value, e.eval env = some value ∧ value.toNat = e.symbolic.eval env.logical := by
  apply e.symbolic_correct
  intro p hp
  exact provePoint_sound facts p env.logical (List.all_eq_true.mp accepted p hp) valid

/-- The comparison tag is shared by the runtime interpretation and the
    symbolic obligation. -/
inductive Comparison where
  | eq | ne | lt | le
  deriving DecidableEq, Repr

def Comparison.symbolic : Comparison → LawExpr → LawExpr → LawProp
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le

def Comparison.Holds : Comparison → Nat → Nat → Prop
  | .eq => Eq
  | .ne => Ne
  | .lt => LT.lt
  | .le => LE.le

theorem Comparison.symbolic_holds (op : Comparison) (lhs rhs : LawExpr) (env : Env) :
    (op.symbolic lhs rhs).Holds env ↔ op.Holds (lhs.eval env) (rhs.eval env) := by
  cases op <;> rfl

def checkComparison (op : Comparison) (lhs rhs : Scalar width) (facts : List LawProp) : Bool :=
  lhs.check facts && rhs.check facts && provePoint facts (op.symbolic lhs.symbolic rhs.symbolic)

theorem checkComparison_sound (op : Comparison) (lhs rhs : Scalar width)
    (facts : List LawProp) (env : ScalarEnv width)
    (accepted : checkComparison op lhs rhs facts = true)
    (valid : ∀ p ∈ facts, p.Holds env.logical) :
    ∃ l r, lhs.eval env = some l ∧ rhs.eval env = some r ∧ op.Holds l.toNat r.toNat := by
  simp only [checkComparison, Bool.and_eq_true] at accepted
  obtain ⟨l, el, hl⟩ := lhs.check_sound facts env accepted.1.1 valid
  obtain ⟨r, er, hr⟩ := rhs.check_sound facts env accepted.1.2 valid
  refine ⟨l, r, el, er, ?_⟩
  rw [hl, hr]
  exact (op.symbolic_holds _ _ _).mp (provePoint_sound facts _ _ accepted.2 valid)

private def max32 : Scalar .u32 := .literal (BitVec.ofNat 32 4294967295)
private def one32 : Scalar .u32 := .literal (BitVec.ofNat 32 1)
private def zero32 : Scalar .u32 := .literal (BitVec.ofNat 32 0)

example : checkComparison .eq (.subSat zero32 max32) zero32 [] = true := by decide
example : (Scalar.add max32 one32).check [] = false := by decide
example : checkComparison .eq (.add zero32 max32) max32 [] = true := by decide
private def max8 : Scalar .u8 := .literal (BitVec.ofNat 8 255)
private def one8 : Scalar .u8 := .literal (BitVec.ofNat 8 1)
private def two8 : Scalar .u8 := .literal (BitVec.ofNat 8 2)

example : (Scalar.mulWrap max8 two8).eval (fun _ => 0) = some (BitVec.ofNat 8 254) := by rfl
example : (Scalar.subWrap (.literal 0) one8).eval (fun _ => 0) = some (BitVec.ofNat 8 255) := by rfl
example : (Scalar.div one8 (.literal 0)).check [] = false := by decide
example : (Scalar.bitXor max8 one8).eval (fun _ => 0) = some (BitVec.ofNat 8 254) := by rfl
example : (Scalar.shiftLeft one8 two8).eval (fun _ => 0) = some (BitVec.ofNat 8 4) := by rfl

def castWidthChecked? (src dst : Width) (val : Nat) : Option Nat :=
  match src, dst with
  | .float sk, .float dk =>
    some (Aethel.StrictFloat.convert sk dk (BitVec.ofNat sk.format.numBits val)).toNat
  | .float sk, _ =>
    let lo : Int := if dst.isSigned then -(2 ^ (dst.bits - 1) : Int) else 0
    let hi : Int := if dst.isSigned then (2 ^ (dst.bits - 1) : Int) - 1 else (2 ^ dst.bits : Int) - 1
    (Aethel.StrictFloat.toInt? sk lo hi (BitVec.ofNat sk.format.numBits val)).map fun n =>
      (BitVec.ofInt dst.bits n).toNat
  | _, .float dk =>
    let n : Int := if src.isSigned then signedInterpret src.bits val else Int.ofNat val
    some (Aethel.StrictFloat.ofInt dk n).toNat
  | _, _ =>
    some (val % 2 ^ dst.bits)

def castWidthValue (src dst : Width) (val : Nat) : Nat :=
  (castWidthChecked? src dst val).getD 0

theorem castWidthValue_of_checked (src dst : Width) (val result : Nat)
    (h : castWidthChecked? src dst val = some result) : castWidthValue src dst val = result := by
  simp [castWidthValue, h]

theorem castWidthValue_lt (src dst : Width) (val : Nat) :
    castWidthValue src dst val < 2 ^ dst.bits := by
  unfold castWidthValue castWidthChecked?
  have hPowPos : 0 < 2 ^ dst.bits := Nat.pow_pos (by decide)
  cases src <;> cases dst <;> simp only [Option.getD_some]
  all_goals
    try exact Nat.mod_lt _ hPowPos
    try exact BitVec.isLt _
    try
      cases Aethel.StrictFloat.toInt? _ _ _ _ with
      | none => exact hPowPos
      | some n => exact BitVec.isLt _

def floatBinValue (kind : Aethel.StrictFloat.Kind) (op : Aethel.StrictFloat.BinOp)
    (lhs rhs : Nat) : Nat :=
  Aethel.StrictFloat.evalNat kind op lhs rhs

theorem floatBinValue_lt (kind : Aethel.StrictFloat.Kind) (op : Aethel.StrictFloat.BinOp)
    (lhs rhs : Nat) :
    floatBinValue kind op lhs rhs < 2 ^ (Width.float kind).bits := by
  exact Aethel.StrictFloat.evalNat_lt kind op lhs rhs

theorem floatBinValue_spec (kind : Aethel.StrictFloat.Kind) (op : Aethel.StrictFloat.BinOp)
    (lhs rhs : Nat) :
    floatBinValue kind op lhs rhs =
      (Aethel.StrictFloat.eval kind op
        (BitVec.ofNat kind.format.numBits lhs)
        (BitVec.ofNat kind.format.numBits rhs)).toNat := rfl

/-- Failed float-to-integer conversions remain explicit at the checked boundary. -/
example : castWidthChecked? .f32 .u8 0x43800000 = none := by decide
example : castWidthChecked? .f32 .u8 0x7fc00000 = none := by decide
example : castWidthChecked? .f32 .u8 0x7f800000 = none := by decide
example : castWidthChecked? .f32 .u8 0xbf800000 = none := by decide
example : castWidthChecked? .f32 .u8 0x80000000 = some 0 := by decide

end Aethel.PointLaws

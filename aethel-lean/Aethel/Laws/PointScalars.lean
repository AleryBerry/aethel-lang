import Aethel.Laws.PointLaws

namespace Aethel.PointLaws

open LawAutoProver

inductive Width where
  | u8 | u16 | u32
  deriving DecidableEq, Repr

def Width.bits : Width → Nat
  | .u8 => 8
  | .u16 => 16
  | .u32 => 32

/-- Scalar expressions are homogeneous. The source elaborator must check each
    variable occurrence against its declaration before constructing an expression. -/
inductive Scalar (width : Width) where
  | local (id : Nat)
  | literal (value : BitVec width.bits)
  | subSat (lhs rhs : Scalar width)
  | sub (lhs rhs : Scalar width)
  | add (lhs rhs : Scalar width)
  | addSat (lhs rhs : Scalar width)
  | minVal (lhs rhs : Scalar width)
  | maxVal (lhs rhs : Scalar width)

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
  | minVal lhs rhs ihL ihR => simp only [Scalar.instantiate, Scalar.eval, ihL, ihR]
  | maxVal lhs rhs ihL ihR => simp only [Scalar.instantiate, Scalar.eval, ihL, ihR]

def Scalar.symbolic : Scalar width → LawExpr
  | .local id => .var id
  | .literal v => .const v.toNat
  | .subSat lhs rhs => .sub lhs.symbolic rhs.symbolic
  | .sub lhs rhs => .sub lhs.symbolic rhs.symbolic
  | .add lhs rhs => .add lhs.symbolic rhs.symbolic
  | .addSat lhs rhs => .min (.add lhs.symbolic rhs.symbolic) (.const (2 ^ width.bits - 1))
  | .minVal lhs rhs => .min lhs.symbolic rhs.symbolic
  | .maxVal lhs rhs => .max lhs.symbolic rhs.symbolic

def Scalar.obligations : Scalar width → List LawProp
  | .local _ | .literal _ => []
  | .subSat lhs rhs | .addSat lhs rhs | .minVal lhs rhs | .maxVal lhs rhs =>
    lhs.obligations ++ rhs.obligations
  | .sub lhs rhs =>
    .le rhs.symbolic lhs.symbolic :: (lhs.obligations ++ rhs.obligations)
  | .add lhs rhs =>
    .lt (.add lhs.symbolic rhs.symbolic) (.const (2 ^ width.bits)) ::
      (lhs.obligations ++ rhs.obligations)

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

end Aethel.PointLaws

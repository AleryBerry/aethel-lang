import Std

namespace Aethel.LawAutoProver

/-!
## Tier 2 — Automated Symbolic Decision & Proof Synthesis Engine

Translates quantitative and relational constitutional laws over natural numbers into a
checked AST, normalizes expressions into canonical multi-variable linear forms, proves
equalities/inequalities/implications structurally, and searches for symbolic counterexamples.
-/

inductive LawExpr where
  | var (id : Nat)
  | const (n : Nat)
  | add (a b : LawExpr)
  | sub (a b : LawExpr)
  | mulConst (c : Nat) (e : LawExpr)
  | mul (a b : LawExpr)
  | div (a b : LawExpr)
  | mod (a b : LawExpr)
  | bitAnd (a b : LawExpr)
  | bitOr (a b : LawExpr)
  | bitXor (a b : LawExpr)
  | shiftLeft (a b : LawExpr)
  | shiftRight (a b : LawExpr)
  | wrap (bits : Nat) (e : LawExpr)
  | min (a b : LawExpr)
  | max (a b : LawExpr)
  deriving Repr, DecidableEq

inductive LawProp where
  | tt
  | ff
  | eq (a b : LawExpr)
  | ne (a b : LawExpr)
  | le (a b : LawExpr)
  | lt (a b : LawExpr)
  | not (p : LawProp)
  | and (p q : LawProp)
  | or (p q : LawProp)
  | imp (p q : LawProp)
  deriving Repr, DecidableEq

def LawExpr.eval (env : Nat → Nat) : LawExpr → Nat
  | .var id => env id
  | .const n => n
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mulConst c e => c * e.eval env
  | .mul a b => a.eval env * b.eval env
  | .div a b => a.eval env / b.eval env
  | .mod a b => a.eval env % b.eval env
  | .bitAnd a b => Nat.land (a.eval env) (b.eval env)
  | .bitOr a b => Nat.lor (a.eval env) (b.eval env)
  | .bitXor a b => Nat.xor (a.eval env) (b.eval env)
  | .shiftLeft a b => (a.eval env) * 2 ^ b.eval env
  | .shiftRight a b => a.eval env / 2 ^ b.eval env
  | .wrap bits e => (e.eval env) % 2 ^ bits
  | .min a b => Nat.min (a.eval env) (b.eval env)
  | .max a b => Nat.max (a.eval env) (b.eval env)

/-- Independent mathematical semantics of symbolic constitutional laws. -/
def LawProp.Holds (env : Nat → Nat) : LawProp → Prop
  | .tt => True
  | .ff => False
  | .eq a b => a.eval env = b.eval env
  | .ne a b => a.eval env ≠ b.eval env
  | .le a b => a.eval env ≤ b.eval env
  | .lt a b => a.eval env < b.eval env
  | .not p => ¬ p.Holds env
  | .and p q => p.Holds env ∧ q.Holds env
  | .or p q => p.Holds env ∨ q.Holds env
  | .imp p q => p.Holds env → q.Holds env

def LawProp.evalBool (env : Nat → Nat) : LawProp → Bool
  | .tt => true
  | .ff => false
  | .eq a b => decide (a.eval env = b.eval env)
  | .ne a b => decide (a.eval env ≠ b.eval env)
  | .le a b => decide (a.eval env ≤ b.eval env)
  | .lt a b => decide (a.eval env < b.eval env)
  | .not p => !p.evalBool env
  | .and p q => p.evalBool env && q.evalBool env
  | .or p q => p.evalBool env || q.evalBool env
  | .imp p q => !p.evalBool env || q.evalBool env

theorem LawProp.evalBool_eq_true_iff (env : Nat → Nat) (p : LawProp) :
    p.evalBool env = true ↔ p.Holds env := by
  induction p with
  | tt => simp [evalBool, Holds]
  | ff => simp [evalBool, Holds]
  | eq a b => simp [evalBool, Holds]
  | ne a b => simp [evalBool, Holds]
  | le a b => simp [evalBool, Holds]
  | lt a b => simp [evalBool, Holds]
  | not p ih => simp only [evalBool, Holds, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih]
  | and p q ihp ihq => simp [evalBool, Holds, ihp, ihq]
  | or p q ihp ihq => simp [evalBool, Holds, ihp, ihq]
  | imp p q ihp ihq =>
    simp only [evalBool, Holds, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, ihp, ihq]
    by_cases hp : p.Holds env <;> simp [hp]

theorem LawProp.evalBool_eq_false_iff (env : Nat → Nat) (p : LawProp) :
    p.evalBool env = false ↔ ¬ p.Holds env := by
  rw [Bool.eq_false_iff, ne_eq, LawProp.evalBool_eq_true_iff]

/-- Canonical multi-variable linear form `const + Σ (c_i * x_{v_i})` sorted by `v_i`. -/
structure LinearForm where
  const : Nat
  terms : List (Nat × Nat)
  deriving Repr, DecidableEq

def evalTerms (env : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (v, c) :: rest => c * env v + evalTerms env rest

def LinearForm.eval (env : Nat → Nat) (lf : LinearForm) : Nat :=
  lf.const + evalTerms env lf.terms

def insertTerm (v : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, xs => xs
  | c + 1, [] => [(v, c + 1)]
  | c + 1, (v', c') :: rest =>
    if v < v' then (v, c + 1) :: (v', c') :: rest
    else if v = v' then (v', (c + 1) + c') :: rest
    else (v', c') :: insertTerm v (c + 1) rest

theorem evalTerms_insertTerm (env : Nat → Nat) (v c : Nat) (xs : List (Nat × Nat)) :
    evalTerms env (insertTerm v c xs) = c * env v + evalTerms env xs := by
  cases c with
  | zero => simp [insertTerm]
  | succ c =>
    induction xs with
    | nil => simp [insertTerm, evalTerms]
    | cons p rest ih =>
      obtain ⟨v', c'⟩ := p
      dsimp [insertTerm]
      by_cases hLt : v < v'
      · simp [hLt, evalTerms]
      · by_cases hEq : v = v'
        · subst hEq
          simp only [hLt, ↓reduceIte, evalTerms]
          rw [Nat.add_mul]
          omega
        · simp only [hLt, hEq, ↓reduceIte, evalTerms]
          rw [ih]
          omega

def mergeTerms : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ys => ys
  | (v, c) :: xs, ys => mergeTerms xs (insertTerm v c ys)

theorem evalTerms_mergeTerms (env : Nat → Nat) (xs ys : List (Nat × Nat)) :
    evalTerms env (mergeTerms xs ys) = evalTerms env xs + evalTerms env ys := by
  induction xs generalizing ys with
  | nil => simp [mergeTerms, evalTerms]
  | cons p xs ih =>
    obtain ⟨v, c⟩ := p
    simp only [mergeTerms, ih, evalTerms_insertTerm, evalTerms]
    omega

def scaleTerms : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _ => []
  | _, [] => []
  | c + 1, (v, k) :: rest => (v, (c + 1) * k) :: scaleTerms (c + 1) rest

theorem evalTerms_scaleTerms (env : Nat → Nat) (c : Nat) (xs : List (Nat × Nat)) :
    evalTerms env (scaleTerms c xs) = c * evalTerms env xs := by
  cases c with
  | zero => simp [scaleTerms, evalTerms]
  | succ c =>
    induction xs with
    | nil => simp [scaleTerms, evalTerms]
    | cons p rest ih =>
      obtain ⟨v, k⟩ := p
      simp only [scaleTerms, evalTerms, ih, Nat.mul_add, Nat.mul_assoc]

def LinearForm.add (a b : LinearForm) : LinearForm :=
  ⟨a.const + b.const, mergeTerms a.terms b.terms⟩

def LinearForm.scale (c : Nat) (lf : LinearForm) : LinearForm :=
  ⟨c * lf.const, scaleTerms c lf.terms⟩

def LawExpr.toLinear : LawExpr → Option LinearForm
  | .const n => some ⟨n, []⟩
  | .var v => some ⟨0, [(v, 1)]⟩
  | .add a b => do
    let la ← a.toLinear
    let lb ← b.toLinear
    return la.add lb
  | .mulConst 0 _ => some ⟨0, []⟩
  | .mulConst c e => (e.toLinear).map (·.scale c)
  | _ => none

theorem LawExpr.toLinear_sound (env : Nat → Nat) {e : LawExpr} {lf : LinearForm}
    (hLin : e.toLinear = some lf) :
    lf.eval env = e.eval env := by
  induction e generalizing lf with
  | const n =>
    simp only [toLinear, Option.some.injEq] at hLin
    subst hLin
    simp [LinearForm.eval, evalTerms, eval]
  | var v =>
    simp only [toLinear, Option.some.injEq] at hLin
    subst hLin
    simp [LinearForm.eval, evalTerms, eval]
  | add a b iha ihb =>
    simp only [toLinear, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hLin
    obtain ⟨la, ha, lb, hb, rfl⟩ := hLin
    simp only [LinearForm.eval, LinearForm.add, evalTerms_mergeTerms, eval]
    have haE := iha ha
    have hbE := ihb hb
    simp only [LinearForm.eval] at haE hbE
    omega
  | mulConst c e ihe =>
    cases c with
    | zero =>
      simp only [toLinear, Option.some.injEq] at hLin
      subst hLin
      simp [LinearForm.eval, evalTerms, eval]
    | succ c =>
      simp only [toLinear, Option.map_eq_some_iff] at hLin
      obtain ⟨le, hle, rfl⟩ := hLin
      simp only [LinearForm.eval, LinearForm.scale, evalTerms_scaleTerms, eval]
      have hE := ihe hle
      simp only [LinearForm.eval] at hE
      rw [← hE, Nat.mul_add]
  | sub _ _ => cases hLin
  | mul _ _ | div _ _ | mod _ _ | bitAnd _ _ | bitOr _ _ | bitXor _ _
  | shiftLeft _ _ | shiftRight _ _ | wrap _ _ => cases hLin
  | min _ _ => cases hLin
  | max _ _ => cases hLin

/-- Structural comparison on sorted `Nat × Nat` coefficient lists: verifies pointwise
term-by-term dominance `xs ≤ ys` while structurally decreasing on `ys`. -/
def termsSubLe (xs : List (Nat × Nat)) : List (Nat × Nat) → Bool
  | [] => xs.isEmpty
  | (v2, c2) :: ys' =>
    match xs with
    | [] => true
    | (v1, c1) :: xs' =>
      if v1 == v2 then decide (c1 ≤ c2) && termsSubLe xs' ys'
      else if v2 < v1 then termsSubLe xs ys'
      else false

theorem termsSubLe_sound (env : Nat → Nat) (xs ys : List (Nat × Nat))
    (h : termsSubLe xs ys = true) :
    evalTerms env xs ≤ evalTerms env ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [evalTerms]
    | cons _ _ => simp [termsSubLe] at h
  | cons p2 ys' ih =>
    obtain ⟨v2, c2⟩ := p2
    cases xs with
    | nil => simp [evalTerms]
    | cons p1 xs' =>
      obtain ⟨v1, c1⟩ := p1
      dsimp [termsSubLe] at h
      by_cases hEq : v1 = v2
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        have hRest := ih xs' h.2
        have hCoeff : c1 * env v1 ≤ c2 * env v1 := Nat.mul_le_mul_right (env v1) h.1
        simp only [evalTerms]
        omega
      · have hBeqFalse : (v1 == v2) = false := beq_false_of_ne hEq
        simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hLt : v2 < v1
        · simp only [hLt, ↓reduceIte] at h
          have hRest := ih ((v1, c1) :: xs') h
          simp only [evalTerms] at hRest ⊢
          omega
        · simp only [hLt, ↓reduceIte] at h
          cases h

private def normAdd (x y : LawExpr) : LawExpr :=
  match x, y with
  | .const a, .const b => .const (a + b)
  | .const 0, b => b
  | a, .const 0 => a
  | a, b => .add a b

private theorem normAdd_eval (env : Nat → Nat) (x y : LawExpr) :
    (normAdd x y).eval env = x.eval env + y.eval env := by
  cases x with
  | const a =>
    cases a <;> cases y <;> simp [normAdd, LawExpr.eval]
  | _ =>
    cases y with
    | const b => cases b <;> simp [normAdd, LawExpr.eval]
    | _ => rfl

private def normSub (x y : LawExpr) : LawExpr :=
  if x == y then .const 0
  else match x, y with
  | .const a, .const b => .const (a - b)
  | .const 0, _ => .const 0
  | a, .const 0 => a
  | a, b => .sub a b

private theorem normSub_eval (env : Nat → Nat) (x y : LawExpr) :
    (normSub x y).eval env = x.eval env - y.eval env := by
  dsimp [normSub]
  by_cases hEq : (x == y) = true
  · have hEq' := beq_iff_eq.mp hEq
    subst hEq'
    simp [LawExpr.eval]
  · simp only [hEq]
    cases x with
    | const a =>
      cases y with
      | const b => rfl
      | _ => cases a <;> simp [LawExpr.eval]
    | _ =>
      cases y with
      | const b => cases b <;> simp [LawExpr.eval]
      | _ => rfl

private def normMul (c : Nat) (x : LawExpr) : LawExpr :=
  match c, x with
  | 0, _ => .const 0
  | 1, a => a
  | k, .const n => .const (k * n)
  | k, a => .mulConst k a

private theorem normMul_eval (env : Nat → Nat) (c : Nat) (x : LawExpr) :
    (normMul c x).eval env = c * x.eval env := by
  cases c with
  | zero => simp [normMul, LawExpr.eval]
  | succ c =>
    cases c with
    | zero => simp [normMul]
    | succ c =>
      cases x <;> simp [normMul, LawExpr.eval]

private def normMin (x y : LawExpr) : LawExpr :=
  if x == y then x
  else match x, y with
  | .const a, .const b => .const (Nat.min a b)
  | a, b => .min a b

private theorem normMin_eval (env : Nat → Nat) (x y : LawExpr) :
    (normMin x y).eval env = Nat.min (x.eval env) (y.eval env) := by
  dsimp [normMin]
  by_cases hEq : (x == y) = true
  · have hEq' := beq_iff_eq.mp hEq
    subst hEq'
    simp
  · simp only [hEq]
    cases x <;> cases y <;> rfl

private def normMax (x y : LawExpr) : LawExpr :=
  if x == y then x
  else match x, y with
  | .const a, .const b => .const (Nat.max a b)
  | a, b => .max a b

private theorem normMax_eval (env : Nat → Nat) (x y : LawExpr) :
    (normMax x y).eval env = Nat.max (x.eval env) (y.eval env) := by
  dsimp [normMax]
  by_cases hEq : (x == y) = true
  · have hEq' := beq_iff_eq.mp hEq
    subst hEq'
    simp
  · simp only [hEq]
    cases x <;> cases y <;> rfl

private def foldBinary (f : Nat → Nat → Nat) (make : LawExpr → LawExpr → LawExpr)
    (a b : LawExpr) : LawExpr :=
  match a, b with
  | .const x, .const y => .const (f x y)
  | _, _ => make a b

private theorem foldBinary_eval (env : Nat → Nat) (f : Nat → Nat → Nat)
    (make : LawExpr → LawExpr → LawExpr)
    (makeEval : ∀ a b, (make a b).eval env = f (a.eval env) (b.eval env))
    (a b : LawExpr) : (foldBinary f make a b).eval env = f (a.eval env) (b.eval env) := by
  cases a <;> cases b <;> simp [foldBinary, LawExpr.eval, makeEval]

private def normWrap (bits : Nat) (e : LawExpr) : LawExpr :=
  match e with
  | .const n => .const (n % 2 ^ bits)
  | _ => .wrap bits e

private theorem normWrap_eval (env : Nat → Nat) (bits : Nat) (e : LawExpr) :
    (normWrap bits e).eval env = e.eval env % 2 ^ bits := by
  cases e <;> simp [normWrap, LawExpr.eval]

def normalizeExpr : LawExpr → LawExpr
  | .var id => .var id
  | .const n => .const n
  | .add a b => normAdd (normalizeExpr a) (normalizeExpr b)
  | .sub a b => normSub (normalizeExpr a) (normalizeExpr b)
  | .mulConst c e => normMul c (normalizeExpr e)
  | .mul a b => foldBinary Nat.mul .mul (normalizeExpr a) (normalizeExpr b)
  | .div a b => foldBinary (fun x y => x / y) .div (normalizeExpr a) (normalizeExpr b)
  | .mod a b => foldBinary (fun x y => x % y) .mod (normalizeExpr a) (normalizeExpr b)
  | .bitAnd a b => foldBinary Nat.land .bitAnd (normalizeExpr a) (normalizeExpr b)
  | .bitOr a b => foldBinary Nat.lor .bitOr (normalizeExpr a) (normalizeExpr b)
  | .bitXor a b => foldBinary Nat.xor .bitXor (normalizeExpr a) (normalizeExpr b)
  | .shiftLeft a b => foldBinary (fun x y => x * 2 ^ y) .shiftLeft (normalizeExpr a) (normalizeExpr b)
  | .shiftRight a b => foldBinary (fun x y => x / 2 ^ y) .shiftRight (normalizeExpr a) (normalizeExpr b)
  | .wrap bits e => normWrap bits (normalizeExpr e)
  | .min a b => normMin (normalizeExpr a) (normalizeExpr b)
  | .max a b => normMax (normalizeExpr a) (normalizeExpr b)


theorem normalizeExpr_sound (env : Nat → Nat) (e : LawExpr) :
    (normalizeExpr e).eval env = e.eval env := by
  induction e with
  | var _ => rfl
  | const _ => rfl
  | add a b iha ihb => simp [normalizeExpr, normAdd_eval, LawExpr.eval, iha, ihb]
  | sub a b iha ihb => simp [normalizeExpr, normSub_eval, LawExpr.eval, iha, ihb]
  | mulConst c e ihe => simp [normalizeExpr, normMul_eval, LawExpr.eval, ihe]
  | mul a b iha ihb =>
    change (foldBinary Nat.mul LawExpr.mul (normalizeExpr a) (normalizeExpr b)).eval env = _
    rw [foldBinary_eval env Nat.mul LawExpr.mul (by intro x y; rfl)]
    simp [LawExpr.eval, iha, ihb]
  | div a b iha ihb =>
    change (foldBinary (fun x y => x / y) LawExpr.div (normalizeExpr a) (normalizeExpr b)).eval env = _
    rw [foldBinary_eval env (fun x y => x / y) LawExpr.div (by intro x y; rfl)]
    simp [LawExpr.eval, iha, ihb]
  | mod a b iha ihb =>
    change (foldBinary (fun x y => x % y) LawExpr.mod (normalizeExpr a) (normalizeExpr b)).eval env = _
    rw [foldBinary_eval env (fun x y => x % y) LawExpr.mod (by intro x y; rfl)]
    simp [LawExpr.eval, iha, ihb]
  | bitAnd a b iha ihb =>
    change (foldBinary Nat.land LawExpr.bitAnd (normalizeExpr a) (normalizeExpr b)).eval env = _
    rw [foldBinary_eval env Nat.land LawExpr.bitAnd (by intro x y; rfl)]
    simp [LawExpr.eval, iha, ihb]
  | bitOr a b iha ihb =>
    change (foldBinary Nat.lor LawExpr.bitOr (normalizeExpr a) (normalizeExpr b)).eval env = _
    rw [foldBinary_eval env Nat.lor LawExpr.bitOr (by intro x y; rfl)]
    simp [LawExpr.eval, iha, ihb]
  | bitXor a b iha ihb =>
    change (foldBinary Nat.xor LawExpr.bitXor (normalizeExpr a) (normalizeExpr b)).eval env = _
    rw [foldBinary_eval env Nat.xor LawExpr.bitXor (by intro x y; rfl)]
    simp [LawExpr.eval, iha, ihb]
  | shiftLeft a b iha ihb =>
    let f := fun x y => x * 2 ^ y
    change (foldBinary f LawExpr.shiftLeft (normalizeExpr a) (normalizeExpr b)).eval env = _
    rw [foldBinary_eval env f LawExpr.shiftLeft (by intro x y; rfl)]
    simp [LawExpr.eval, f, iha, ihb]
  | shiftRight a b iha ihb =>
    let f := fun x y => x / 2 ^ y
    change (foldBinary f LawExpr.shiftRight (normalizeExpr a) (normalizeExpr b)).eval env = _
    rw [foldBinary_eval env f LawExpr.shiftRight (by intro x y; rfl)]
    simp [LawExpr.eval, f, iha, ihb]
  | wrap bits e ihe =>
    change (normWrap bits (normalizeExpr e)).eval env = _
    rw [normWrap_eval]
    simp [LawExpr.eval, ihe]
  | min a b iha ihb => simp [normalizeExpr, normMin_eval, LawExpr.eval, iha, ihb]
  | max a b iha ihb => simp [normalizeExpr, normMax_eval, LawExpr.eval, iha, ihb]

/-! ### Compositional polynomial normalization

`polyNormalize` expands the `+`/`*` fragment to a sorted list of sorted
monomials. Repeated monomials encode coefficients, so the representation does
not need a separate coefficient-combining operation. Every other operation is
kept as an opaque atom (after the existing semantics-preserving local
normalization). This lets the checker normalize algebra around unsupported
operations without assigning those operations any extra algebraic laws.
-/

abbrev Monomial := List LawExpr
abbrev Polynomial := List Monomial

private def exprCompare : LawExpr → LawExpr → Ordering
  | .var x, b => match b with | .var y => compare x y | _ => .lt
  | .const x, b => match b with
      | .var _ => .gt | .const y => compare x y | _ => .lt
  | .add a₁ a₂, b => match b with
      | .var _ | .const _ => .gt
      | .add b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .lt
  | .sub a₁ a₂, b => match b with
      | .var _ | .const _ | .add _ _ => .gt
      | .sub b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .lt
  | .mulConst c₁ e₁, b => match b with
      | .var _ | .const _ | .add _ _ | .sub _ _ => .gt
      | .mulConst c₂ e₂ => match compare c₁ c₂ with | .eq => exprCompare e₁ e₂ | o => o
      | _ => .lt
  | .mul a₁ a₂, b => match b with
      | .var _ | .const _ | .add _ _ | .sub _ _ | .mulConst _ _ => .gt
      | .mul b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .lt
  | .div a₁ a₂, b => match b with
      | .var _ | .const _ | .add _ _ | .sub _ _ | .mulConst _ _ | .mul _ _ => .gt
      | .div b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .lt
  | .mod a₁ a₂, b => match b with
      | .var _ | .const _ | .add _ _ | .sub _ _ | .mulConst _ _ | .mul _ _ | .div _ _ => .gt
      | .mod b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .lt
  | .bitAnd a₁ a₂, b => match b with
      | .var _ | .const _ | .add _ _ | .sub _ _ | .mulConst _ _ | .mul _ _ | .div _ _ | .mod _ _ => .gt
      | .bitAnd b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .lt
  | .bitOr a₁ a₂, b => match b with
      | .var _ | .const _ | .add _ _ | .sub _ _ | .mulConst _ _ | .mul _ _ | .div _ _ | .mod _ _ | .bitAnd _ _ => .gt
      | .bitOr b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .lt
  | .bitXor a₁ a₂, b => match b with
      | .var _ | .const _ | .add _ _ | .sub _ _ | .mulConst _ _ | .mul _ _ | .div _ _ | .mod _ _ | .bitAnd _ _ | .bitOr _ _ => .gt
      | .bitXor b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .lt
  | .shiftLeft a₁ a₂, b => match b with
      | .var _ | .const _ | .add _ _ | .sub _ _ | .mulConst _ _ | .mul _ _ | .div _ _ | .mod _ _ | .bitAnd _ _ | .bitOr _ _ | .bitXor _ _ => .gt
      | .shiftLeft b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .lt
  | .shiftRight a₁ a₂, b => match b with
      | .var _ | .const _ | .add _ _ | .sub _ _ | .mulConst _ _ | .mul _ _ | .div _ _ | .mod _ _ | .bitAnd _ _ | .bitOr _ _ | .bitXor _ _ | .shiftLeft _ _ => .gt
      | .shiftRight b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .lt
  | .wrap k₁ e₁, b => match b with
      | .var _ | .const _ | .add _ _ | .sub _ _ | .mulConst _ _ | .mul _ _ | .div _ _ | .mod _ _ | .bitAnd _ _ | .bitOr _ _ | .bitXor _ _ | .shiftLeft _ _ | .shiftRight _ _ => .gt
      | .wrap k₂ e₂ => match compare k₁ k₂ with | .eq => exprCompare e₁ e₂ | o => o
      | _ => .lt
  | .min a₁ a₂, b => match b with
      | .var _ | .const _ | .add _ _ | .sub _ _ | .mulConst _ _ | .mul _ _ | .div _ _ | .mod _ _ | .bitAnd _ _ | .bitOr _ _ | .bitXor _ _ | .shiftLeft _ _ | .shiftRight _ _ | .wrap _ _ => .gt
      | .min b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .lt
  | .max a₁ a₂, b => match b with
      | .max b₁ b₂ => match exprCompare a₁ b₁ with | .eq => exprCompare a₂ b₂ | o => o
      | _ => .gt

private def exprLE (a b : LawExpr) : Bool := exprCompare a b != .gt
private def monomialCompare : Monomial → Monomial → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      match exprCompare a b with
      | .eq => monomialCompare as bs
      | o => o

private def monomialLE (a b : Monomial) : Bool := monomialCompare a b != .gt

private def insertSorted {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSorted le x ys

private def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertSorted le x (sortBy le xs)

private def sortMonomial (m : Monomial) : Monomial := sortBy exprLE m
private def sortPolynomial (p : Polynomial) : Polynomial := sortBy monomialLE p

private def polynomialProduct (p q : Polynomial) : Polynomial :=
  (p.flatMap fun a => q.map fun b => sortMonomial (a ++ b))

def polyNormalize : LawExpr → Polynomial
  | .var id => [[.var id]]
  | .const n => List.replicate n []
  | .add a b => sortPolynomial (polyNormalize a ++ polyNormalize b)
  | .mul a b => sortPolynomial (polynomialProduct (polyNormalize a) (polyNormalize b))
  | .mulConst c e => sortPolynomial ((List.range c).flatMap fun _ => polyNormalize e)
  | e => [[normalizeExpr e]]


def evalMonomial (env : Nat → Nat) (m : Monomial) : Nat :=
  (m.map (LawExpr.eval env)).prod

def evalPolynomial (env : Nat → Nat) (p : Polynomial) : Nat :=
  (p.map (evalMonomial env)).sum

private theorem evalMonomial_cons (env : Nat → Nat) (x : LawExpr) (xs : Monomial) :
    evalMonomial env (x :: xs) = LawExpr.eval env x * evalMonomial env xs := by
  rfl

private theorem evalPolynomial_cons (env : Nat → Nat) (x : Monomial) (xs : Polynomial) :
    evalPolynomial env (x :: xs) = evalMonomial env x + evalPolynomial env xs := by
  rfl

private theorem evalMonomial_insertSorted (env : Nat → Nat) (x : LawExpr) (xs : Monomial) :
    evalMonomial env (insertSorted exprLE x xs) = evalMonomial env (x :: xs) := by
  induction xs with
  | nil => simp [insertSorted, evalMonomial]
  | cons y ys ih =>
    by_cases h : exprLE x y
    · simp [insertSorted, h, evalMonomial]
    · simp only [insertSorted, h, Bool.false_eq_true, ↓reduceIte]
      rw [evalMonomial_cons, evalMonomial_cons, evalMonomial_cons]
      rw [ih]
      rw [evalMonomial_cons]
      simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

private theorem evalPolynomial_insertSorted (env : Nat → Nat) (x : Monomial) (xs : Polynomial) :
    evalPolynomial env (insertSorted monomialLE x xs) = evalPolynomial env (x :: xs) := by
  induction xs with
  | nil => simp [insertSorted, evalPolynomial]
  | cons y ys ih =>
    by_cases h : monomialLE x y
    · simp [insertSorted, h, evalPolynomial]
    · simp only [insertSorted, h, Bool.false_eq_true, ↓reduceIte]
      rw [evalPolynomial_cons, evalPolynomial_cons, evalPolynomial_cons]
      rw [ih]
      simp [evalPolynomial, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem sortMonomial_eval (env : Nat → Nat) (m : Monomial) :
    evalMonomial env (sortMonomial m) = evalMonomial env m := by
  induction m with
  | nil => rfl
  | cons x xs ih =>
    change evalMonomial env (insertSorted exprLE x (sortMonomial xs)) = _
    rw [evalMonomial_insertSorted]
    exact congrArg (fun z => LawExpr.eval env x * z) ih

private theorem sortPolynomial_eval (env : Nat → Nat) (p : Polynomial) :
    evalPolynomial env (sortPolynomial p) = evalPolynomial env p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    change evalPolynomial env (insertSorted monomialLE x (sortPolynomial xs)) = _
    rw [evalPolynomial_insertSorted]
    exact congrArg (fun z => evalMonomial env x + z) ih

private theorem evalPolynomial_append (env : Nat → Nat) (p q : Polynomial) :
    evalPolynomial env (p ++ q) = evalPolynomial env p + evalPolynomial env q := by
  simp [evalPolynomial, List.map_append, List.sum_append]

private theorem evalPolynomial_flatMap (env : Nat → Nat) (p : List α)
    (f : α → Polynomial) :
    evalPolynomial env (p.flatMap f) = (p.map fun x => evalPolynomial env (f x)).sum := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, evalPolynomial_append, List.map_cons, List.sum_cons, ih]

private theorem evalMonomial_append (env : Nat → Nat) (a b : Monomial) :
    evalMonomial env (a ++ b) = evalMonomial env a * evalMonomial env b := by
  simp [evalMonomial, List.map_append, List.prod_append]

private theorem evalMonomial_productSum (env : Nat → Nat) (x : Monomial) (q : Polynomial) :
    (q.map fun y => evalMonomial env (sortMonomial (x ++ y))).sum =
      evalMonomial env x * evalPolynomial env q := by
  induction q with
  | nil => simp [evalPolynomial]
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, evalPolynomial, Nat.mul_add] at *
    rw [sortMonomial_eval, evalMonomial_append, ih]

private theorem evalPolynomial_product (env : Nat → Nat) (p q : Polynomial) :
    evalPolynomial env (polynomialProduct p q) =
      evalPolynomial env p * evalPolynomial env q := by
  induction p with
  | nil => simp [polynomialProduct, evalPolynomial]
  | cons x xs ih =>
    change evalPolynomial env ((q.map fun y => sortMonomial (x ++ y)) ++
        polynomialProduct xs q) = _
    rw [evalPolynomial_append]
    have hfirst : evalPolynomial env (q.map fun y => sortMonomial (x ++ y)) =
        evalMonomial env x * evalPolynomial env q := by
      simpa [evalPolynomial, List.map_map, Function.comp_def] using evalMonomial_productSum env x q
    rw [hfirst, ih]
    change evalMonomial env x * evalPolynomial env q +
      evalPolynomial env xs * evalPolynomial env q =
      (evalMonomial env x + evalPolynomial env xs) * evalPolynomial env q
    rw [← Nat.add_mul]

private theorem evalPolynomial_replicate (env : Nat → Nat) (n : Nat) (p : Polynomial) :
    evalPolynomial env ((List.replicate n p).flatten) = n * evalPolynomial env p := by
  induction n with
  | zero => simp [evalPolynomial]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, evalPolynomial_append, ih]
    rw [Nat.succ_mul, Nat.add_comm]

theorem polyNormalize_sound (env : Nat → Nat) (e : LawExpr) :
    evalPolynomial env (polyNormalize e) = e.eval env := by
  induction e with
  | var id => simp [polyNormalize, evalPolynomial, evalMonomial, LawExpr.eval]
  | const n =>
    induction n with
    | zero => simp [polyNormalize, evalPolynomial, LawExpr.eval]
    | succ n ih => simp [polyNormalize, evalPolynomial, evalMonomial, LawExpr.eval]
  | add a b iha ihb =>
    simp only [polyNormalize, sortPolynomial_eval, evalPolynomial_append, LawExpr.eval, iha, ihb]
  | mul a b iha ihb =>
    simp only [polyNormalize, sortPolynomial_eval, evalPolynomial_product, iha, ihb, LawExpr.eval]
  | mulConst c e ihe =>
    simp only [polyNormalize, sortPolynomial_eval]
    have hrepeat : evalPolynomial env ((List.range c).flatMap fun _ => polyNormalize e) =
        c * evalPolynomial env (polyNormalize e) := by
      induction c with
      | zero => simp [evalPolynomial]
      | succ c ih =>
        rw [List.range_succ, List.flatMap_append, evalPolynomial_append, ih]
        simp only [List.flatMap_cons, List.flatMap_nil]
        simp [Nat.succ_mul, Nat.add_comm]
    rw [hrepeat, ihe]
    simp [LawExpr.eval]
  | sub a b iha ihb => simp [polyNormalize, evalPolynomial, evalMonomial, normalizeExpr_sound]
  | div a b iha ihb => simp [polyNormalize, evalPolynomial, evalMonomial, normalizeExpr_sound]
  | mod a b iha ihb => simp [polyNormalize, evalPolynomial, evalMonomial, normalizeExpr_sound]
  | bitAnd a b iha ihb => simp [polyNormalize, evalPolynomial, evalMonomial, normalizeExpr_sound]
  | bitOr a b iha ihb => simp [polyNormalize, evalPolynomial, evalMonomial, normalizeExpr_sound]
  | bitXor a b iha ihb => simp [polyNormalize, evalPolynomial, evalMonomial, normalizeExpr_sound]
  | shiftLeft a b iha ihb => simp [polyNormalize, evalPolynomial, evalMonomial, normalizeExpr_sound]
  | shiftRight a b iha ihb => simp [polyNormalize, evalPolynomial, evalMonomial, normalizeExpr_sound]
  | wrap bits e ihe => simp [polyNormalize, evalPolynomial, evalMonomial, normalizeExpr_sound]
  | min a b iha ihb => simp [polyNormalize, evalPolynomial, evalMonomial, normalizeExpr_sound]
  | max a b iha ihb => simp [polyNormalize, evalPolynomial, evalMonomial, normalizeExpr_sound]

/-- Bound the prospective number of expanded monomials before allocating the
normal form. `none` is a conservative budget/depth failure. -/
def polynomialTermLimit : Nat := 256

/-- Bound the length of an expanded monomial as well as the number of terms.
Insertion sorting a monomial is quadratic in its length, so a term-only cap
would still admit a single huge product. -/
def polynomialDegreeLimit : Nat := 64

def polynomialDegree : Nat → LawExpr → Option Nat
  | 0, _ => none
  | _ + 1, .var _ => some 1
  | _ + 1, .const _ => some 0
  | fuel + 1, .add a b => do
      let x ← polynomialDegree fuel a
      let y ← polynomialDegree fuel b
      pure (max x y)
  | fuel + 1, .mul a b => do
      let x ← polynomialDegree fuel a
      let y ← polynomialDegree fuel b
      if x + y ≤ polynomialDegreeLimit then pure (x + y) else none
  | fuel + 1, .mulConst c e => do
      let x ← polynomialDegree fuel e
      if c == 0 then pure 0 else pure x
  | _ + 1, .sub _ _ | _ + 1, .div _ _ | _ + 1, .mod _ _
  | _ + 1, .bitAnd _ _ | _ + 1, .bitOr _ _ | _ + 1, .bitXor _ _
  | _ + 1, .shiftLeft _ _ | _ + 1, .shiftRight _ _
  | _ + 1, .min _ _ | _ + 1, .max _ _ => some 1
  | _ + 1, .wrap _ _ => some 1

def polynomialTermCount : Nat → LawExpr → Option Nat
  | 0, _ => none
  | _ + 1, .var _ => some 1
  | _ + 1, .const n => if n ≤ polynomialTermLimit then some n else none
  | fuel + 1, .add a b => do
      let x ← polynomialTermCount fuel a
      let y ← polynomialTermCount fuel b
      if x + y ≤ polynomialTermLimit then some (x + y) else none
  | fuel + 1, .mul a b => do
      let x ← polynomialTermCount fuel a
      let y ← polynomialTermCount fuel b
      if x * y ≤ polynomialTermLimit then some (x * y) else none
  | fuel + 1, .mulConst c e => do
      let x ← polynomialTermCount fuel e
      if c ≤ polynomialTermLimit && c * x ≤ polynomialTermLimit then some (c * x) else none
  | fuel + 1, .sub a b => do
      let _ ← polynomialTermCount fuel a
      let _ ← polynomialTermCount fuel b
      some 1
  | fuel + 1, .div a b | fuel + 1, .mod a b
  | fuel + 1, .bitAnd a b | fuel + 1, .bitOr a b | fuel + 1, .bitXor a b
  | fuel + 1, .shiftLeft a b | fuel + 1, .shiftRight a b
  | fuel + 1, .min a b | fuel + 1, .max a b => do
      let _ ← polynomialTermCount fuel a
      let _ ← polynomialTermCount fuel b
      some 1
  | fuel + 1, .wrap _ e => do
      let _ ← polynomialTermCount fuel e
      some 1

def polynomialEq (a b : LawExpr) : Bool :=
  match polynomialTermCount 512 a, polynomialTermCount 512 b,
      polynomialDegree 512 a, polynomialDegree 512 b with
  | some _, some _, some _, some _ => decide (polyNormalize a = polyNormalize b)
  | _, _, _, _ => false

theorem polynomialEq_sound {a b : LawExpr} (accepted : polynomialEq a b = true)
    (env : Nat → Nat) : a.eval env = b.eval env := by
  unfold polynomialEq at accepted
  cases hA : polynomialTermCount 512 a <;> cases hB : polynomialTermCount 512 b <;>
    cases hC : polynomialDegree 512 a <;> cases hD : polynomialDegree 512 b <;>
    simp [hA, hB, hC, hD] at accepted
  have hNorm : polyNormalize a = polyNormalize b := accepted
  have hEval := congrArg (evalPolynomial env) hNorm
  rw [polyNormalize_sound, polyNormalize_sound] at hEval
  exact hEval

def hypImpliesLe (a b : LawExpr) : LawProp → Bool
  | .le x y => x == a && y == b
  | .lt x y => x == a && y == b
  | .eq x y => (x == a && y == b) || (y == a && x == b)
  | _ => false

theorem hypImpliesLe_sound (env : Nat → Nat) {a b : LawExpr} {h : LawProp}
    (hMatch : hypImpliesLe a b h = true) (hHolds : h.Holds env) :
    a.eval env ≤ b.eval env := by
  cases h with
  | le x y =>
    simp only [hypImpliesLe, Bool.and_eq_true, beq_iff_eq] at hMatch
    rcases hMatch with ⟨rfl, rfl⟩
    exact hHolds
  | lt x y =>
    simp only [hypImpliesLe, Bool.and_eq_true, beq_iff_eq] at hMatch
    rcases hMatch with ⟨rfl, rfl⟩
    exact Nat.le_of_lt hHolds
  | eq x y =>
    simp only [hypImpliesLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hMatch
    rcases hMatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Nat.le_of_eq hHolds
    · exact Nat.le_of_eq hHolds.symm
  | _ => cases hMatch

def linearLe (a b : LawExpr) : Bool :=
  match a.toLinear, b.toLinear with
  | some la, some lb => decide (la.const ≤ lb.const) && termsSubLe la.terms lb.terms
  | _, _ => false

theorem linearLe_sound (env : Nat → Nat) {a b : LawExpr}
    (hLin : linearLe a b = true) :
    a.eval env ≤ b.eval env := by
  dsimp [linearLe] at hLin
  cases ha : a.toLinear with
  | none => simp [ha] at hLin
  | some la =>
    cases hb : b.toLinear with
    | none => simp [ha, hb] at hLin
    | some lb =>
      simp only [ha, hb, Bool.and_eq_true, decide_eq_true_eq] at hLin
      have haE := LawExpr.toLinear_sound env ha
      have hbE := LawExpr.toLinear_sound env hb
      have hTerms := termsSubLe_sound env la.terms lb.terms hLin.2
      simp only [LinearForm.eval] at haE hbE
      omega

def hypImpliesEq (a b : LawExpr) : LawProp → Bool
  | .eq x y => (x == a && y == b) || (y == a && x == b)
  | _ => false

theorem hypImpliesEq_sound (env : Nat → Nat) {a b : LawExpr} {h : LawProp}
    (hMatch : hypImpliesEq a b h = true) (hHolds : h.Holds env) :
    a.eval env = b.eval env := by
  cases h with
  | eq x y =>
    simp only [hypImpliesEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hMatch
    rcases hMatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hHolds
    · exact hHolds.symm
  | _ => cases hMatch

def linearEq (a b : LawExpr) : Bool :=
  polynomialEq a b ||
    (match a.toLinear, b.toLinear with
      | some la, some lb => la == lb
      | _, _ => false)

theorem linearEq_sound (env : Nat → Nat) {a b : LawExpr}
    (hLin : linearEq a b = true) :
    a.eval env = b.eval env := by
  dsimp [linearEq] at hLin
  simp only [Bool.or_eq_true] at hLin
  rcases hLin with hPoly | hLinear
  · exact polynomialEq_sound hPoly env
  · cases ha : a.toLinear with
    | none => simp [ha] at hLinear
    | some la =>
      cases hb : b.toLinear with
      | none => simp [ha, hb] at hLinear
      | some lb =>
        simp only [ha, hb, beq_iff_eq] at hLinear
        subst hLinear
        exact (LawExpr.toLinear_sound env ha).symm.trans (LawExpr.toLinear_sound env hb)

def hypImpliesLt (a b : LawExpr) : LawProp → Bool
  | .lt x y => x == a && y == b
  | _ => false

theorem hypImpliesLt_sound (env : Nat → Nat) {a b : LawExpr} {h : LawProp}
    (hMatch : hypImpliesLt a b h = true) (hHolds : h.Holds env) :
    a.eval env < b.eval env := by
  cases h with
  | lt x y =>
    simp only [hypImpliesLt, Bool.and_eq_true, beq_iff_eq] at hMatch
    rcases hMatch with ⟨rfl, rfl⟩
    exact hHolds
  | _ => cases hMatch

def linearLt (a b : LawExpr) : Bool :=
  match a.toLinear, b.toLinear with
  | some la, some lb => decide (la.const < lb.const) && termsSubLe la.terms lb.terms
  | _, _ => false

theorem linearLt_sound (env : Nat → Nat) {a b : LawExpr}
    (hLin : linearLt a b = true) :
    a.eval env < b.eval env := by
  dsimp [linearLt] at hLin
  cases ha : a.toLinear with
  | none => simp [ha] at hLin
  | some la =>
    cases hb : b.toLinear with
    | none => simp [ha, hb] at hLin
    | some lb =>
      simp only [ha, hb, Bool.and_eq_true, decide_eq_true_eq] at hLin
      have haE := LawExpr.toLinear_sound env ha
      have hbE := LawExpr.toLinear_sound env hb
      have hTerms := termsSubLe_sound env la.terms lb.terms hLin.2
      simp only [LinearForm.eval] at haE hbE
      omega

private def isZeroConst : LawExpr → Bool
  | .const 0 => true
  | _ => false

def proveLe (hyps : List LawProp) : Nat → LawExpr → LawExpr → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    (a == b) ||
    isZeroConst a ||
    hyps.any (hypImpliesLe a b) ||
    linearLe a b ||
    (match a with | .sub x _ => proveLe hyps fuel x b | _ => false) ||
    (match a with | .min x y => proveLe hyps fuel x b || proveLe hyps fuel y b | _ => false) ||
    (match b with | .max x y => proveLe hyps fuel a x || proveLe hyps fuel a y | _ => false) ||
    (match a with | .max x y => proveLe hyps fuel x b && proveLe hyps fuel y b | _ => false) ||
    (match b with | .min x y => proveLe hyps fuel a x && proveLe hyps fuel a y | _ => false) ||
    (match a, b with
      | .add x1 x2, .add y1 y2 =>
        (proveLe hyps fuel x1 y1 && proveLe hyps fuel x2 y2) ||
        (proveLe hyps fuel x1 y2 && proveLe hyps fuel x2 y1)
      | _, _ => false) ||
    (match b with | .add y1 y2 => proveLe hyps fuel a y1 || proveLe hyps fuel a y2 | _ => false) ||
    (match a with
      | .add l r =>
        (match l with | .sub x y => r == y && proveLe hyps fuel y x && proveLe hyps fuel x b | _ => false) ||
        (match r with | .sub x y => l == y && proveLe hyps fuel y x && proveLe hyps fuel x b | _ => false)
      | _ => false) ||
    (match b with
      | .add l r =>
        (match l with | .sub x y => r == y && proveLe hyps fuel y x && proveLe hyps fuel a x | _ => false) ||
        (match r with | .sub x y => l == y && proveLe hyps fuel y x && proveLe hyps fuel a x | _ => false)
      | _ => false) ||
    (match a with | .div x _ => proveLe hyps fuel x b | _ => false) ||
    (match a with | .mod x _ => proveLe hyps fuel x b | _ => false) ||
    (match a with | .bitAnd x y => proveLe hyps fuel x b || proveLe hyps fuel y b | _ => false) ||
    (match a with | .shiftRight x _ => proveLe hyps fuel x b | _ => false) ||
    (match a with | .wrap bits e => proveLe hyps fuel e b || proveLe hyps fuel (.const (2 ^ bits - 1)) b | _ => false) ||
    (match a, b with
      | .mul x1 x2, .mul y1 y2 =>
        (proveLe hyps fuel x1 y1 && proveLe hyps fuel x2 y2) ||
        (proveLe hyps fuel x1 y2 && proveLe hyps fuel x2 y1)
      | .mulConst c x, .mulConst d y => decide (c ≤ d) && proveLe hyps fuel x y
      | .div x1 y1, .div x2 y2 =>
        (y1 == y2 && proveLe hyps fuel x1 x2) ||
        (proveLe hyps fuel x1 x2 && proveLe hyps fuel (.const 1) y2 && proveLe hyps fuel y2 y1)
      | .shiftRight x1 k1, .shiftRight x2 k2 =>
        k1 == k2 && proveLe hyps fuel x1 x2
      | _, _ => false)

theorem proveLe_sound {hyps : List LawProp} {fuel : Nat} {a b : LawExpr}
    (hPrv : proveLe hyps fuel a b = true)
    (env : Nat → Nat) (hHyps : ∀ h ∈ hyps, h.Holds env) :
    a.eval env ≤ b.eval env := by
  induction fuel generalizing a b with
  | zero => cases hPrv
  | succ f ih =>
    dsimp [proveLe] at hPrv
    simp only [Bool.or_eq_true] at hPrv
    rcases hPrv with (((((((((((((((((hEq | hZ) | hAny) | hLin) | hSub) | hMinL) | hMaxR) | hMaxL) | hMinR) | hAddM) | hWeak) | hSubAddL) | hSubAddR) | hDivL) | hModL) | hAndL) | hShrL) | hWrapL) | hMono
    · have hSame := beq_iff_eq.mp hEq
      subst hSame
      exact Nat.le_refl _
    · cases a with
      | const n =>
        cases n with
        | zero => simp [LawExpr.eval]
        | succ _ => simp [isZeroConst] at hZ
      | _ => cases hZ
    · obtain ⟨h, hhMem, hhMatch⟩ := List.any_eq_true.mp hAny
      exact hypImpliesLe_sound env hhMatch (hHyps h hhMem)
    · exact linearLe_sound env hLin
    · cases a with
      | sub x y =>
        have hLe := ih hSub
        dsimp [LawExpr.eval]
        omega
      | _ => cases hSub
    · cases a with
      | min x y =>
        rcases Bool.or_eq_true_iff.mp hMinL with hX | hY
        · exact Nat.le_trans (Nat.min_le_left _ _) (ih hX)
        · exact Nat.le_trans (Nat.min_le_right _ _) (ih hY)
      | _ => cases hMinL
    · cases b with
      | max x y =>
        rcases Bool.or_eq_true_iff.mp hMaxR with hX | hY
        · exact Nat.le_trans (ih hX) (Nat.le_max_left _ _)
        · exact Nat.le_trans (ih hY) (Nat.le_max_right _ _)
      | _ => cases hMaxR
    · cases a with
      | max x y =>
        simp only [Bool.and_eq_true] at hMaxL
        exact Nat.max_le.mpr ⟨ih hMaxL.1, ih hMaxL.2⟩
      | _ => cases hMaxL
    · cases b with
      | min x y =>
        simp only [Bool.and_eq_true] at hMinR
        exact Nat.le_min.mpr ⟨ih hMinR.1, ih hMinR.2⟩
      | _ => cases hMinR
    · cases a <;> cases b <;> try cases hAddM
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hAddM
      dsimp [LawExpr.eval]
      rcases hAddM with ⟨h11, h22⟩ | ⟨h12, h21⟩
      · have := ih h11; have := ih h22; omega
      · have := ih h12; have := ih h21; omega
    · cases b with
      | add y1 y2 =>
        rcases Bool.or_eq_true_iff.mp hWeak with hY1 | hY2
        · have := ih hY1; dsimp [LawExpr.eval]; omega
        · have := ih hY2; dsimp [LawExpr.eval]; omega
      | _ => cases hWeak
    · cases a with
      | add l r =>
        rcases Bool.or_eq_true_iff.mp hSubAddL with hL | hR
        · cases l with
          | sub x y =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hL
            rcases hL with ⟨⟨rfl, hYx⟩, hXb⟩
            have := ih hYx; have := ih hXb
            dsimp [LawExpr.eval]
            omega
          | _ => cases hL
        · cases r with
          | sub x y =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hR
            rcases hR with ⟨⟨rfl, hYx⟩, hXb⟩
            have := ih hYx; have := ih hXb
            dsimp [LawExpr.eval]
            omega
          | _ => cases hR
      | _ => cases hSubAddL
    · cases b with
      | add l r =>
        rcases Bool.or_eq_true_iff.mp hSubAddR with hL | hR
        · cases l with
          | sub x y =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hL
            rcases hL with ⟨⟨rfl, hYx⟩, hAx⟩
            have := ih hYx; have := ih hAx
            dsimp [LawExpr.eval]
            omega
          | _ => cases hL
        · cases r with
          | sub x y =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hR
            rcases hR with ⟨⟨rfl, hYx⟩, hAx⟩
            have := ih hYx; have := ih hAx
            dsimp [LawExpr.eval]
            omega
          | _ => cases hR
      | _ => cases hSubAddR
    · cases a with
      | div x y => exact Nat.le_trans (Nat.div_le_self _ _) (ih hDivL)
      | _ => cases hDivL
    · cases a with
      | mod x y => exact Nat.le_trans (Nat.mod_le _ _) (ih hModL)
      | _ => cases hModL
    · cases a with
      | bitAnd x y =>
        rcases Bool.or_eq_true_iff.mp hAndL with hX | hY
        · exact Nat.le_trans Nat.and_le_left (ih hX)
        · exact Nat.le_trans Nat.and_le_right (ih hY)
      | _ => cases hAndL
    · cases a with
      | shiftRight x k => exact Nat.le_trans (Nat.div_le_self _ _) (ih hShrL)
      | _ => cases hShrL
    · cases a with
      | wrap bits e =>
        rcases Bool.or_eq_true_iff.mp hWrapL with hE | hB
        · exact Nat.le_trans (Nat.mod_le _ _) (ih hE)
        · have hPowPos : 0 < 2 ^ bits := Nat.pow_pos (by decide)
          have hModLt : e.eval env % 2 ^ bits < 2 ^ bits := Nat.mod_lt _ hPowPos
          have hLeB := ih hB
          dsimp [LawExpr.eval] at hLeB ⊢
          omega
      | _ => cases hWrapL
    · cases a with
      | mul x1 x2 =>
        cases b with
        | mul y1 y2 =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hMono
          dsimp [LawExpr.eval]
          rcases hMono with ⟨h11, h22⟩ | ⟨h12, h21⟩
          · exact Nat.mul_le_mul (ih h11) (ih h22)
          · rw [Nat.mul_comm (y1.eval env) (y2.eval env)]
            exact Nat.mul_le_mul (ih h12) (ih h21)
        | _ => cases hMono
      | mulConst c x =>
        cases b with
        | mulConst d y =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hMono
          exact Nat.mul_le_mul hMono.1 (ih hMono.2)
        | _ => cases hMono
      | div x1 y1 =>
        cases b with
        | div x2 y2 =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hMono
          dsimp [LawExpr.eval]
          rcases hMono with ⟨rfl, hX⟩ | ⟨⟨hX, hPos⟩, hY⟩
          · exact Nat.div_le_div_right (ih hX)
          · have hPos' := ih hPos
            dsimp [LawExpr.eval] at hPos'
            exact Nat.le_trans (Nat.div_le_div_left (ih hY) (by omega)) (Nat.div_le_div_right (ih hX))
        | _ => cases hMono
      | shiftRight x1 k1 =>
        cases b with
        | shiftRight x2 k2 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hMono
          rcases hMono with ⟨rfl, hX⟩
          exact Nat.div_le_div_right (ih hX)
        | _ => cases hMono
      | _ => cases b <;> cases hMono

def proveEq (hyps : List LawProp) : Nat → LawExpr → LawExpr → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    (a == b) ||
    hyps.any (hypImpliesEq a b) ||
    linearEq a b ||
    (match a with
      | .add l r =>
        (match l with | .sub x y => r == y && proveLe hyps fuel y x && proveEq hyps fuel x b | _ => false) ||
        (match r with | .sub x y => l == y && proveLe hyps fuel y x && proveEq hyps fuel x b | _ => false)
      | _ => false) ||
    (match b with
      | .add l r =>
        (match l with | .sub x y => r == y && proveLe hyps fuel y x && proveEq hyps fuel a x | _ => false) ||
        (match r with | .sub x y => l == y && proveLe hyps fuel y x && proveEq hyps fuel a x | _ => false)
      | _ => false) ||
    (proveLe hyps fuel a b && proveLe hyps fuel b a) ||
    (match a with
      | .bitAnd x y =>
        (x == y && proveEq hyps fuel x b) ||
        (x == .const 0 && proveEq hyps fuel (.const 0) b) ||
        (y == .const 0 && proveEq hyps fuel (.const 0) b)
      | .bitOr x y =>
        (x == y && proveEq hyps fuel x b) ||
        (x == .const 0 && proveEq hyps fuel y b) ||
        (y == .const 0 && proveEq hyps fuel x b)
      | .bitXor x y =>
        (x == y && proveEq hyps fuel (.const 0) b) ||
        (x == .const 0 && proveEq hyps fuel y b) ||
        (y == .const 0 && proveEq hyps fuel x b)
      | .shiftRight x k => k == .const 0 && proveEq hyps fuel x b
      | .shiftLeft x k => k == .const 0 && proveEq hyps fuel x b
      | .div x d => d == .const 1 && proveEq hyps fuel x b
      | .mod _ d => d == .const 1 && proveEq hyps fuel (.const 0) b
      | _ => false) ||
    (match a, b with
      | .mul x1 x2, .mul y1 y2 => proveEq hyps fuel x1 y1 && proveEq hyps fuel x2 y2
      | .div x1 x2, .div y1 y2 => proveEq hyps fuel x1 y1 && proveEq hyps fuel x2 y2
      | .mod x1 x2, .mod y1 y2 => proveEq hyps fuel x1 y1 && proveEq hyps fuel x2 y2
      | .bitAnd x1 x2, .bitAnd y1 y2 => proveEq hyps fuel x1 y1 && proveEq hyps fuel x2 y2
      | .bitOr x1 x2, .bitOr y1 y2 => proveEq hyps fuel x1 y1 && proveEq hyps fuel x2 y2
      | .bitXor x1 x2, .bitXor y1 y2 => proveEq hyps fuel x1 y1 && proveEq hyps fuel x2 y2
      | .shiftLeft x1 x2, .shiftLeft y1 y2 => proveEq hyps fuel x1 y1 && proveEq hyps fuel x2 y2
      | .shiftRight x1 x2, .shiftRight y1 y2 => proveEq hyps fuel x1 y1 && proveEq hyps fuel x2 y2
      | .wrap b1 e1, .wrap b2 e2 => b1 == b2 && proveEq hyps fuel e1 e2
      | .min x1 x2, .min y1 y2 => proveEq hyps fuel x1 y1 && proveEq hyps fuel x2 y2
      | .max x1 x2, .max y1 y2 => proveEq hyps fuel x1 y1 && proveEq hyps fuel x2 y2
      | _, _ => false)

theorem proveEq_sound {hyps : List LawProp} {fuel : Nat} {a b : LawExpr}
    (hPrv : proveEq hyps fuel a b = true)
    (env : Nat → Nat) (hHyps : ∀ h ∈ hyps, h.Holds env) :
    a.eval env = b.eval env := by
  induction fuel generalizing a b with
  | zero => cases hPrv
  | succ f ih =>
    dsimp [proveEq] at hPrv
    simp only [Bool.or_eq_true] at hPrv
    rcases hPrv with ((((((hEq | hAny) | hLin) | hSubL) | hSubR) | hAnti) | hAlg) | hCong
    · have hSame := beq_iff_eq.mp hEq
      subst hSame
      rfl
    · obtain ⟨h, hhMem, hhMatch⟩ := List.any_eq_true.mp hAny
      exact hypImpliesEq_sound env hhMatch (hHyps h hhMem)
    · exact linearEq_sound env hLin
    · cases a with
      | add l r =>
        rcases Bool.or_eq_true_iff.mp hSubL with hL | hR
        · cases l with
          | sub x y =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hL
            rcases hL with ⟨⟨rfl, hYx⟩, hXb⟩
            have hLe := proveLe_sound hYx env hHyps
            have hRec := ih hXb
            dsimp [LawExpr.eval]
            omega
          | _ => cases hL
        · cases r with
          | sub x y =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hR
            rcases hR with ⟨⟨rfl, hYx⟩, hXb⟩
            have hLe := proveLe_sound hYx env hHyps
            have hRec := ih hXb
            dsimp [LawExpr.eval]
            omega
          | _ => cases hR
      | _ => cases hSubL
    · cases b with
      | add l r =>
        rcases Bool.or_eq_true_iff.mp hSubR with hL | hR
        · cases l with
          | sub x y =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hL
            rcases hL with ⟨⟨rfl, hYx⟩, hAx⟩
            have hLe := proveLe_sound hYx env hHyps
            have hRec := ih hAx
            dsimp [LawExpr.eval]
            omega
          | _ => cases hL
        · cases r with
          | sub x y =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hR
            rcases hR with ⟨⟨rfl, hYx⟩, hAx⟩
            have hLe := proveLe_sound hYx env hHyps
            have hRec := ih hAx
            dsimp [LawExpr.eval]
            omega
          | _ => cases hR
      | _ => cases hSubR
    · simp only [Bool.and_eq_true] at hAnti
      exact Nat.le_antisymm (proveLe_sound hAnti.1 env hHyps) (proveLe_sound hAnti.2 env hHyps)
    · cases a with
      | bitAnd x y =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hAlg
        rcases hAlg with (⟨rfl, hX⟩ | ⟨rfl, hZ⟩) | ⟨rfl, hZ⟩
        · simpa [LawExpr.eval, Nat.and_self] using ih hX
        · simpa [LawExpr.eval, Nat.zero_and] using ih hZ
        · simpa [LawExpr.eval, Nat.and_zero] using ih hZ
      | bitOr x y =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hAlg
        rcases hAlg with (⟨rfl, hX⟩ | ⟨rfl, hY⟩) | ⟨rfl, hX⟩
        · simpa [LawExpr.eval, Nat.or_self] using ih hX
        · simpa [LawExpr.eval, Nat.zero_or] using ih hY
        · simpa [LawExpr.eval, Nat.or_zero] using ih hX
      | bitXor x y =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hAlg
        rcases hAlg with (⟨rfl, hZ⟩ | ⟨rfl, hY⟩) | ⟨rfl, hX⟩
        · simpa [LawExpr.eval, Nat.xor_self] using ih hZ
        · simpa [LawExpr.eval, Nat.zero_xor] using ih hY
        · simpa [LawExpr.eval, Nat.xor_zero] using ih hX
      | shiftRight x k =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hAlg
        rcases hAlg with ⟨rfl, hX⟩
        simpa [LawExpr.eval] using ih hX
      | shiftLeft x k =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hAlg
        rcases hAlg with ⟨rfl, hX⟩
        simpa [LawExpr.eval] using ih hX
      | div x d =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hAlg
        rcases hAlg with ⟨rfl, hX⟩
        simpa [LawExpr.eval] using ih hX
      | mod x d =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hAlg
        rcases hAlg with ⟨rfl, hZ⟩
        simpa [LawExpr.eval, Nat.mod_one] using ih hZ
      | _ => cases hAlg
    · cases a <;> cases b <;> try cases hCong
      all_goals
        first
        | (simp only [Bool.and_eq_true, beq_iff_eq] at hCong
           rcases hCong with ⟨rfl, hE⟩
           simp [LawExpr.eval, ih hE])
        | (simp only [Bool.and_eq_true] at hCong
           simp [LawExpr.eval, ih hCong.1, ih hCong.2])

def proveLt (hyps : List LawProp) : Nat → LawExpr → LawExpr → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    hyps.any (hypImpliesLt a b) ||
    linearLt a b ||
    proveLe hyps fuel (.add a (.const 1)) b ||
    (match b with
      | .add y1 y2 =>
        (proveLe hyps fuel a y1 && proveLt hyps fuel (.const 0) y2) ||
        (proveLe hyps fuel a y2 && proveLt hyps fuel (.const 0) y1) ||
        proveLt hyps fuel a y1 ||
        proveLt hyps fuel a y2
      | _ => false) ||
    (match a, b with
      | .sub x1 y1, .sub x2 y2 =>
        (proveLe hyps fuel x1 x2 && proveLt hyps fuel y2 x2 && proveLt hyps fuel y2 y1) ||
        (proveLt hyps fuel (.const 0) x1 && proveLt hyps fuel (.const 0) y1 && proveLe hyps fuel x1 (.sub x2 y2))
      | _, _ => false) ||
    (match a with
      | .sub x y =>
        proveLt hyps fuel (.const 0) x && proveLt hyps fuel (.const 0) y && proveLe hyps fuel x b
      | _ => false) ||
    (match a with
      | .mod _ d => proveLe hyps fuel (.const 1) d && proveLe hyps fuel d b
      | .wrap bits _ => proveLe hyps fuel (.const (2 ^ bits)) b
      | .div x _ => proveLt hyps fuel x b
      | .bitAnd x y => proveLt hyps fuel x b || proveLt hyps fuel y b
      | .shiftRight x _ => proveLt hyps fuel x b
      | _ => false)

theorem proveLt_sound {hyps : List LawProp} {fuel : Nat} {a b : LawExpr}
    (hPrv : proveLt hyps fuel a b = true)
    (env : Nat → Nat) (hHyps : ∀ h ∈ hyps, h.Holds env) :
    a.eval env < b.eval env := by
  induction fuel generalizing a b with
  | zero => cases hPrv
  | succ f ih =>
    dsimp [proveLt] at hPrv
    simp only [Bool.or_eq_true] at hPrv
    rcases hPrv with (((((hAny | hLin) | hPlus1) | hAddR) | hSubSub) | hSubL) | hBitAlg
    · obtain ⟨h, hhMem, hhMatch⟩ := List.any_eq_true.mp hAny
      exact hypImpliesLt_sound env hhMatch (hHyps h hhMem)
    · exact linearLt_sound env hLin
    · have hLe := proveLe_sound hPlus1 env hHyps
      dsimp [LawExpr.eval] at hLe
      omega
    · cases b with
      | add y1 y2 =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hAddR
        dsimp [LawExpr.eval]
        rcases hAddR with ((⟨hLe1, hPos2⟩ | ⟨hLe2, hPos1⟩) | hLt1) | hLt2
        · have := proveLe_sound hLe1 env hHyps
          have := ih hPos2
          dsimp [LawExpr.eval] at *
          omega
        · have := proveLe_sound hLe2 env hHyps
          have := ih hPos1
          dsimp [LawExpr.eval] at *
          omega
        · have := ih hLt1; omega
        · have := ih hLt2; omega
      | _ => cases hAddR
    · cases a with
      | sub x1 y1 =>
        cases b with
        | sub x2 y2 =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hSubSub
          dsimp [LawExpr.eval]
          rcases hSubSub with ⟨⟨hX12, hY2X2⟩, hY21⟩ | ⟨⟨hX1Pos, hY1Pos⟩, hX1Sub⟩
          · have := proveLe_sound hX12 env hHyps
            have := ih hY2X2
            have := ih hY21
            omega
          · have := ih hX1Pos
            have := ih hY1Pos
            have := proveLe_sound hX1Sub env hHyps
            dsimp [LawExpr.eval] at *
            omega
        | _ => cases hSubSub
      | _ => cases hSubSub
    · cases a with
      | sub x y =>
        simp only [Bool.and_eq_true] at hSubL
        have := ih hSubL.1.1
        have := ih hSubL.1.2
        have := proveLe_sound hSubL.2 env hHyps
        dsimp [LawExpr.eval] at *
        omega
      | _ => cases hSubL
    · cases a with
      | mod x d =>
        simp only [Bool.and_eq_true] at hBitAlg
        have hPos := proveLe_sound hBitAlg.1 env hHyps
        have hLe := proveLe_sound hBitAlg.2 env hHyps
        dsimp [LawExpr.eval] at hPos ⊢
        exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hLe
      | wrap bits e =>
        have hPowPos : 0 < 2 ^ bits := Nat.pow_pos (by decide)
        have hLe := proveLe_sound hBitAlg env hHyps
        dsimp [LawExpr.eval] at hLe ⊢
        exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hPowPos) hLe
      | div x d => exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ih hBitAlg)
      | bitAnd x y =>
        rcases Bool.or_eq_true_iff.mp hBitAlg with hX | hY
        · exact Nat.lt_of_le_of_lt Nat.and_le_left (ih hX)
        · exact Nat.lt_of_le_of_lt Nat.and_le_right (ih hY)
      | shiftRight x k => exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ih hBitAlg)
      | _ => cases hBitAlg

def flattenHyp : LawProp → List LawProp
  | .tt => []
  | .and p q => flattenHyp p ++ flattenHyp q
  | .not .tt => [.ff]
  | .not (.lt a b) => [.le (normalizeExpr b) (normalizeExpr a)]
  | .not (.le a b) =>
    let a' := normalizeExpr a
    let b' := normalizeExpr b
    [.lt b' a', .le (normalizeExpr (.add b' (.const 1))) a']
  | .not (.ne a b) => [.eq (normalizeExpr a) (normalizeExpr b)]
  | .not (.eq a b) =>
    let a' := normalizeExpr a
    let b' := normalizeExpr b
    if a' == .const 0 then [.ne a' b', .lt (.const 0) b', .le (.const 1) b']
    else if b' == .const 0 then [.ne a' b', .lt (.const 0) a', .le (.const 1) a']
    else [.ne a' b']
  | .not (.not p) => flattenHyp p
  | .eq a b => [.eq (normalizeExpr a) (normalizeExpr b)]
  | .le a b => [.le (normalizeExpr a) (normalizeExpr b)]
  | .lt a b =>
    let a' := normalizeExpr a
    let b' := normalizeExpr b
    [.lt a' b', .le (normalizeExpr (.add a' (.const 1))) b']
  | .ne a b =>
    let a' := normalizeExpr a
    let b' := normalizeExpr b
    if a' == .const 0 then [.ne a' b', .lt (.const 0) b', .le (.const 1) b']
    else if b' == .const 0 then [.ne a' b', .lt (.const 0) a', .le (.const 1) a']
    else [.ne a' b']
  | p => [p]

theorem flattenHyp_sound (env : Nat → Nat) (p : LawProp) (hp : p.Holds env) :
    ∀ q ∈ flattenHyp p, q.Holds env := by
  match p with
  | .tt =>
    intro _ hq
    cases hq
  | .and p1 p2 =>
    intro q hq
    simp only [flattenHyp, List.mem_append] at hq
    rcases hq with h1 | h2
    · exact flattenHyp_sound env p1 hp.1 q h1
    · exact flattenHyp_sound env p2 hp.2 q h2
  | .not .tt => exact False.elim (hp trivial)
  | .not (.lt a b) =>
    intro q hq
    simp only [flattenHyp, List.mem_singleton] at hq
    subst hq
    dsimp [LawProp.Holds] at hp ⊢
    rw [normalizeExpr_sound, normalizeExpr_sound]
    omega
  | .not (.le a b) =>
    intro q hq
    simp only [flattenHyp, List.mem_cons, List.mem_nil_iff, or_false] at hq
    dsimp [LawProp.Holds] at hp
    have hGt : (normalizeExpr b).eval env < (normalizeExpr a).eval env := by
      rw [normalizeExpr_sound, normalizeExpr_sound]
      omega
    rcases hq with rfl | rfl
    · exact hGt
    · dsimp [LawProp.Holds]
      rw [normalizeExpr_sound]
      dsimp [LawExpr.eval]
      omega
  | .not (.ne a b) =>
    intro q hq
    simp only [flattenHyp, List.mem_singleton] at hq
    subst hq
    dsimp [LawProp.Holds] at hp ⊢
    rw [normalizeExpr_sound, normalizeExpr_sound]
    exact Classical.not_not.mp hp
  | .not (.eq a b) =>
    intro q hq
    dsimp [flattenHyp] at hq
    have hNe : (normalizeExpr a).eval env ≠ (normalizeExpr b).eval env := by
      dsimp [LawProp.Holds] at hp
      rw [normalizeExpr_sound, normalizeExpr_sound]
      exact hp
    split at hq
    · next hZero =>
      have ha0 : normalizeExpr a = .const 0 := beq_iff_eq.mp hZero
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rw [ha0] at hNe
      dsimp [LawExpr.eval] at hNe
      rcases hq with rfl | rfl | rfl
      · rw [ha0]; exact hNe
      · dsimp [LawProp.Holds, LawExpr.eval]; omega
      · dsimp [LawProp.Holds, LawExpr.eval]; omega
    · split at hq
      · next hZero =>
        have hb0 : normalizeExpr b = .const 0 := beq_iff_eq.mp hZero
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rw [hb0] at hNe
        dsimp [LawExpr.eval] at hNe
        rcases hq with rfl | rfl | rfl
        · rw [hb0]; exact hNe
        · dsimp [LawProp.Holds, LawExpr.eval]; omega
        · dsimp [LawProp.Holds, LawExpr.eval]; omega
      · simp only [List.mem_singleton] at hq
        subst hq
        exact hNe
  | .not (.not p1) =>
    intro q hq
    exact flattenHyp_sound env p1 (Classical.not_not.mp hp) q hq
  | .eq a b =>
    intro q hq
    simp only [flattenHyp, List.mem_singleton] at hq
    subst hq
    dsimp [LawProp.Holds] at hp ⊢
    rw [normalizeExpr_sound, normalizeExpr_sound]
    exact hp
  | .le a b =>
    intro q hq
    simp only [flattenHyp, List.mem_singleton] at hq
    subst hq
    dsimp [LawProp.Holds] at hp ⊢
    rw [normalizeExpr_sound, normalizeExpr_sound]
    exact hp
  | .lt a b =>
    intro q hq
    simp only [flattenHyp, List.mem_cons, List.mem_nil_iff, or_false] at hq
    dsimp [LawProp.Holds] at hp
    have hLt : (normalizeExpr a).eval env < (normalizeExpr b).eval env := by
      rw [normalizeExpr_sound, normalizeExpr_sound]
      exact hp
    rcases hq with rfl | rfl
    · exact hLt
    · dsimp [LawProp.Holds]
      rw [normalizeExpr_sound]
      dsimp [LawExpr.eval]
      omega
  | .ne a b =>
    intro q hq
    dsimp [flattenHyp] at hq
    have hNe : (normalizeExpr a).eval env ≠ (normalizeExpr b).eval env := by
      dsimp [LawProp.Holds] at hp
      rw [normalizeExpr_sound, normalizeExpr_sound]
      exact hp
    split at hq
    · next hZero =>
      have ha0 : normalizeExpr a = .const 0 := beq_iff_eq.mp hZero
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rw [ha0] at hNe
      dsimp [LawExpr.eval] at hNe
      rcases hq with rfl | rfl | rfl
      · rw [ha0]; exact hNe
      · dsimp [LawProp.Holds, LawExpr.eval]; omega
      · dsimp [LawProp.Holds, LawExpr.eval]; omega
    · split at hq
      · next hZero =>
        have hb0 : normalizeExpr b = .const 0 := beq_iff_eq.mp hZero
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rw [hb0] at hNe
        dsimp [LawExpr.eval] at hNe
        rcases hq with rfl | rfl | rfl
        · rw [hb0]; exact hNe
        · dsimp [LawProp.Holds, LawExpr.eval]; omega
        · dsimp [LawProp.Holds, LawExpr.eval]; omega
      · simp only [List.mem_singleton] at hq
        subst hq
        exact hNe
  | .ff => exact False.elim hp
  | .or _ _ =>
    intro q hq
    simp only [flattenHyp, List.mem_singleton] at hq
    subst hq
    exact hp
  | .imp _ _ =>
    intro q hq
    simp only [flattenHyp, List.mem_singleton] at hq
    subst hq
    exact hp
  | .not .ff =>
    intro q hq
    simp only [flattenHyp, List.mem_singleton] at hq
    subst hq
    exact hp
  | .not (.and _ _) =>
    intro q hq
    simp only [flattenHyp, List.mem_singleton] at hq
    subst hq
    exact hp
  | .not (.or _ _) =>
    intro q hq
    simp only [flattenHyp, List.mem_singleton] at hq
    subst hq
    exact hp
  | .not (.imp _ _) =>
    intro q hq
    simp only [flattenHyp, List.mem_singleton] at hq
    subst hq
    exact hp

def hypImpliesNe (a b : LawExpr) : LawProp → Bool
  | .ne x y => (x == a && y == b) || (y == a && x == b)
  | _ => false

theorem hypImpliesNe_sound (env : Nat → Nat) {a b : LawExpr} {h : LawProp}
    (hMatch : hypImpliesNe a b h = true) (hHolds : h.Holds env) :
    a.eval env ≠ b.eval env := by
  cases h with
  | ne x y =>
    simp only [hypImpliesNe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hMatch
    rcases hMatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hHolds
    · exact hHolds.symm
  | _ => cases hMatch

private def deriveStrictFromLeNe (hyps : List LawProp) : List LawProp :=
  hyps.flatMap fun h =>
    match h with
    | .le a b =>
      if hyps.any (hypImpliesNe a b) then
        let a' := normalizeExpr a
        let b' := normalizeExpr b
        [.lt a' b', .le (normalizeExpr (.add a' (.const 1))) b']
      else []
    | _ => []

private theorem deriveStrictFromLeNe_sound (env : Nat → Nat) (hyps : List LawProp)
    (hHyps : ∀ h ∈ hyps, h.Holds env) :
    ∀ q ∈ deriveStrictFromLeNe hyps, q.Holds env := by
  intro q hq
  simp only [deriveStrictFromLeNe, List.mem_flatMap] at hq
  obtain ⟨h, hMem, hqMem⟩ := hq
  cases h with
  | le a b =>
    dsimp at hqMem
    split at hqMem
    · next hAny =>
      obtain ⟨hne, hneMem, hneMatch⟩ := List.any_eq_true.mp hAny
      have hLe : a.eval env ≤ b.eval env := hHyps (.le a b) hMem
      have hNe : a.eval env ≠ b.eval env := hypImpliesNe_sound env hneMatch (hHyps hne hneMem)
      have hLt : (normalizeExpr a).eval env < (normalizeExpr b).eval env := by
        rw [normalizeExpr_sound, normalizeExpr_sound]
        omega
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hqMem
      rcases hqMem with rfl | rfl
      · exact hLt
      · dsimp [LawProp.Holds]
        rw [normalizeExpr_sound]
        dsimp [LawExpr.eval]
        omega
    · cases hqMem
  | _ => cases hqMem

private def upperBoundPairs (hyps : List LawProp) : List (LawExpr × LawExpr) :=
  hyps.flatMap fun h =>
    match h with
    | .le a b => [(a, b)]
    | .eq a b => [(a, b), (b, a)]
    | .lt a b => [(a, b)]
    | _ => []

private theorem upperBoundPairs_sound (env : Nat → Nat) (hyps : List LawProp)
    (hHyps : ∀ h ∈ hyps, h.Holds env) :
    ∀ p ∈ upperBoundPairs hyps, p.1.eval env ≤ p.2.eval env := by
  intro p hp
  simp only [upperBoundPairs, List.mem_flatMap] at hp
  obtain ⟨h, hMem, hpMem⟩ := hp
  cases h with
  | le a b =>
    simp only [List.mem_singleton] at hpMem
    subst hpMem
    exact hHyps (.le a b) hMem
  | eq a b =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpMem
    rcases hpMem with rfl | rfl
    · exact Nat.le_of_eq (hHyps (.eq a b) hMem)
    · exact Nat.le_of_eq (hHyps (.eq a b) hMem).symm
  | lt a b =>
    simp only [List.mem_singleton] at hpMem
    subst hpMem
    exact Nat.le_of_lt (hHyps (.lt a b) hMem)
  | _ => cases hpMem

private def strictBoundPairs (hyps : List LawProp) : List (LawExpr × LawExpr) :=
  hyps.filterMap fun h =>
    match h with
    | .lt c d => some (c, d)
    | _ => none

private theorem strictBoundPairs_sound (env : Nat → Nat) (hyps : List LawProp)
    (hHyps : ∀ h ∈ hyps, h.Holds env) :
    ∀ p ∈ strictBoundPairs hyps, p.1.eval env < p.2.eval env := by
  intro p hp
  simp only [strictBoundPairs, List.mem_filterMap] at hp
  obtain ⟨h, hMem, hpEq⟩ := hp
  cases h with
  | lt c d =>
    cases hpEq
    exact hHyps (.lt c d) hMem
  | _ => cases hpEq

def refuteHyps (hyps : List LawProp) (fuel : Nat) : Bool :=
  let hyps' := deriveStrictFromLeNe hyps ++ hyps
  let uppers := upperBoundPairs hyps'
  let stricts := strictBoundPairs hyps'
  hyps'.any (fun h => match h with
    | .ff => true
    | .lt a b => proveLe hyps' fuel b a
    | .ne a b => proveEq hyps' fuel a b
    | .eq a b => proveLt hyps' fuel a b || proveLt hyps' fuel b a
    | _ => false) ||
  uppers.any fun (a, b) =>
    stricts.any fun (c, d) =>
      linearLe (normalizeExpr (.add b d)) (normalizeExpr (.add a c))

theorem refuteHyps_sound {hyps : List LawProp} {fuel : Nat}
    (hRefute : refuteHyps hyps fuel = true) :
    ∀ env, (∀ h ∈ hyps, h.Holds env) → False := by
  intro env hHyps
  dsimp [refuteHyps] at hRefute
  have hHyps' : ∀ h ∈ deriveStrictFromLeNe hyps ++ hyps, h.Holds env := by
    intro h hh
    rcases List.mem_append.mp hh with hDer | hOrig
    · exact deriveStrictFromLeNe_sound env hyps hHyps h hDer
    · exact hHyps h hOrig
  simp only [Bool.or_eq_true, List.any_eq_true] at hRefute
  rcases hRefute with ⟨h, hMem, hMatch⟩ | ⟨⟨a, b⟩, hUp, ⟨c, d⟩, hSt, hLin⟩
  · cases h with
    | ff => exact hHyps' .ff hMem
    | lt a b =>
      have hLt : a.eval env < b.eval env := hHyps' (.lt a b) hMem
      have hLe : b.eval env ≤ a.eval env := proveLe_sound hMatch env hHyps'
      omega
    | ne a b =>
      have hNe : a.eval env ≠ b.eval env := hHyps' (.ne a b) hMem
      have hEq : a.eval env = b.eval env := proveEq_sound hMatch env hHyps'
      exact hNe hEq
    | eq a b =>
      have hEq : a.eval env = b.eval env := hHyps' (.eq a b) hMem
      rcases Bool.or_eq_true_iff.mp hMatch with hLt1 | hLt2
      · have := proveLt_sound hLt1 env hHyps'; omega
      · have := proveLt_sound hLt2 env hHyps'; omega
    | _ => cases hMatch
  · have hLe : a.eval env ≤ b.eval env := upperBoundPairs_sound env _ hHyps' (a, b) hUp
    have hLt : c.eval env < d.eval env := strictBoundPairs_sound env _ hHyps' (c, d) hSt
    have hComb := linearLe_sound env hLin
    rw [normalizeExpr_sound, normalizeExpr_sound] at hComb
    dsimp [LawExpr.eval] at hComb
    omega

def autoProve (hyps : List LawProp) : Nat → LawProp → Bool
  | 0, _ => false
  | fuel + 1, goal =>
    match goal with
    | .tt => true
    | .ff => refuteHyps hyps fuel
    | .eq a b => proveEq hyps fuel (normalizeExpr a) (normalizeExpr b)
    | .ne a b =>
      let a' := normalizeExpr a
      let b' := normalizeExpr b
      proveLt hyps fuel a' b' || proveLt hyps fuel b' a' || hyps.any (hypImpliesNe a' b')
    | .le a b => proveLe hyps fuel (normalizeExpr a) (normalizeExpr b)
    | .lt a b => proveLt hyps fuel (normalizeExpr a) (normalizeExpr b)
    | .not (.lt a b) => proveLe hyps fuel (normalizeExpr b) (normalizeExpr a)
    | .not (.le a b) => proveLt hyps fuel (normalizeExpr b) (normalizeExpr a)
    | .not (.eq a b) => autoProve hyps fuel (.ne a b)
    | .not (.ne a b) => autoProve hyps fuel (.eq a b)
    | .not .ff => true
    | .not (.not p) => autoProve hyps fuel p
    | .not _ => false
    | .and p q => autoProve hyps fuel p && autoProve hyps fuel q
    | .or p q => autoProve hyps fuel p || autoProve hyps fuel q
    | .imp p q => autoProve (flattenHyp p ++ hyps) fuel q

theorem autoProve_sound {hyps : List LawProp} {fuel : Nat} {goal : LawProp}
    (hPrv : autoProve hyps fuel goal = true) :
    ∀ env, (∀ h ∈ hyps, h.Holds env) → goal.Holds env := by
  induction fuel generalizing hyps goal with
  | zero => cases hPrv
  | succ f ih =>
    intro env hHyps
    dsimp [autoProve] at hPrv
    cases goal with
    | tt => trivial
    | ff => exact refuteHyps_sound hPrv env hHyps
    | eq a b =>
      have hEq := proveEq_sound hPrv env hHyps
      dsimp [LawProp.Holds]
      rw [normalizeExpr_sound, normalizeExpr_sound] at hEq
      exact hEq
    | ne a b =>
      simp only [Bool.or_eq_true] at hPrv
      dsimp [LawProp.Holds]
      rcases hPrv with (hLt1 | hLt2) | hAny
      · have hL := proveLt_sound hLt1 env hHyps
        rw [normalizeExpr_sound, normalizeExpr_sound] at hL
        omega
      · have hL := proveLt_sound hLt2 env hHyps
        rw [normalizeExpr_sound, normalizeExpr_sound] at hL
        omega
      · obtain ⟨h, hhMem, hhMatch⟩ := List.any_eq_true.mp hAny
        have hN := hypImpliesNe_sound env hhMatch (hHyps h hhMem)
        rw [normalizeExpr_sound, normalizeExpr_sound] at hN
        exact hN
    | le a b =>
      have hLe := proveLe_sound hPrv env hHyps
      dsimp [LawProp.Holds]
      rw [normalizeExpr_sound, normalizeExpr_sound] at hLe
      exact hLe
    | lt a b =>
      have hLt := proveLt_sound hPrv env hHyps
      dsimp [LawProp.Holds]
      rw [normalizeExpr_sound, normalizeExpr_sound] at hLt
      exact hLt
    | not sub =>
      cases sub with
      | lt a b =>
        have hLe := proveLe_sound hPrv env hHyps
        dsimp [LawProp.Holds]
        rw [normalizeExpr_sound, normalizeExpr_sound] at hLe
        omega
      | le a b =>
        have hLt := proveLt_sound hPrv env hHyps
        dsimp [LawProp.Holds]
        rw [normalizeExpr_sound, normalizeExpr_sound] at hLt
        omega
      | eq a b => exact ih hPrv env hHyps
      | ne a b =>
        intro hNeg
        exact hNeg (ih hPrv env hHyps)
      | ff => exact id
      | not p =>
        intro hNeg
        exact hNeg (ih hPrv env hHyps)
      | tt => cases hPrv
      | and _ _ => cases hPrv
      | or _ _ => cases hPrv
      | imp _ _ => cases hPrv
    | and p q =>
      simp only [Bool.and_eq_true] at hPrv
      exact ⟨ih hPrv.1 env hHyps, ih hPrv.2 env hHyps⟩
    | or p q =>
      simp only [Bool.or_eq_true] at hPrv
      rcases hPrv with hP | hQ
      · exact Or.inl (ih hP env hHyps)
      · exact Or.inr (ih hQ env hHyps)
    | imp p q =>
      intro hp
      apply ih hPrv env
      intro h hh
      simp only [List.mem_append] at hh
      rcases hh with hFlat | hOrig
      · exact flattenHyp_sound env p hp h hFlat
      · exact hHyps h hOrig

/-- Normalizing front-end entry point for `autoProve`: flattens initial hypotheses once. -/
def autoProveNorm (hyps : List LawProp) (fuel : Nat) (goal : LawProp) : Bool :=
  autoProve (hyps.flatMap flattenHyp) fuel goal

theorem autoProveNorm_sound {hyps : List LawProp} {fuel : Nat} {goal : LawProp}
    (hPrv : autoProveNorm hyps fuel goal = true) :
    ∀ env, (∀ h ∈ hyps, h.Holds env) → goal.Holds env := by
  intro env hHyps
  apply autoProve_sound hPrv env
  intro h hh
  simp only [List.mem_flatMap] at hh
  obtain ⟨orig, hOrig, hFlat⟩ := hh
  exact flattenHyp_sound env orig (hHyps orig hOrig) h hFlat

def mkEnv3 (v0 v1 v2 : Nat) : Nat → Nat
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | _ => 0

def falsifySymbolic (bound : Nat) (hyps : List LawProp) (goal : LawProp) :
    Option (Nat × Nat × Nat) :=
  let rng := List.range bound
  let triples := rng.flatMap fun v0 => rng.flatMap fun v1 => rng.map fun v2 => (v0, v1, v2)
  triples.find? fun (v0, v1, v2) =>
    let env := mkEnv3 v0 v1 v2
    hyps.all (·.evalBool env) && !goal.evalBool env

theorem falsifySymbolic_sound {bound : Nat} {hyps : List LawProp} {goal : LawProp}
    {v0 v1 v2 : Nat} (hFound : falsifySymbolic bound hyps goal = some (v0, v1, v2)) :
    ¬ (∀ env : Nat → Nat, (∀ h ∈ hyps, h.Holds env) → goal.Holds env) := by
  intro hAll
  have hPred := List.find?_some hFound
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hPred
  have hHyps : ∀ h ∈ hyps, h.Holds (mkEnv3 v0 v1 v2) := fun h hh =>
    (LawProp.evalBool_eq_true_iff _ _).mp (hPred.1 h hh)
  have hGoal := hAll (mkEnv3 v0 v1 v2) hHyps
  have hBoolTrue := (LawProp.evalBool_eq_true_iff (mkEnv3 v0 v1 v2) goal).mpr hGoal
  rw [hBoolTrue] at hPred
  cases hPred.2

/-! ## Certified Interval Abstract Domain -/

structure Interval where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq, BEq

def Interval.contains (iv : Interval) (n : Nat) : Prop :=
  iv.lo ≤ n ∧ n ≤ iv.hi

def bitWidth : Nat → Nat
  | 0 => 0
  | n + 1 => bitWidth ((n + 1) / 2) + 1
termination_by n => n

theorem lt_two_pow_bitWidth (n : Nat) : n < 2 ^ bitWidth n := by
  match n with
  | 0 => simp [bitWidth]
  | n + 1 =>
    have ih := lt_two_pow_bitWidth ((n + 1) / 2)
    rw [bitWidth, Nat.pow_succ]
    omega

def evalInterval (box : Nat → Interval) : LawExpr → Interval
  | .var id => box id
  | .const n => ⟨n, n⟩
  | .add a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    ⟨ia.lo + ib.lo, ia.hi + ib.hi⟩
  | .sub a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    ⟨ia.lo - ib.hi, ia.hi - ib.lo⟩
  | .mulConst c e =>
    let ie := evalInterval box e
    ⟨c * ie.lo, c * ie.hi⟩
  | .mul a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    ⟨ia.lo * ib.lo, ia.hi * ib.hi⟩
  | .div a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    if ia.lo == ia.hi && ib.lo == ib.hi then ⟨ia.lo / ib.lo, ia.lo / ib.lo⟩
    else if ib.hi == 0 then ⟨0, 0⟩
    else if 0 < ib.lo then ⟨ia.lo / ib.hi, ia.hi / ib.lo⟩
    else ⟨0, ia.hi⟩
  | .mod a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    if ia.lo == ia.hi && ib.lo == ib.hi then ⟨ia.lo % ib.lo, ia.lo % ib.lo⟩
    else if ib.hi == 0 then ia
    else if 0 < ib.lo then ⟨0, Nat.min ia.hi (ib.hi - 1)⟩
    else ⟨0, ia.hi⟩
  | .bitAnd a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    if ia.lo == ia.hi && ib.lo == ib.hi then ⟨Nat.land ia.lo ib.lo, Nat.land ia.lo ib.lo⟩
    else ⟨0, Nat.min ia.hi ib.hi⟩
  | .bitOr a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    if ia.lo == ia.hi && ib.lo == ib.hi then ⟨Nat.lor ia.lo ib.lo, Nat.lor ia.lo ib.lo⟩
    else ⟨Nat.max ia.lo ib.lo, 2 ^ bitWidth (Nat.max ia.hi ib.hi) - 1⟩
  | .bitXor a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    if ia.lo == ia.hi && ib.lo == ib.hi then ⟨Nat.xor ia.lo ib.lo, Nat.xor ia.lo ib.lo⟩
    else ⟨0, 2 ^ bitWidth (Nat.max ia.hi ib.hi) - 1⟩
  | .shiftLeft a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    if ia.lo == ia.hi && ib.lo == ib.hi then ⟨ia.lo * 2 ^ ib.lo, ia.lo * 2 ^ ib.lo⟩
    else ⟨ia.lo * 2 ^ ib.lo, ia.hi * 2 ^ ib.hi⟩
  | .shiftRight a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    if ia.lo == ia.hi && ib.lo == ib.hi then ⟨ia.lo / 2 ^ ib.lo, ia.lo / 2 ^ ib.lo⟩
    else
      let lo' := if ib.hi ≤ 64 then ia.lo / 2 ^ ib.hi else 0
      let hi' := if ib.lo ≤ 64 then ia.hi / 2 ^ ib.lo else ia.hi
      ⟨lo', hi'⟩
  | .wrap bits e =>
    let ie := evalInterval box e
    if ie.lo == ie.hi then ⟨ie.lo % 2 ^ bits, ie.lo % 2 ^ bits⟩
    else ⟨0, Nat.min ie.hi (2 ^ bits - 1)⟩
  | .min a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    ⟨Nat.min ia.lo ib.lo, Nat.min ia.hi ib.hi⟩
  | .max a b =>
    let ia := evalInterval box a
    let ib := evalInterval box b
    ⟨Nat.max ia.lo ib.lo, Nat.max ia.hi ib.hi⟩

theorem evalInterval_sound (box : Nat → Interval) (env : Nat → Nat)
    (hBox : ∀ i, (box i).contains (env i)) (e : LawExpr) :
    (evalInterval box e).contains (e.eval env) := by
  induction e with
  | var id => exact hBox id
  | const n => exact ⟨Nat.le_refl n, Nat.le_refl n⟩
  | add a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    exact ⟨Nat.add_le_add hla hlb, Nat.add_le_add hha hhb⟩
  | sub a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    dsimp [evalInterval, Interval.contains, LawExpr.eval]
    omega
  | mulConst c e ihe =>
    obtain ⟨hl, hh⟩ := ihe
    exact ⟨Nat.mul_le_mul_left c hl, Nat.mul_le_mul_left c hh⟩
  | mul a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    exact ⟨Nat.mul_le_mul hla hlb, Nat.mul_le_mul hha hhb⟩
  | div a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    dsimp [evalInterval, Interval.contains, LawExpr.eval]
    split
    · next hSing =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hSing
      have ha : a.eval env = (evalInterval box a).lo := by omega
      have hb : b.eval env = (evalInterval box b).lo := by omega
      rw [ha, hb]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · split
      · next hZero =>
        have hb0 : b.eval env = 0 := by have := beq_iff_eq.mp hZero; omega
        rw [hb0, Nat.div_zero]
        exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
      · split
        · next hPos =>
          constructor
          · exact Nat.le_trans (Nat.div_le_div_left hhb (Nat.lt_of_lt_of_le hPos hlb)) (Nat.div_le_div_right hla)
          · exact Nat.le_trans (Nat.div_le_div_right hha) (Nat.div_le_div_left hlb hPos)
        · exact ⟨Nat.zero_le _, Nat.le_trans (Nat.div_le_self _ _) hha⟩
  | mod a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    dsimp [evalInterval, Interval.contains, LawExpr.eval]
    split
    · next hSing =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hSing
      have ha : a.eval env = (evalInterval box a).lo := by omega
      have hb : b.eval env = (evalInterval box b).lo := by omega
      rw [ha, hb]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · split
      · next hZero =>
        have hb0 : b.eval env = 0 := by have := beq_iff_eq.mp hZero; omega
        rw [hb0, Nat.mod_zero]
        exact ⟨hla, hha⟩
      · split
        · next hPos =>
          have hbPos : 0 < b.eval env := Nat.lt_of_lt_of_le hPos hlb
          have hLt : a.eval env % b.eval env < (evalInterval box b).hi :=
            Nat.lt_of_lt_of_le (Nat.mod_lt _ hbPos) hhb
          have hLe1 : a.eval env % b.eval env ≤ (evalInterval box a).hi :=
            Nat.le_trans (Nat.mod_le _ _) hha
          exact ⟨Nat.zero_le _, Nat.le_min.mpr ⟨hLe1, by omega⟩⟩
        · exact ⟨Nat.zero_le _, Nat.le_trans (Nat.mod_le _ _) hha⟩
  | bitAnd a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    dsimp [evalInterval, Interval.contains, LawExpr.eval]
    split
    · next hSing =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hSing
      have ha : a.eval env = (evalInterval box a).lo := by omega
      have hb : b.eval env = (evalInterval box b).lo := by omega
      rw [ha, hb]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨Nat.zero_le _, Nat.le_min.mpr
        ⟨Nat.le_trans Nat.and_le_left hha, Nat.le_trans Nat.and_le_right hhb⟩⟩
  | bitOr a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    dsimp [evalInterval, Interval.contains, LawExpr.eval]
    split
    · next hSing =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hSing
      have ha : a.eval env = (evalInterval box a).lo := by omega
      have hb : b.eval env = (evalInterval box b).lo := by omega
      rw [ha, hb]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · constructor
      · exact Nat.max_le.mpr ⟨Nat.le_trans hla Nat.left_le_or, Nat.le_trans hlb Nat.right_le_or⟩
      · have hBound := lt_two_pow_bitWidth (Nat.max (evalInterval box a).hi (evalInterval box b).hi)
        have haLt : a.eval env < 2 ^ bitWidth (Nat.max (evalInterval box a).hi (evalInterval box b).hi) :=
          Nat.lt_of_le_of_lt hha (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hBound)
        have hbLt : b.eval env < 2 ^ bitWidth (Nat.max (evalInterval box a).hi (evalInterval box b).hi) :=
          Nat.lt_of_le_of_lt hhb (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hBound)
        have hOr := Nat.or_lt_two_pow haLt hbLt
        change Nat.lor (a.eval env) (b.eval env) ≤ 2 ^ bitWidth (Nat.max (evalInterval box a).hi (evalInterval box b).hi) - 1
        have : Nat.lor (a.eval env) (b.eval env) = a.eval env ||| b.eval env := rfl
        omega
  | bitXor a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    dsimp [evalInterval, Interval.contains, LawExpr.eval]
    split
    · next hSing =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hSing
      have ha : a.eval env = (evalInterval box a).lo := by omega
      have hb : b.eval env = (evalInterval box b).lo := by omega
      rw [ha, hb]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · constructor
      · exact Nat.zero_le _
      · have hBound := lt_two_pow_bitWidth (Nat.max (evalInterval box a).hi (evalInterval box b).hi)
        have haLt : a.eval env < 2 ^ bitWidth (Nat.max (evalInterval box a).hi (evalInterval box b).hi) :=
          Nat.lt_of_le_of_lt hha (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hBound)
        have hbLt : b.eval env < 2 ^ bitWidth (Nat.max (evalInterval box a).hi (evalInterval box b).hi) :=
          Nat.lt_of_le_of_lt hhb (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hBound)
        have hXor : Nat.xor (a.eval env) (b.eval env) < 2 ^ bitWidth (Nat.max (evalInterval box a).hi (evalInterval box b).hi) :=
          Nat.xor_lt_two_pow haLt hbLt
        change Nat.xor (a.eval env) (b.eval env) ≤ 2 ^ bitWidth (Nat.max (evalInterval box a).hi (evalInterval box b).hi) - 1
        omega
  | shiftLeft a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    dsimp [evalInterval, Interval.contains, LawExpr.eval]
    split
    · next hSing =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hSing
      have ha : a.eval env = (evalInterval box a).lo := by omega
      have hb : b.eval env = (evalInterval box b).lo := by omega
      rw [ha, hb]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · constructor
      · exact Nat.mul_le_mul hla (Nat.pow_le_pow_right (by decide) hlb)
      · exact Nat.mul_le_mul hha (Nat.pow_le_pow_right (by decide) hhb)
  | shiftRight a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    dsimp [evalInterval, Interval.contains, LawExpr.eval]
    split
    · next hSing =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hSing
      have ha : a.eval env = (evalInterval box a).lo := by omega
      have hb : b.eval env = (evalInterval box b).lo := by omega
      rw [ha, hb]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · dsimp
      constructor
      · split
        · exact Nat.le_trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hhb) (Nat.pow_pos (a := 2) (by decide)))
            (Nat.div_le_div_right hla)
        · exact Nat.zero_le _
      · split
        · exact Nat.le_trans (Nat.div_le_div_right hha)
            (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hlb) (Nat.pow_pos (a := 2) (by decide)))
        · exact Nat.le_trans (Nat.div_le_self _ _) hha
  | wrap bits e ihe =>
    obtain ⟨hl, hh⟩ := ihe
    dsimp [evalInterval, Interval.contains, LawExpr.eval]
    split
    · next hSing =>
      have he : e.eval env = (evalInterval box e).lo := by
        have := beq_iff_eq.mp hSing
        omega
      rw [he]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · have hPowPos : 0 < 2 ^ bits := Nat.pow_pos (by decide)
      have hModLt := Nat.mod_lt (e.eval env) hPowPos
      have hLe1 : e.eval env % 2 ^ bits ≤ (evalInterval box e).hi := Nat.le_trans (Nat.mod_le _ _) hh
      exact ⟨Nat.zero_le _, Nat.le_min.mpr ⟨hLe1, by omega⟩⟩
  | min a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    dsimp [evalInterval, Interval.contains, LawExpr.eval]
    exact ⟨Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hla, Nat.le_trans (Nat.min_le_right _ _) hlb⟩,
      Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hha, Nat.le_trans (Nat.min_le_right _ _) hhb⟩⟩
  | max a b iha ihb =>
    obtain ⟨hla, hha⟩ := iha
    obtain ⟨hlb, hhb⟩ := ihb
    dsimp [evalInterval, Interval.contains, LawExpr.eval]
    exact ⟨Nat.max_le.mpr ⟨Nat.le_trans hla (Nat.le_max_left _ _), Nat.le_trans hlb (Nat.le_max_right _ _)⟩,
      Nat.max_le.mpr ⟨Nat.le_trans hha (Nat.le_max_left _ _), Nat.le_trans hhb (Nat.le_max_right _ _)⟩⟩

/-! ## Concrete Unbounded Symbolic Law Witnesses -/

def exprBoundedDamage : LawProp :=
  .not (.lt (.var 0) (.sub (.var 0) (.var 1)))

def exprDamageRecovery : LawProp :=
  .imp (.le (.var 1) (.var 0)) (.eq (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0))

def exprAddComm : LawProp :=
  .eq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))

def exprMinLeAdd : LawProp :=
  .le (.min (.var 0) (.var 1)) (.add (.var 0) (.var 2))

def exprBuggyDamage : LawProp :=
  .not (.lt (.var 0) (.add (.var 0) (.var 1)))

theorem law_bounded_damage_proved : ∀ hp dmg : Nat, ¬ (hp < hp - dmg) := by
  intro hp dmg
  let env : Nat → Nat | 0 => hp | _ => dmg
  exact autoProveNorm_sound (hyps := []) (fuel := 12) (goal := exprBoundedDamage)
    (by decide) env (fun _ h => by cases h)

theorem law_damage_recovery_proved : ∀ hp dmg : Nat, dmg ≤ hp → (hp - dmg) + dmg = hp := by
  intro hp dmg hLe
  let env : Nat → Nat | 0 => hp | _ => dmg
  exact autoProveNorm_sound (hyps := []) (fuel := 12) (goal := exprDamageRecovery)
    (by decide) env (fun _ h => by cases h) hLe

theorem law_add_comm_proved : ∀ x y : Nat, x + y = y + x := by
  intro x y
  let env : Nat → Nat | 0 => x | _ => y
  exact autoProveNorm_sound (hyps := []) (fuel := 12) (goal := exprAddComm)
    (by decide) env (fun _ h => by cases h)

theorem law_min_le_add_proved : ∀ a b c : Nat, Nat.min a b ≤ a + c := by
  intro a b c
  let env : Nat → Nat | 0 => a | 1 => b | _ => c
  exact autoProveNorm_sound (hyps := []) (fuel := 12) (goal := exprMinLeAdd)
    (by decide) env (fun _ h => by cases h)

theorem law_buggy_damage_falsified : ¬ (∀ hp dmg : Nat, ¬ (hp < hp + dmg)) := by
  intro hAll
  have hFal : ¬ (∀ env : Nat → Nat, (∀ h ∈ ([] : List LawProp), h.Holds env) → exprBuggyDamage.Holds env) :=
    falsifySymbolic_sound (bound := 4) (hyps := []) (goal := exprBuggyDamage) (v0 := 0) (v1 := 1) (v2 := 0)
      (by decide)
  apply hFal
  intro env _
  exact hAll (env 0) (env 1)

def exprCountdownDec : LawProp :=
  .lt (.sub (.var 0) (.var 1)) (.var 0)

def exprNeZeroDec : LawProp :=
  .lt (.sub (.var 0) (.const 1)) (.var 0)

def exprUpwardDec : LawProp :=
  .lt (.sub (.var 1) (.add (.var 0) (.var 2))) (.sub (.var 1) (.var 0))

theorem law_countdown_decreases : ∀ n k : Nat, 0 < n → 0 < k → n - k < n := by
  intro n k hn hk
  let env : Nat → Nat | 0 => n | _ => k
  exact autoProveNorm_sound
    (hyps := [.lt (.const 0) (.var 0), .lt (.const 0) (.var 1)])
    (fuel := 12) (goal := exprCountdownDec) (by decide) env
    (by
      intro h hh
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
      rcases hh with rfl | rfl <;> simpa [LawProp.Holds, LawExpr.eval, env])

theorem law_ne_zero_decreases : ∀ n : Nat, n ≠ 0 → n - 1 < n := by
  intro n hne
  let env : Nat → Nat | _ => n
  exact autoProveNorm_sound
    (hyps := [.ne (.var 0) (.const 0)])
    (fuel := 12) (goal := exprNeZeroDec) (by decide) env
    (by
      intro h hh
      simp only [List.mem_singleton] at hh
      subst hh
      simpa [LawProp.Holds, LawExpr.eval, env] using hne)

theorem law_upward_decreases : ∀ x lim k : Nat, x < lim → 0 < k → lim - (x + k) < lim - x := by
  intro x lim k hlt hk
  let env : Nat → Nat | 0 => x | 1 => lim | _ => k
  exact autoProveNorm_sound
    (hyps := [.lt (.var 0) (.var 1), .lt (.const 0) (.var 2)])
    (fuel := 12) (goal := exprUpwardDec) (by decide) env
    (by
      intro h hh
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
      rcases hh with rfl | rfl <;> simpa [LawProp.Holds, LawExpr.eval, env])

/-! ## Polynomial normalization regressions -/

private def polyX : LawExpr := .var 0
private def polyY : LawExpr := .var 1
private def polyZ : LawExpr := .var 2

#guard polynomialEq (.mul (.add polyX polyY) polyZ)
  (.add (.mul polyZ polyY) (.mul polyX polyZ)) == true
#guard autoProveNorm [] 12 (.eq (.mul (.add polyX polyY) polyZ)
  (.add (.mul polyZ polyY) (.mul polyX polyZ))) == true
#guard polynomialEq (.add (.add polyX polyY) polyZ)
  (.add polyX (.add polyZ polyY)) == true
#guard polynomialEq (.mulConst 3 (.add polyX (.const 2)))
  (.add (.add polyX (.mulConst 2 polyX)) (.const 6)) == true
#guard polynomialEq (.mul polyX polyY) (.add polyX polyY) == false

-- Unsupported operations remain opaque atoms while polynomial laws still
-- compose around them.
#guard polynomialEq
  (.mul (.sub polyX polyY) (.add polyZ polyX))
  (.add (.mul polyX (.sub polyX polyY)) (.mul polyZ (.sub polyX polyY))) == true

-- Expansion beyond the fixed term cap is inconclusive and cannot admit a law.
#guard polynomialEq (.const 257) (.const 257) == false
#guard polynomialEq (.mulConst 1000000 (.const 0)) (.const 0) == false

private def polyPower : Nat → LawExpr → LawExpr
  | 0, _ => .const 1
  | n + 1, e => .mul e (polyPower n e)

-- Term count alone stays at one for this product. The degree cap makes this
-- expensive normalization inconclusive before constructing its monomial.
#guard polynomialDegree 512 (polyPower (polynomialDegreeLimit + 1) polyX) == none
#guard polynomialEq (polyPower (polynomialDegreeLimit + 1) polyX)
  (polyPower (polynomialDegreeLimit + 1) polyX) == false

end Aethel.LawAutoProver

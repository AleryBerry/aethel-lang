import Aethel.Borrow.Disjointness
import Aethel.Laws.LawAutoProver

namespace Aethel.LinearIndexSolver

open LawAutoProver

def wordTerms {width : Nat} (env : Nat → BitVec width) :
    List (Nat × Nat) → BitVec width
  | [] => 0
  | (v, c) :: rest => BitVec.ofNat width c * env v + wordTerms env rest

def wordEval {width : Nat} (env : Nat → BitVec width) (form : LinearForm) :
    BitVec width :=
  BitVec.ofNat width form.const + wordTerms env form.terms

private theorem wordTerms_eq {width : Nat} (env : Nat → BitVec width)
    (terms : List (Nat × Nat)) :
    wordTerms env terms = BitVec.ofNat width (evalTerms (fun v => (env v).toNat) terms) := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    obtain ⟨v, c⟩ := term
    simp [wordTerms, evalTerms, ih, BitVec.ofNat_add, BitVec.ofNat_mul]

def noWrapLinear {width : Nat} (env : Nat → BitVec width) (form : LinearForm) : Bool :=
  decide (form.eval (fun v => (env v).toNat) < 2 ^ width)

theorem noWrapLinear_exact {width : Nat} (env : Nat → BitVec width) (form : LinearForm) :
    noWrapLinear env form = true ↔
      (wordEval env form).toNat = form.eval (fun v => (env v).toNat) := by
  constructor
  · intro h
    have bound := of_decide_eq_true h
    rw [wordEval, wordTerms_eq, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt bound
  · intro h
    unfold noWrapLinear
    rw [← h]
    exact decide_eq_true (wordEval env form).isLt

theorem wordSlices_disjoint {width : Nat} (env : Nat → BitVec width)
    (lo₁ hi₁ lo₂ hi₂ : LinearForm)
    (hiFits : noWrapLinear env hi₁ = true) (loFits : noWrapLinear env lo₂ = true)
    (ordered : hi₁.eval (fun v => (env v).toNat) ≤ lo₂.eval (fun v => (env v).toNat)) :
    ¬ ∃ i : Nat, (wordEval env lo₁).toNat ≤ i ∧ i < (wordEval env hi₁).toNat ∧
      (wordEval env lo₂).toNat ≤ i ∧ i < (wordEval env hi₂).toNat := by
  rw [(noWrapLinear_exact env hi₁).mp hiFits, (noWrapLinear_exact env lo₂).mp loFits]
  omega

/-- The symbolic solver certifies endpoint order for every environment.
The word guards specialize that certificate to the current target operands. -/
theorem certifiedWordSlices_disjoint {width : Nat} (env : Nat → BitVec width)
    (lo₁ hi₁ lo₂ hi₂ : LinearForm) {leftEnd rightStart : LawExpr}
    (leftForm : leftEnd.toLinear = some hi₁) (rightForm : rightStart.toLinear = some lo₂)
    (certificate : linearLe leftEnd rightStart = true)
    (hiFits : noWrapLinear env hi₁ = true) (loFits : noWrapLinear env lo₂ = true) :
    ¬ ∃ i : Nat, (wordEval env lo₁).toNat ≤ i ∧ i < (wordEval env hi₁).toNat ∧
      (wordEval env lo₂).toNat ≤ i ∧ i < (wordEval env hi₂).toNat := by
  apply wordSlices_disjoint env lo₁ hi₁ lo₂ hi₂ hiFits loFits
  rw [LawExpr.toLinear_sound _ leftForm, LawExpr.toLinear_sound _ rightForm]
  exact linearLe_sound _ certificate

/-- Adjacent rows occupy disjoint half-open index intervals. -/
theorem rowIndex_lt_of_row_lt {row next col col' stride : Nat}
    (rows : row < next) (column : col < stride) :
    row * stride + col < next * stride + col' := by
  calc
    row * stride + col < (row + 1) * stride := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    _ ≤ next * stride := Nat.mul_le_mul_right stride rows
    _ ≤ next * stride + col' := Nat.le_add_right _ _

def rowMajorForm (stride : Nat) : LinearForm := ⟨0, [(0, stride), (1, 1)]⟩

theorem rowMajorWord_lt {width stride : Nat} {left right : Nat → BitVec width}
    (rows : (left 0).toNat < (right 0).toNat)
    (column : (left 1).toNat < stride)
    (leftFits : noWrapLinear left (rowMajorForm stride) = true)
    (rightFits : noWrapLinear right (rowMajorForm stride) = true) :
    (wordEval left (rowMajorForm stride)).toNat <
      (wordEval right (rowMajorForm stride)).toNat := by
  rw [(noWrapLinear_exact _ _).mp leftFits, (noWrapLinear_exact _ _).mp rightFits]
  simpa [rowMajorForm, LinearForm.eval, evalTerms, Nat.mul_comm] using
    (rowIndex_lt_of_row_lt (col' := (right 1).toNat) rows column)

structure Slice where
  lo : LawExpr
  hi : LawExpr

def resolveEndpoint {width : Nat} (env : Nat → BitVec width) (endpoint : LawExpr) : Option Nat := do
  let form ← endpoint.toLinear
  if noWrapLinear env form then some (wordEval env form).toNat else none

theorem resolveEndpoint_exact {width : Nat} {env : Nat → BitVec width}
    {endpoint : LawExpr} {value : Nat} (resolved : resolveEndpoint env endpoint = some value) :
    value = endpoint.eval (fun v => (env v).toNat) := by
  obtain ⟨form, linear, checked⟩ := Option.bind_eq_some_iff.mp resolved
  split at checked
  next fits =>
    cases checked
    exact ((noWrapLinear_exact env form).mp fits).trans (LawExpr.toLinear_sound _ linear)
  next => cases checked

theorem resolveEndpoint_of_fits {width : Nat} {env : Nat → BitVec width}
    {endpoint : LawExpr} {form : LinearForm} (linear : endpoint.toLinear = some form)
    (fits : endpoint.eval (fun v => (env v).toNat) < 2 ^ width) :
    resolveEndpoint env endpoint = some (endpoint.eval (fun v => (env v).toNat)) := by
  have agrees := LawExpr.toLinear_sound (fun v => (env v).toNat) linear
  have guard : noWrapLinear env form = true := by
    exact decide_eq_true (agrees.symm ▸ fits)
  simp [resolveEndpoint, linear, guard, (noWrapLinear_exact env form).mp guard, agrees]

def Slice.resolve {width : Nat} (env : Nat → BitVec width) (slice : Slice) : Option Interval := do
  let lo ← resolveEndpoint env slice.lo
  let hi ← resolveEndpoint env slice.hi
  return ⟨lo, hi⟩

def certifyDisjoint (left right : Slice) : Bool :=
  linearLe left.hi right.lo || linearLe right.hi left.lo ||
    linearLe left.hi left.lo || linearLe right.hi right.lo

theorem certifyDisjoint_sound {width : Nat} {env : Nat → BitVec width} {left right : Slice}
    {a b : Interval} (leftResolved : left.resolve env = some a)
    (rightResolved : right.resolve env = some b)
    (certified : certifyDisjoint left right = true) {index : Nat} :
    ¬ (a.Contains index ∧ b.Contains index) := by
  obtain ⟨alo, aloOk, leftUpper⟩ := Option.bind_eq_some_iff.mp leftResolved
  obtain ⟨ahi, ahiOk, leftEq⟩ := Option.bind_eq_some_iff.mp leftUpper
  cases leftEq
  obtain ⟨blo, bloOk, rightUpper⟩ := Option.bind_eq_some_iff.mp rightResolved
  obtain ⟨bhi, bhiOk, rightEq⟩ := Option.bind_eq_some_iff.mp rightUpper
  cases rightEq
  simp only [certifyDisjoint, Bool.or_eq_true] at certified
  apply Interval.disjoint_sound
  simp only [Interval.disjoint]
  apply decide_eq_true
  rw [resolveEndpoint_exact aloOk, resolveEndpoint_exact ahiOk,
    resolveEndpoint_exact bloOk, resolveEndpoint_exact bhiOk]
  rcases certified with ((ab | ba) | emptyA) | emptyB
  · exact Or.inl (linearLe_sound _ ab)
  · exact Or.inr (Or.inl (linearLe_sound _ ba))
  · exact Or.inr (Or.inr (Or.inl (linearLe_sound _ emptyA)))
  · exact Or.inr (Or.inr (Or.inr (linearLe_sound _ emptyB)))

end Aethel.LinearIndexSolver

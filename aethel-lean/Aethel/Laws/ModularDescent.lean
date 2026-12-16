import Std

/-! A finite, executable descent checker for transitions selected by an
arbitrary positive modulus. Each residue selects one affine map on the
quotient, `a*(x/modulus)+b`.
The proof below connects the checker to the transition semantics itself. -/
namespace Aethel.ModularDescent

structure Program where
  modulus : Nat
  branches : List (Nat × Nat)
  deriving Repr, DecidableEq

def Program.WellFormed (p : Program) : Prop :=
  0 < p.modulus ∧ p.branches.length = p.modulus

def step (p : Program) (x : Nat) : Nat :=
  let (a, b) := p.branches[x % p.modulus]?.getD (0, 0)
  a * (x / p.modulus) + b

/-- Declarative transition relation: the input is split into its quotient and
residue, and the residue's table entry determines the affine output. This
specification does not refer to the executable `step` function. -/
def PiecewiseTransition (p : Program) (x y : Nat) : Prop :=
  ∃ residue quotient a b,
    x = p.modulus * quotient + residue ∧
    residue < p.modulus ∧
    p.branches[residue]? = some (a, b) ∧
    y = a * quotient + b

inductive PiecewiseRuns (p : Program) (limit : Nat) : Nat → Prop where
  | stop : 1 ≤ limit → PiecewiseRuns p limit 1
  | next {x y} : x ≤ limit → x ≠ 1 → PiecewiseTransition p x y →
      PiecewiseRuns p limit y → PiecewiseRuns p limit x

inductive Runs (p : Program) (limit : Nat) : Nat → Prop where
  | stop : 1 ≤ limit → Runs p limit 1
  | next {x} : x ≤ limit → x ≠ 1 → Runs p limit (step p x) → Runs p limit x


/-- `checkOne p limit fuel x` succeeds if `x` reaches one in the given
number of transitions, without leaving the inclusive working bound. -/
def checkOne (p : Program) (limit : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, x =>
    if x > limit then false
    else if x == 1 then true
    else checkOne p limit fuel (step p x)

theorem checkOne_sound {p : Program} {limit fuel x : Nat}
    (h : checkOne p limit fuel x = true) : Runs p limit x := by
  induction fuel generalizing x with
  | zero => simp [checkOne] at h
  | succ fuel ih =>
    by_cases hx : x > limit
    · simp [checkOne, hx] at h
    · by_cases hs : x == 1
      · have heq : x = 1 := beq_iff_eq.mp hs
        subst x
        exact .stop (by omega)
      · simp [checkOne, hx, hs] at h
        refine .next (by omega) ?_ (ih h)
        intro heq
        exact hs (beq_iff_eq.mpr heq)

theorem step_satisfies_piecewise {p : Program} {x : Nat}
    (hwf : p.WellFormed) : PiecewiseTransition p x (step p x) := by
  obtain ⟨hmod, hlen⟩ := hwf
  let residue := x % p.modulus
  let quotient := x / p.modulus
  have hrange : residue < p.modulus := Nat.mod_lt _ hmod
  have hlookup : p.branches[residue]? ≠ none := by
    intro hnone
    rw [List.getElem?_eq_none_iff] at hnone
    rw [hlen] at hnone
    exact (Nat.not_le_of_gt (by simpa [residue] using hrange)) hnone
  obtain ⟨entry, hentry⟩ := Option.ne_none_iff_exists.mp hlookup
  have hentry : p.branches[residue]? = some entry := hentry.symm
  rcases entry with ⟨a, b⟩
  have hdecomp : x = p.modulus * quotient + residue := by
    dsimp [residue, quotient]
    have h := Nat.mod_add_div x p.modulus
    omega
  refine ⟨residue, quotient, a, b, hdecomp, hrange, hentry, ?_⟩
  simp [step, residue, quotient, hentry]

theorem checkOne_piecewise_sound {p : Program} {limit fuel x : Nat}
    (hwf : p.WellFormed) (h : checkOne p limit fuel x = true) :
    PiecewiseRuns p limit x := by
  induction fuel generalizing x with
  | zero => simp [checkOne] at h
  | succ fuel ih =>
    by_cases hx : x > limit
    · simp [checkOne, hx] at h
    · by_cases hs : x == 1
      · have heq : x = 1 := beq_iff_eq.mp hs
        subst x
        exact .stop (by omega)
      · simp [checkOne, hx, hs] at h
        refine .next (by omega) ?_ (step_satisfies_piecewise hwf) (ih h)
        intro heq
        exact hs (beq_iff_eq.mpr heq)

/-- Check every positive input through `bound`, sharing one transition budget. -/
def checkDomain (p : Program) (limit fuel : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => checkOne p limit fuel (n + 1) && checkDomain p limit fuel n

theorem checkDomain_sound {p : Program} {limit fuel bound : Nat}
    (h : checkDomain p limit fuel bound = true) :
    ∀ n, 0 < n → n ≤ bound → Runs p limit n := by
  induction bound with
  | zero => intro n hn hbound; omega
  | succ bound ih =>
    intro n hn hbound
    simp only [checkDomain, Bool.and_eq_true] at h
    by_cases hn' : n = bound + 1
    · subst n
      exact checkOne_sound h.1
    · exact ih h.2 n hn (by omega)

theorem checkDomain_piecewise_sound {p : Program} {limit fuel bound : Nat}
    (hwf : p.WellFormed) (h : checkDomain p limit fuel bound = true) :
    ∀ n, 0 < n → n ≤ bound → PiecewiseRuns p limit n := by
  induction bound with
  | zero => intro n hn hbound; omega
  | succ bound ih =>
    intro n hn hbound
    simp only [checkDomain, Bool.and_eq_true] at h
    by_cases hn' : n = bound + 1
    · subst n
      exact checkOne_piecewise_sound hwf h.1
    · exact ih h.2 n hn (by omega)

/-- A successful finite-domain check is a proof that every input in the
positive interval reaches one while respecting the working bound. -/
structure Certificate (p : Program) (limit fuel bound : Nat) : Type where
  wellFormed : p.WellFormed
  proof : ∀ n, 0 < n → n ≤ bound → Runs p limit n

def certify (p : Program) (limit fuel bound : Nat) : Option (Certificate p limit fuel bound) :=
  if hwf : 0 < p.modulus ∧ p.branches.length = p.modulus then
    if h : checkDomain p limit fuel bound then some ⟨hwf, checkDomain_sound h⟩ else none
  else none

def collatz : Program := ⟨2, [(1, 0), (6, 4)]⟩

theorem collatz_wellFormed : collatz.WellFormed := by
  change 0 < 2 ∧ [ (1, 0), (6, 4) ].length = 2
  exact ⟨by omega, rfl⟩
#guard checkOne collatz 100 32 7
#guard !checkOne collatz 10 32 7
#guard checkDomain collatz 100 32 7

end Aethel.ModularDescent

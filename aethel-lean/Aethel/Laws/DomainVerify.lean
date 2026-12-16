import Aethel.Laws.Descent
import Aethel.Laws.ModularDescent

/-! Domain checks for the parity/affine fragment recognized on elaborated Flow.
Fuel exhaustion is inconclusive. An overflow diagnostic requires an actual
finite path from an input satisfying every precondition. -/
namespace Aethel.DomainVerify

open Descent PointPackage LawAutoProver PointLaws

/-- Arbitrary positive moduli are checked over a complete finite input domain.
The returned certificate carries both the table shape obligation and the
semantic run proof. -/
def certifyModular (program : ModularDescent.Program) (limit fuel bound : Nat) :=
  ModularDescent.certify program limit fuel bound

theorem certifyModular_sound {program : ModularDescent.Program} {limit fuel bound : Nat}
    {certificate : ModularDescent.Certificate program limit fuel bound}
    (_accepted : certifyModular program limit fuel bound = some certificate) :
    program.WellFormed ∧ ∀ n, 0 < n → n ≤ bound →
      ModularDescent.Runs program limit n := by
  have hwf := certificate.wellFormed
  have hproof := certificate.proof
  exact ⟨hwf, hproof⟩

inductive Overflow (a b limit : Nat) : Nat → Prop where
  | exceeds {x} : limit < x → Overflow a b limit x
  | next {x} : x ≠ 1 → x ≤ limit → Overflow a b limit (step a b x) → Overflow a b limit x

def overflowPath (a b limit : Nat) : (fuel x : Nat) → Option (PLift (Overflow a b limit x))
  | 0, _ => none
  | fuel + 1, x =>
    if h : limit < x then some ⟨.exceeds h⟩
    else if stop : x = 1 then none
    else (overflowPath a b limit fuel (step a b x)).map fun path =>
      ⟨.next stop (Nat.le_of_not_gt h) path.down⟩

def inputEnv (n : Nat) : Env := fun i => if i = 0 then n else 0

def Witness (loop : Loop) (pre : List LawProp) (n : Nat) : Prop :=
  0 < n ∧ n < 2 ^ loop.inputBits ∧ FactsHold pre (inputEnv n) ∧
  Overflow loop.multiplier loop.offset (2 ^ loop.workBits - 1) n

def falsifyFlow (loop : Loop) (pre : List LawProp) (fuel : Nat) :
    List Nat → Option { n // Witness loop pre n }
  | [] => none
  | n :: ns =>
    if h : 0 < n ∧ n < 2 ^ loop.inputBits ∧ pre.all (fun p => p.evalBool (inputEnv n)) = true then
      match overflowPath loop.multiplier loop.offset (2 ^ loop.workBits - 1) fuel n with
      | some path => some ⟨n, h.1, h.2.1, fun p hp =>
          (LawProp.evalBool_eq_true_iff _ _).mp (List.all_eq_true.mp h.2.2 p hp), path.down⟩
      | none => falsifyFlow loop pre fuel ns
    else falsifyFlow loop pre fuel ns

theorem Overflow.not_runs {a b limit x r : Nat} (h : Overflow a b limit x) : ¬ Runs a b limit x r := by
  induction h <;> intro runs <;> cases runs <;> simp_all [step] <;> omega

theorem falsifyFlow_sound {loop : Loop} {pre : List LawProp} {fuel : Nat} {xs : List Nat}
    {w : { n // Witness loop pre n }} (_ : falsifyFlow loop pre fuel xs = some w) :
    FactsHold pre (inputEnv w.val) ∧
    ∀ result, ¬ Runs loop.multiplier loop.offset (2 ^ loop.workBits - 1) w.val result :=
  ⟨w.property.2.2.1, fun _ => w.property.2.2.2.not_runs⟩

def boundaries (bits : Nat) : List Nat :=
  (List.range (bits + 1)).reverse.flatMap fun i => [2 ^ i - 1, 2 ^ i, 2 ^ i + 1]

#guard (falsifyFlow ⟨3, 1, 32, 32⟩ [] 1024 [113383]).isNone
#guard (falsifyFlow ⟨3, 1, 32, 32⟩ [] 1024 [159487]).isSome
#guard (falsifyFlow ⟨3, 1, 32, 32⟩ [.lt (.var 0) (.const 5)] 1024 [159487]).isNone
#guard (falsifyFlow ⟨3, 1, 32, 32⟩ [] 1 [159487]).isNone
#guard (falsifyFlow ⟨3, 1, 32, 64⟩ [] 1024 [159487]).isNone


/-- Quotient and remainder cover all natural inputs for a positive modulus. -/
theorem mod_partition_sound {k : Nat} (positive : 0 < k) (p : Nat → Prop)
    (parts : ∀ r, r < k → ∀ q, p (k * q + r)) (n : Nat) : p n :=
  Nat.div_add_mod n k ▸ parts (n % k) (Nat.mod_lt n positive) (n / k)

abbrev Box := Nat → LawAutoProver.Interval

def Box.Covers (box : Box) (env : Env) := ∀ i, (box i).contains (env i)

def intervalAtom (box : Box) : LawProp → Bool
  | .lt a b => (evalInterval box a).hi < (evalInterval box b).lo
  | .le a b => (evalInterval box a).hi ≤ (evalInterval box b).lo
  | .eq a b => (evalInterval box a).hi ≤ (evalInterval box b).lo &&
               (evalInterval box b).hi ≤ (evalInterval box a).lo
  | .ne a b => (evalInterval box a).hi < (evalInterval box b).lo ||
               (evalInterval box b).hi < (evalInterval box a).lo
  | _ => false

theorem intervalAtom_sound (box : Box) (env : Env) (hc : box.Covers env) (q : LawProp)
    (h : intervalAtom box q) : q.Holds env := by
  cases q <;> simp [intervalAtom, LawProp.Holds] at h ⊢
  all_goals
    rename_i a b
    have ⟨_, _⟩ := evalInterval_sound box env hc a
    have ⟨_, _⟩ := evalInterval_sound box env hc b
    omega

def intervalGoal (box : Box) : LawProp → Bool
  | .and p q => intervalGoal box p && intervalGoal box q
  | q => intervalAtom box q

theorem intervalGoal_sound (box : Box) (env : Env) (hc : box.Covers env) (q : LawProp)
    (h : intervalGoal box q) : q.Holds env := by
  induction q <;> try exact intervalAtom_sound box env hc _ h
  case and _ _ left right => exact ⟨left (Bool.and_eq_true_iff.mp h).1, right (Bool.and_eq_true_iff.mp h).2⟩

def cut (box : Box) (axis : Nat) (left : Bool) : Box := fun i =>
  if i = axis then
    let a := box axis
    let mid := (a.lo + a.hi) / 2
    if left then ⟨a.lo, mid⟩ else ⟨mid + 1, a.hi⟩
  else box i

theorem cut_covers {box : Box} {env : Env} (hc : box.Covers env) (axis : Nat) :
    (cut box axis true).Covers env ∨ (cut box axis false).Covers env := by
  by_cases h : env axis ≤ ((box axis).lo + (box axis).hi) / 2
  · left
    intro i
    by_cases hi : i = axis
    · subst i; simp only [cut, ↓reduceIte]; exact ⟨(hc axis).1, h⟩
    · simpa [cut, hi] using hc i
  · right
    intro i
    by_cases hi : i = axis
    · subst i; simp only [cut, ↓reduceIte, Bool.false_eq_true]; exact ⟨Nat.lt_of_not_ge h, (hc axis).2⟩
    · simpa [cut, hi] using hc i

def widest (box : Box) (axes : List Nat) : Nat :=
  let span := fun i => (box i).hi - (box i).lo
  axes.foldl (fun a b => if span a < span b then b else a) (axes.headD 0)

def checkIntervalDomain (axes : List Nat) (q : LawProp) : Nat → Box → Bool
  | 0, box => intervalGoal box q
  | depth + 1, box =>
    let i := widest box axes
    intervalGoal box q || ((box i).lo < (box i).hi &&
      checkIntervalDomain axes q depth (cut box i true) &&
      checkIntervalDomain axes q depth (cut box i false))

theorem checkIntervalDomain_sound {axes : List Nat} {q : LawProp} {depth : Nat} {box : Box}
    (h : checkIntervalDomain axes q depth box) (env : Env) (hc : box.Covers env) : q.Holds env := by
  induction depth generalizing box with
  | zero => exact intervalGoal_sound box env hc q h
  | succ depth ih =>
    simp only [checkIntervalDomain, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with direct | ⟨⟨_, hl⟩, hr⟩
    · exact intervalGoal_sound box env hc q direct
    · exact (cut_covers hc (widest box axes)).elim (ih hl) (ih hr)

def inputBox (bits : Nat) : Box := fun i =>
  if i = 0 then ⟨1, 2 ^ bits - 1⟩ else ⟨0, 0⟩

def provePost (pre : List LawProp) (bits : Nat) (q : LawProp) : Bool :=
  provePoint pre q || checkIntervalDomain [0] q 8 (inputBox bits)

theorem provePost_sound {pre : List LawProp} {bits : Nat} {q : LawProp} {args : List Nat}
    (h : provePost pre bits q) (len : args.length = 1)
    (pos : 0 < args[0]?.getD 0) (bound : args[0]?.getD 0 < 2 ^ bits)
    (valid : FactsHold pre (fun i => args[i]?.getD 0)) :
    q.Holds (fun i => args[i]?.getD 0) := by
  simp only [provePost, Bool.or_eq_true] at h
  rcases h with symbolic | partition
  · exact provePoint_sound pre q _ symbolic valid
  · apply checkIntervalDomain_sound partition
    intro i
    by_cases hi : i = 0
    · simp [inputBox, hi, LawAutoProver.Interval.contains]
      omega
    · simp [inputBox, hi, LawAutoProver.Interval.contains, List.getElem?_eq_none (show args.length ≤ i by omega)]

/-- Descent certificates bound every arithmetic step. Recognition connects
    these certificates to the actual body, and checked return obligations
    cover the result width and the instantiated postconditions. -/
theorem partition_sound {bits slot result : Nat} {flow : Flow} {loop : Loop}
    {width : Width} {pre posts : List LawProp} {args : List Nat}
    (recognized : recognizeFlow bits width.bits flow = some (loop, slot))
    (certificate : loop.Valid result) (base : FnEnv)
    (checked : (fnRetEnsures 1 width posts (.const 1)).all (provePost pre bits) = true)
    (len : args.length = 1) (pos : 0 < args[0]?.getD 0)
    (bound : args[0]?.getD 0 < 2 ^ bits)
    (valid : FactsHold pre (fun i => args[i]?.getD 0)) :
    loop.Valid result ∧ result = 1 ∧
    Flow.Evaluates base flow (fun i => args[i]?.getD 0) (.ret 1) ∧
    FactsHold (fnRetEnsures 1 width posts (.const 1)) (fun i => args[i]?.getD 0) :=
  let execution := recognizeFlow_evaluates recognized certificate base
    (fun i => args[i]?.getD 0) pos bound
  ⟨certificate, execution.1, execution.2, fun q hq =>
    provePost_sound (List.all_eq_true.mp checked q hq) len pos bound valid⟩

-- The unsplit range for x * (9 - x) is [1,64]. Bisection proves the tighter bound.
private def productBound : LawProp :=
  .le (.mul (.var 0) (.sub (.const 9) (.var 0))) (.const 20)

#guard !checkIntervalDomain [0] productBound 0 (fun _ => ⟨1, 8⟩)
#guard checkIntervalDomain [0] productBound 3 (fun _ => ⟨1, 8⟩)
#guard !checkIntervalDomain [0] (.lt (.var 0) (.const 8)) 3 (fun _ => ⟨1, 8⟩)

end Aethel.DomainVerify

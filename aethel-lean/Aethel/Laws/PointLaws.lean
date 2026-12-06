import Aethel.Laws.LawAutoProver

namespace Aethel.PointLaws
open LawAutoProver

abbrev Env := Nat → Nat

/-- A declaration carries its independently checked universal proposition.
    Its hypotheses are obligations at the application site. -/
structure Declaration where
  premises : List LawProp
  conclusion : LawProp

def Declaration.Valid (law : Declaration) : Prop :=
  ∀ env, (∀ premise ∈ law.premises, premise.Holds env) → law.conclusion.Holds env

def Declaration.check (law : Declaration) : Bool :=
  autoProveNorm law.premises 12 law.conclusion

theorem Declaration.check_sound (law : Declaration)
    (accepted : law.check = true) : law.Valid :=
  autoProveNorm_sound accepted

/-- An argument map interprets each formal variable in the caller's state. -/
def argumentsEnv (arguments : Nat → LawExpr) (caller : Env) : Env :=
  fun i => (arguments i).eval caller

def substituteExpr (arguments : Nat → LawExpr) : LawExpr → LawExpr
  | .var id => arguments id
  | .const n => .const n
  | .add a b => .add (substituteExpr arguments a) (substituteExpr arguments b)
  | .sub a b => .sub (substituteExpr arguments a) (substituteExpr arguments b)
  | .mulConst c a => .mulConst c (substituteExpr arguments a)
  | .min a b => .min (substituteExpr arguments a) (substituteExpr arguments b)
  | .max a b => .max (substituteExpr arguments a) (substituteExpr arguments b)

theorem substituteExpr_eval (arguments : Nat → LawExpr) (caller : Env) (e : LawExpr) :
    (substituteExpr arguments e).eval caller = e.eval (argumentsEnv arguments caller) := by
  induction e <;> simp_all [substituteExpr, LawExpr.eval, argumentsEnv]

def substituteProp (arguments : Nat → LawExpr) : LawProp → LawProp
  | .tt => .tt
  | .ff => .ff
  | .eq a b => .eq (substituteExpr arguments a) (substituteExpr arguments b)
  | .ne a b => .ne (substituteExpr arguments a) (substituteExpr arguments b)
  | .le a b => .le (substituteExpr arguments a) (substituteExpr arguments b)
  | .lt a b => .lt (substituteExpr arguments a) (substituteExpr arguments b)
  | .not a => .not (substituteProp arguments a)
  | .and a b => .and (substituteProp arguments a) (substituteProp arguments b)
  | .or a b => .or (substituteProp arguments a) (substituteProp arguments b)
  | .imp a b => .imp (substituteProp arguments a) (substituteProp arguments b)

theorem substituteProp_holds (arguments : Nat → LawExpr) (caller : Env) (p : LawProp) :
    (substituteProp arguments p).Holds caller ↔ p.Holds (argumentsEnv arguments caller) := by
  induction p <;> simp_all [substituteProp, LawProp.Holds, substituteExpr_eval]

/-- Use a checked local equality to unfold a variable in a proof goal. -/
def rewriteWith (fact goal : LawProp) : LawProp :=
  match fact with
  | .eq (.var id) value =>
    substituteProp (fun i => if i = id then value else .var i) goal
  | _ => goal

theorem rewriteWith_sound (env : Env) (fact goal : LawProp)
    (valid : fact.Holds env) : (rewriteWith fact goal).Holds env → goal.Holds env := by
  cases fact with
  | eq lhs rhs =>
    cases lhs with
    | var id =>
      intro proved
      simp only [rewriteWith] at proved
      have instantiated := (substituteProp_holds _ _ _).mp proved
      have same : argumentsEnv (fun i => if i = id then rhs else .var i) env = env := by
        funext i
        by_cases hi : i = id
        · subst i
          simpa [argumentsEnv] using (show env id = rhs.eval env from valid).symm
        · simp [argumentsEnv, hi, LawExpr.eval]
      rwa [same] at instantiated
    | _ => exact fun h => h
  | _ => exact fun h => h

def provePoint (facts : List LawProp) (goal : LawProp) : Bool :=
  autoProveNorm facts 12 goal ||
    facts.any (fun fact => autoProveNorm facts 12 (rewriteWith fact goal))

theorem provePoint_sound (facts : List LawProp) (goal : LawProp) (env : Env)
    (accepted : provePoint facts goal = true) (valid : ∀ p ∈ facts, p.Holds env) :
    goal.Holds env := by
  simp only [provePoint, Bool.or_eq_true, List.any_eq_true] at accepted
  rcases accepted with direct | ⟨fact, member, rewritten⟩
  · exact autoProveNorm_sound direct env valid
  · exact rewriteWith_sound env fact goal (valid fact member)
      (autoProveNorm_sound rewritten env valid)

def Declaration.checkApplication (law : Declaration) (arguments : Nat → LawExpr)
    (facts : List LawProp) : Bool :=
  law.check && law.premises.all (fun p => provePoint facts (substituteProp arguments p))

theorem Declaration.checkApplication_sound (law : Declaration) (arguments : Nat → LawExpr)
    (facts : List LawProp) (caller : Env)
    (accepted : law.checkApplication arguments facts = true)
    (valid : ∀ p ∈ facts, p.Holds caller) :
    (substituteProp arguments law.conclusion).Holds caller := by
  simp only [checkApplication, Bool.and_eq_true, List.all_eq_true] at accepted
  apply (substituteProp_holds arguments caller law.conclusion).mpr
  apply law.check_sound accepted.1
  intro p hp
  exact (substituteProp_holds arguments caller p).mp
    (provePoint_sound facts _ caller (accepted.2 p hp) valid)

/-- Both arms include their continuation, so neither arm can export an
    assumption into the other. -/
inductive Code where
  | ret (value : LawExpr)
  | bind (id : Nat) (value : LawExpr) (next : Code)
  | branch (guard : LawProp) (yes no : Code)
  | applyLaw (law : Declaration) (arguments : Nat → LawExpr) (next : Code)
  | assert (goal : LawProp) (next : Code)

def update (env : Env) (id value : Nat) : Env :=
  fun i => if i = id then value else env i

/-- The right-hand side of a binding is evaluated before the write. -/
def LawExpr.avoids (id : Nat) : LawExpr → Bool
  | .var i => i != id
  | .const _ => true
  | .add a b | .sub a b | .min a b | .max a b => avoids id a && avoids id b
  | .mulConst _ a => avoids id a

theorem LawExpr.eval_update_of_avoids (e : LawExpr) (env : Env) (id value : Nat)
    (h : LawExpr.avoids id e = true) : e.eval (update env id value) = e.eval env := by
  induction e <;> simp_all [LawExpr.avoids, LawExpr.eval, update, Bool.and_eq_true]

def LawProp.avoids (id : Nat) : LawProp → Bool
  | .tt | .ff => true
  | .eq a b | .ne a b | .le a b | .lt a b =>
    LawExpr.avoids id a && LawExpr.avoids id b
  | .not a => avoids id a
  | .and a b | .or a b | .imp a b => avoids id a && avoids id b

theorem LawProp.holds_update_of_avoids (p : LawProp) (env : Env) (id value : Nat)
    (h : LawProp.avoids id p = true) :
    p.Holds (update env id value) ↔ p.Holds env := by
  induction p <;>
    simp_all [LawProp.avoids, LawProp.Holds, Bool.and_eq_true, LawExpr.eval_update_of_avoids]

def bindingFacts (id : Nat) (value : LawExpr) : List LawProp :=
  if LawExpr.avoids id value then [.eq (.var id) value] else []

theorem bindingFacts_sound (env : Env) (id : Nat) (value : LawExpr) :
    ∀ p ∈ bindingFacts id value, p.Holds (update env id (value.eval env)) := by
  intro p hp
  unfold bindingFacts at hp
  split at hp
  · rename_i h
    rcases List.mem_singleton.mp hp with rfl
    change update env id (value.eval env) id = value.eval (update env id (value.eval env))
    rw [LawExpr.eval_update_of_avoids value env id (value.eval env) h]
    simp [update]
  · simp at hp

/-- The runtime semantics erase assertions. -/
def Code.run (env : Env) : Code → Nat
  | .ret value => value.eval env
  | .bind id value next => next.run (update env id (value.eval env))
  | .branch guard yes no => if guard.evalBool env then yes.run env else no.run env
  | .applyLaw _ _ next | .assert _ next => next.run env

/-- Every assertion on the actual execution path holds. -/
def Code.Safe (env : Env) : Code → Prop
  | .ret _ => True
  | .bind id value next => next.Safe (update env id (value.eval env))
  | .branch guard yes no =>
    (guard.Holds env → yes.Safe env) ∧ (¬ guard.Holds env → no.Safe env)
  | .applyLaw law arguments next =>
    (∀ p ∈ law.premises, (substituteProp arguments p).Holds env) ∧
    (substituteProp arguments law.conclusion).Holds env ∧ next.Safe env
  | .assert goal next => goal.Holds env ∧ next.Safe env

def Code.check (facts : List LawProp) : Code → Bool
  | .ret _ => true
  | .bind id value next =>
    next.check (bindingFacts id value ++ facts.filter (LawProp.avoids id))
  | .branch guard yes no =>
    yes.check (guard :: facts) && no.check (.not guard :: facts)
  | .applyLaw law arguments next =>
    law.checkApplication arguments facts &&
      next.check (substituteProp arguments law.conclusion :: facts)
  | .assert goal next =>
    provePoint facts goal && next.check (goal :: facts)

theorem Code.check_sound (code : Code) (facts : List LawProp) (env : Env)
    (accepted : code.check facts = true) (valid : ∀ p ∈ facts, p.Holds env) :
    code.Safe env := by
  induction code generalizing facts env with
  | ret => trivial
  | bind id value next ih =>
    apply ih _ _ accepted
    intro p hp
    rcases List.mem_append.mp hp with fresh | retained
    · exact bindingFacts_sound env id value p fresh
    · obtain ⟨old, untouched⟩ := List.mem_filter.mp retained
      exact (LawProp.holds_update_of_avoids p env id (value.eval env) untouched).mpr (valid p old)
  | branch guard yes no ihYes ihNo =>
    simp only [Code.check, Bool.and_eq_true] at accepted
    constructor
    · intro h
      apply ihYes _ _ accepted.1
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · exact valid p hp
    · intro h
      apply ihNo _ _ accepted.2
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · exact valid p hp
  | applyLaw law arguments next ih =>
    simp only [Code.check, Bool.and_eq_true] at accepted
    have proved := law.checkApplication_sound arguments facts env accepted.1 valid
    refine ⟨?_, proved, ih _ _ accepted.2 ?_⟩
    · have premises := accepted.1
      simp only [Declaration.checkApplication, Bool.and_eq_true, List.all_eq_true] at premises
      exact fun p hp => provePoint_sound facts _ env (premises.2 p hp) valid
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact proved
      · exact valid p hp
  | assert goal next ih =>
    simp only [Code.check, Bool.and_eq_true] at accepted
    have proved := provePoint_sound facts goal env accepted.1 valid
    refine ⟨proved, ih _ _ accepted.2 ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact proved
    · exact valid p hp

def Code.erase : Code → Code
  | .ret value => .ret value
  | .bind id value next => .bind id value next.erase
  | .branch guard yes no => .branch guard yes.erase no.erase
  | .applyLaw _ _ next | .assert _ next => next.erase

theorem Code.erase_preserves_run (code : Code) (env : Env) :
    code.erase.run env = code.run env := by
  induction code generalizing env with
  | ret => rfl
  | bind id value next ih => exact ih _
  | branch guard yes no ihYes ihNo =>
    simp [Code.erase, Code.run, ihYes, ihNo]
  | applyLaw law arguments next ih => exact ih _
  | assert goal next ih => exact ih _

theorem Code.check_entry_sound (code : Code)
    (accepted : code.check [] = true) (env : Env) : code.Safe env :=
  code.check_sound [] env accepted (by simp)

section
private def guard : LawProp := .le (.var 1) (.var 0)

private def guardedLaw : Declaration :=
  ⟨[guard], .le (.sub (.var 0) (.var 1)) (.var 0)⟩

private def proofBody : Code :=
  .applyLaw guardedLaw LawExpr.var
    (.assert guardedLaw.conclusion (.ret (.var 0)))

private def localAssertion : Code :=
  .assert (.le (.var 2) (.var 0)) (.ret (.var 2))

example : (Code.bind 2 (.sub (.var 0) (.var 1)) localAssertion).check [] = true := by
  decide

example : (Code.bind 2 (.var 1) localAssertion).check [] = false := by decide

example : (Code.branch guard (.bind 2 (.const 0) proofBody) (.ret (.var 0))).check [] =
    true := by decide

example : (Code.branch guard (.bind 0 (.const 0) proofBody) (.ret (.var 0))).check [] =
    false := by decide

example : proofBody.check [] = false := by decide

example : (Code.branch guard proofBody (.ret (.var 0))).check [] = true := by decide

example : (Code.branch guard proofBody (.ret (.var 0))).erase =
    .branch guard (.ret (.var 0)) (.ret (.var 0)) := rfl
end

end Aethel.PointLaws

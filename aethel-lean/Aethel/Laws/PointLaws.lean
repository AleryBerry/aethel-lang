import Aethel.Laws.LawAutoProver
import Aethel.Laws.StrictFloat

namespace Aethel.PointLaws
open LawAutoProver

abbrev Env := Nat → Nat

/-- A declaration carries its independently checked universal proposition.
    Its hypotheses are obligations at the application site. -/
structure Declaration where
  premises : List LawProp
  conclusion : LawProp
  deriving DecidableEq, Repr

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
  | .mul a b => .mul (substituteExpr arguments a) (substituteExpr arguments b)
  | .div a b => .div (substituteExpr arguments a) (substituteExpr arguments b)
  | .mod a b => .mod (substituteExpr arguments a) (substituteExpr arguments b)
  | .bitAnd a b => .bitAnd (substituteExpr arguments a) (substituteExpr arguments b)
  | .bitOr a b => .bitOr (substituteExpr arguments a) (substituteExpr arguments b)
  | .bitXor a b => .bitXor (substituteExpr arguments a) (substituteExpr arguments b)
  | .shiftLeft a b => .shiftLeft (substituteExpr arguments a) (substituteExpr arguments b)
  | .shiftRight a b => .shiftRight (substituteExpr arguments a) (substituteExpr arguments b)
  | .wrap bits a => .wrap bits (substituteExpr arguments a)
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

theorem rewriteWith_iff (env : Env) (fact goal : LawProp)
    (valid : fact.Holds env) : (rewriteWith fact goal).Holds env ↔ goal.Holds env := by
  cases fact with
  | eq lhs rhs =>
    cases lhs with
    | var id =>
      simp only [rewriteWith]
      have instantiated := substituteProp_holds (fun i => if i = id then rhs else .var i) env goal
      have same : argumentsEnv (fun i => if i = id then rhs else .var i) env = env := by
        funext i
        by_cases hi : i = id
        · subst i
          simpa [argumentsEnv] using (show env id = rhs.eval env from valid).symm
        · simp [argumentsEnv, hi, LawExpr.eval]
      rwa [same] at instantiated
    | _ => exact Iff.rfl
  | _ => exact Iff.rfl

theorem rewriteWith_sound (env : Env) (fact goal : LawProp)
    (valid : fact.Holds env) : (rewriteWith fact goal).Holds env → goal.Holds env :=
  (rewriteWith_iff env fact goal valid).mp

def rewriteAll (facts : List LawProp) (goal : LawProp) : LawProp :=
  facts.foldl (fun g f => rewriteWith f g) goal

theorem rewriteAll_iff (facts : List LawProp) (goal : LawProp) (env : Env)
    (valid : ∀ p ∈ facts, p.Holds env) :
    (rewriteAll facts goal).Holds env ↔ goal.Holds env := by
  unfold rewriteAll
  induction facts generalizing goal with
  | nil => exact Iff.rfl
  | cons f rest ih =>
    simp only [List.foldl_cons]
    have hf : f.Holds env := valid f (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.Holds env := fun p hp => valid p (List.mem_cons_of_mem _ hp)
    exact (ih (rewriteWith f goal) hrest).trans (rewriteWith_iff env f goal hf)

private def flattenAndOne : LawProp → List LawProp
  | .and p q => flattenAndOne p ++ flattenAndOne q
  | p => [p]

private theorem flattenAndOne_sound (env : Env) (p : LawProp) (hp : p.Holds env) :
    ∀ q ∈ flattenAndOne p, q.Holds env := by
  induction p with
  | and p q ihp ihq =>
    intro r hr
    rcases List.mem_append.mp hr with hL | hR
    · exact ihp hp.1 r hL
    · exact ihq hp.2 r hR
  | tt | ff | eq | ne | le | lt | not | or | imp =>
    intro r hr
    simp only [flattenAndOne, List.mem_singleton] at hr
    subst hr
    exact hp

private def flattenAnd (facts : List LawProp) : List LawProp :=
  facts.flatMap flattenAndOne

private theorem flattenAnd_sound (env : Env) (facts : List LawProp)
    (valid : ∀ p ∈ facts, p.Holds env) :
    ∀ q ∈ flattenAnd facts, q.Holds env := by
  intro q hq
  obtain ⟨p, hp, hqMem⟩ := List.mem_flatMap.mp hq
  exact flattenAndOne_sound env p (valid p hp) q hqMem

private def factVarUpperBound (id : Nat) : LawProp → Option Nat
  | .le (.var v) (.const m) => if v == id then some m else none
  | .eq (.var v) (.const m) => if v == id then some m else none
  | .lt (.var v) (.const m) => if v == id && 0 < m then some (m - 1) else none
  | .eq (.add (.var v) _) (.const m) => if v == id then some m else none
  | .eq (.add _ (.var v)) (.const m) => if v == id then some m else none
  | .not (.lt (.const m) (.var v)) => if v == id then some m else none
  | .not (.le (.const m) (.var v)) => if v == id && 0 < m then some (m - 1) else none
  | _ => none

private theorem factVarUpperBound_sound (id m : Nat) (f : LawProp) (env : Env)
    (hFound : factVarUpperBound id f = some m) (hF : f.Holds env) : env id ≤ m := by
  unfold factVarUpperBound at hFound
  split at hFound
  · next v c =>
    by_cases hEq : (v == id) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hFound
      have hv : v = id := beq_iff_eq.mp hEq
      subst hv; subst hFound; exact hF
    · simp [hEq] at hFound
  · next v c =>
    by_cases hEq : (v == id) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hFound
      have hv : v = id := beq_iff_eq.mp hEq
      subst hv; subst hFound; exact Nat.le_of_eq hF
    · simp [hEq] at hFound
  · next v c =>
    by_cases hEq : (v == id) = true
    · simp only [hEq, Bool.true_and] at hFound
      by_cases hPos : 0 < c
      · simp only [decide_eq_true_eq.mpr hPos, ↓reduceIte, Option.some.injEq] at hFound
        have hv : v = id := beq_iff_eq.mp hEq
        subst hv; subst hFound
        have hLt : env v < c := hF
        omega
      · simp [hPos] at hFound
    · simp [hEq] at hFound
  · next v y c =>
    by_cases hEq : (v == id) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hFound
      have hv : v = id := beq_iff_eq.mp hEq
      subst hv; subst hFound
      have hSum : env v + y.eval env = c := hF
      omega
    · simp [hEq] at hFound
  · next x c =>
    split at hFound
    · next hEq =>
      cases hFound
      have hv := beq_iff_eq.mp hEq
      rw [hv] at hF
      dsimp [LawProp.Holds, LawExpr.eval] at hF
      omega
    · cases hFound
  · next m' v =>
    split at hFound
    · next hEq =>
      cases hFound
      have hv := beq_iff_eq.mp hEq
      rw [hv] at hF
      dsimp [LawProp.Holds, LawExpr.eval] at hF
      omega
    · cases hFound
  · next m' v =>
    split at hFound
    · next hEq =>
      cases hFound
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEq
      rw [hEq.1] at hF
      dsimp [LawProp.Holds, LawExpr.eval] at hF
      omega
    · cases hFound
  · cases hFound

private def varUpperBound (facts : List LawProp) (id : Nat) : Option Nat :=
  facts.foldl (fun acc f =>
    match factVarUpperBound id f with
    | none => acc
    | some m => match acc with | none => some m | some a => some (Nat.min a m)) none

private theorem varUpperBound_foldl_sound (facts : List LawProp) (id m : Nat) (env : Env)
    (init : Option Nat) (hInit : ∀ a, init = some a → env id ≤ a)
    (valid : ∀ p ∈ facts, p.Holds env)
    (hFold : facts.foldl (fun acc f => match factVarUpperBound id f with
      | none => acc | some m => match acc with | none => some m | some a => some (Nat.min a m)) init = some m) :
    env id ≤ m := by
  induction facts generalizing init with
  | nil => exact hInit m hFold
  | cons f rest ih =>
    simp only [List.foldl_cons] at hFold
    apply ih _ _ (fun p hp => valid p (List.mem_cons_of_mem _ hp)) hFold
    intro a ha
    cases hB : factVarUpperBound id f with
    | none => rw [hB] at ha; exact hInit a ha
    | some m' =>
      have hf : env id ≤ m' := factVarUpperBound_sound id m' f env hB (valid f (List.mem_cons_self ..))
      rw [hB] at ha
      cases init with
      | none => cases ha; exact hf
      | some a0 => cases ha; exact Nat.le_min.mpr ⟨hInit a0 rfl, hf⟩

private theorem varUpperBound_sound (facts : List LawProp) (id m : Nat) (env : Env)
    (hFound : varUpperBound facts id = some m) (valid : ∀ p ∈ facts, p.Holds env) : env id ≤ m :=
  varUpperBound_foldl_sound facts id m env none (fun _ h => by cases h) valid hFound

private def upperBoundOf (facts : List LawProp) : LawExpr → Option Nat
  | .const n => some n
  | .var id => varUpperBound facts id
  | .add a b =>
    match upperBoundOf facts a, upperBoundOf facts b with
    | some ma, some mb => some (ma + mb)
    | _, _ => none
  | .sub a _ => upperBoundOf facts a
  | .mulConst c a => (upperBoundOf facts a).map (c * ·)
  | .mul a b =>
    match upperBoundOf facts a, upperBoundOf facts b with
    | some ma, some mb => some (ma * mb)
    | _, _ => none
  | .min a b =>
    match upperBoundOf facts a, upperBoundOf facts b with
    | some ma, some mb => some (Nat.min ma mb)
    | some ma, none => some ma
    | none, some mb => some mb
    | none, none => none
  | .max a b =>
    match upperBoundOf facts a, upperBoundOf facts b with
    | some ma, some mb => some (Nat.max ma mb)
    | _, _ => none
  | .div _ _ | .mod _ _ | .bitAnd _ _ | .bitOr _ _ | .bitXor _ _
  | .shiftLeft _ _ | .shiftRight _ _ | .wrap _ _ => none

private theorem upperBoundOf_sound (facts : List LawProp) (e : LawExpr) (m : Nat) (env : Env)
    (hFound : upperBoundOf facts e = some m) (valid : ∀ p ∈ facts, p.Holds env) :
    e.eval env ≤ m := by
  induction e generalizing m with
  | const n => cases hFound; exact Nat.le_refl _
  | var id => exact varUpperBound_sound facts id m env hFound valid
  | add a b iha ihb =>
    dsimp [upperBoundOf] at hFound
    cases ha : upperBoundOf facts a <;> cases hb : upperBoundOf facts b <;>
      rw [ha, hb] at hFound <;> simp only at hFound <;> try cases hFound
    exact Nat.add_le_add (iha _ ha) (ihb _ hb)
  | sub a b iha _ =>
    dsimp [upperBoundOf] at hFound
    exact Nat.le_trans (Nat.sub_le _ _) (iha m hFound)
  | mulConst c a iha =>
    dsimp [upperBoundOf] at hFound
    cases ha : upperBoundOf facts a <;> rw [ha] at hFound
    · cases hFound
    · cases hFound; exact Nat.mul_le_mul_left c (iha _ ha)
  | mul a b iha ihb =>
    dsimp [upperBoundOf] at hFound
    cases ha : upperBoundOf facts a <;> cases hb : upperBoundOf facts b <;>
      rw [ha, hb] at hFound <;> simp only at hFound <;> try cases hFound
    exact Nat.mul_le_mul (iha _ ha) (ihb _ hb)
  | min a b iha ihb =>
    dsimp [upperBoundOf] at hFound
    cases ha : upperBoundOf facts a <;> cases hb : upperBoundOf facts b <;>
      rw [ha, hb] at hFound <;> simp only at hFound <;> try cases hFound
    · exact Nat.le_trans (Nat.min_le_right _ _) (ihb _ hb)
    · exact Nat.le_trans (Nat.min_le_left _ _) (iha _ ha)
    · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (iha _ ha),
        Nat.le_trans (Nat.min_le_right _ _) (ihb _ hb)⟩
  | max a b iha ihb =>
    dsimp [upperBoundOf] at hFound
    cases ha : upperBoundOf facts a <;> cases hb : upperBoundOf facts b <;>
      rw [ha, hb] at hFound <;> simp only at hFound <;> try cases hFound
    exact Nat.max_le.mpr ⟨Nat.le_trans (iha _ ha) (Nat.le_max_left _ _),
      Nat.le_trans (ihb _ hb) (Nat.le_max_right _ _)⟩
  | div _ _ | mod _ _ | bitAnd _ _ | bitOr _ _ | bitXor _ _
  | shiftLeft _ _ | shiftRight _ _ | wrap _ _ =>
    simp only [upperBoundOf] at hFound
    cases hFound

private def proveBoundDirect (facts : List LawProp) : LawProp → Bool
  | .lt lhs (.const k) =>
    match upperBoundOf facts lhs with
    | some m => decide (m < k)
    | none => false
  | .le lhs (.const k) =>
    match upperBoundOf facts lhs with
    | some m => decide (m ≤ k)
    | none => false
  | _ => false

private theorem proveBoundDirect_sound (facts : List LawProp) (goal : LawProp) (env : Env)
    (hPrv : proveBoundDirect facts goal = true) (valid : ∀ p ∈ facts, p.Holds env) :
    goal.Holds env := by
  unfold proveBoundDirect at hPrv
  split at hPrv
  · next lhs k =>
    cases hU : upperBoundOf facts lhs <;> rw [hU] at hPrv
    · cases hPrv
    · exact Nat.lt_of_le_of_lt (upperBoundOf_sound facts lhs _ env hU valid) (of_decide_eq_true hPrv)
  · next lhs k =>
    cases hU : upperBoundOf facts lhs <;> rw [hU] at hPrv
    · cases hPrv
    · exact Nat.le_trans (upperBoundOf_sound facts lhs _ env hU valid) (of_decide_eq_true hPrv)
  · cases hPrv

private def provePointSimple (facts : List LawProp) (goal : LawProp) : Bool :=
  let flat := flattenAnd facts
  let enriched := flat ++ flat.map (rewriteAll flat)
  let goal' := rewriteAll flat goal
  proveBoundDirect flat goal ||
    autoProveNorm flat 12 goal ||
    autoProveNorm enriched 12 goal' ||
    flat.any (fun fact => autoProveNorm flat 12 (rewriteWith fact goal))

private theorem provePointSimple_sound (facts : List LawProp) (goal : LawProp) (env : Env)
    (accepted : provePointSimple facts goal = true) (valid : ∀ p ∈ facts, p.Holds env) :
    goal.Holds env := by
  have hFlat : ∀ p ∈ flattenAnd facts, p.Holds env := flattenAnd_sound env facts valid
  simp only [provePointSimple, Bool.or_eq_true, List.any_eq_true] at accepted
  rcases accepted with ((boundDirect | direct) | rewrittenAll) | ⟨fact, member, rewritten⟩
  · exact proveBoundDirect_sound (flattenAnd facts) goal env boundDirect hFlat
  · exact autoProveNorm_sound direct env hFlat
  · have hEnriched : ∀ p ∈ flattenAnd facts ++ (flattenAnd facts).map (rewriteAll (flattenAnd facts)), p.Holds env := by
      intro p hp
      rcases List.mem_append.mp hp with hOrig | hMap
      · exact hFlat p hOrig
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hMap
        exact (rewriteAll_iff (flattenAnd facts) q env hFlat).mpr (hFlat q hq)
    exact (rewriteAll_iff (flattenAnd facts) goal env hFlat).mp (autoProveNorm_sound rewrittenAll env hEnriched)
  · exact rewriteWith_sound env fact goal (hFlat fact member)
      (autoProveNorm_sound rewritten env hFlat)

private def splitOrFact : List LawProp → Option (LawProp × LawProp × List LawProp)
  | [] => none
  | .or p q :: rest => some (p, q, rest)
  | h :: rest => (splitOrFact rest).map fun (p, q, tail) => (p, q, h :: tail)

private theorem splitOrFact_sound (facts : List LawProp) {p q : LawProp} {rest : List LawProp}
    (hSplit : splitOrFact facts = some (p, q, rest)) (env : Env)
    (valid : ∀ h ∈ facts, h.Holds env) :
    (p.Holds env ∨ q.Holds env) ∧ (∀ h ∈ rest, h.Holds env) := by
  induction facts generalizing rest with
  | nil => cases hSplit
  | cons f fs ih =>
    cases f with
    | or a b =>
      simp only [splitOrFact, Option.some.injEq, Prod.mk.injEq] at hSplit
      rcases hSplit with ⟨rfl, rfl, rfl⟩
      exact ⟨valid (.or a b) (List.mem_cons_self ..), fun h hh => valid h (List.mem_cons_of_mem _ hh)⟩
    | _ =>
      dsimp [splitOrFact] at hSplit
      obtain ⟨⟨p', q', tail⟩, hRec, hEq⟩ := Option.map_eq_some_iff.mp hSplit
      cases hEq
      have hRest := ih hRec (fun h hh => valid h (List.mem_cons_of_mem _ hh))
      refine ⟨hRest.1, fun h hh => ?_⟩
      rcases List.mem_cons.mp hh with rfl | hTail
      · exact valid _ (List.mem_cons_self ..)
      · exact hRest.2 h hTail

private def provePointSplit (depth : Nat) (facts : List LawProp) (goal : LawProp) : Bool :=
  if provePointSimple facts goal then true
  else match depth with
    | 0 => false
    | d + 1 =>
      match splitOrFact facts with
      | none => false
      | some (p, q, rest) =>
        provePointSplit d (p :: rest) goal && provePointSplit d (q :: rest) goal

private theorem provePointSplit_sound (depth : Nat) (facts : List LawProp) (goal : LawProp) (env : Env)
    (accepted : provePointSplit depth facts goal = true) (valid : ∀ p ∈ facts, p.Holds env) :
    goal.Holds env := by
  induction depth generalizing facts with
  | zero =>
    unfold provePointSplit at accepted
    split at accepted
    · next hS => exact provePointSimple_sound facts goal env hS valid
    · cases accepted
  | succ d ih =>
    unfold provePointSplit at accepted
    split at accepted
    · next hS => exact provePointSimple_sound facts goal env hS valid
    · cases hSplit : splitOrFact facts with
      | none => rw [hSplit] at accepted; cases accepted
      | some pair =>
        rcases pair with ⟨p, q, rest⟩
        rw [hSplit] at accepted
        simp only [Bool.and_eq_true] at accepted
        obtain ⟨hOr, hRest⟩ := splitOrFact_sound facts hSplit env valid
        rcases hOr with hp | hq
        · exact ih (p :: rest) accepted.1 (fun h hh => by
            rcases List.mem_cons.mp hh with rfl | hMem
            · exact hp
            · exact hRest h hMem)
        · exact ih (q :: rest) accepted.2 (fun h hh => by
            rcases List.mem_cons.mp hh with rfl | hMem
            · exact hq
            · exact hRest h hMem)

def provePoint (facts : List LawProp) (goal : LawProp) : Bool :=
  provePointSplit 2 facts goal

theorem provePoint_sound (facts : List LawProp) (goal : LawProp) (env : Env)
    (accepted : provePoint facts goal = true) (valid : ∀ p ∈ facts, p.Holds env) :
    goal.Holds env :=
  provePointSplit_sound 2 facts goal env accepted valid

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
  | cont
  | unreachable
  | bind (id : Nat) (value : LawExpr) (next : Code)
  | floatBin (id : Nat) (kind : Aethel.StrictFloat.Kind) (op : Aethel.StrictFloat.BinOp)
      (lhs rhs : LawExpr) (next : Code)
  | callBind (id : Nat) (callee : String) (args : List LawExpr) (next : Code)
  | branch (guard : LawProp) (yes no : Code)
  | ifJoin (guard : LawProp) (yes no next : Code)
  | whileLoop (guard : LawProp) (modified : List Nat) (measure : LawExpr) (body : Code) (updates : List (Nat × LawExpr)) (next : Code)
  | forRange (idx : Nat) (lo hi : LawExpr) (modified : List Nat) (body : Code) (updates : List (Nat × LawExpr)) (next : Code)
  | applyLaw (law : Declaration) (arguments : Nat → LawExpr) (next : Code)
  | assert (goal : LawProp) (next : Code)

def update (env : Env) (id value : Nat) : Env :=
  fun i => if i = id then value else env i

/-- The right-hand side of a binding is evaluated before the write. -/
def LawExpr.avoids (id : Nat) : LawExpr → Bool
  | .var i => i != id
  | .const _ => true
  | .add a b | .sub a b | .min a b | .max a b => avoids id a && avoids id b
  | .mul a b | .div a b | .mod a b | .bitAnd a b | .bitOr a b | .bitXor a b
  | .shiftLeft a b | .shiftRight a b => avoids id a && avoids id b
  | .wrap _ a => avoids id a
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

def filterAvoids (id : Nat) : LawProp → LawProp
  | .and p q => .and (filterAvoids id p) (filterAvoids id q)
  | .or p q => .or (filterAvoids id p) (filterAvoids id q)
  | p => if LawProp.avoids id p then p else .tt

theorem filterAvoids_sound (id : Nat) (p : LawProp) (env : Env) (value : Nat)
    (valid : p.Holds env) : (filterAvoids id p).Holds (update env id value) := by
  induction p with
  | and p q ihp ihq => exact ⟨ihp valid.1, ihq valid.2⟩
  | or p q ihp ihq =>
    rcases valid with hp | hq
    · exact Or.inl (ihp hp)
    · exact Or.inr (ihq hq)
  | tt => trivial
  | ff => exact valid
  | eq a b =>
    dsimp [filterAvoids]
    split
    · next h => exact (LawProp.holds_update_of_avoids (.eq a b) env id value h).mpr valid
    · trivial
  | ne a b =>
    dsimp [filterAvoids]
    split
    · next h => exact (LawProp.holds_update_of_avoids (.ne a b) env id value h).mpr valid
    · trivial
  | le a b =>
    dsimp [filterAvoids]
    split
    · next h => exact (LawProp.holds_update_of_avoids (.le a b) env id value h).mpr valid
    · trivial
  | lt a b =>
    dsimp [filterAvoids]
    split
    · next h => exact (LawProp.holds_update_of_avoids (.lt a b) env id value h).mpr valid
    · trivial
  | not a =>
    dsimp [filterAvoids]
    split
    · next h => exact (LawProp.holds_update_of_avoids (.not a) env id value h).mpr valid
    · trivial
  | imp a b =>
    dsimp [filterAvoids]
    split
    · next h => exact (LawProp.holds_update_of_avoids (.imp a b) env id value h).mpr valid
    · trivial

def conjProps : List LawProp → LawProp
  | [] => .tt
  | [p] => p
  | p :: ps => .and p (conjProps ps)

theorem conjProps_sound (ps : List LawProp) (env : Env)
    (valid : ∀ p ∈ ps, p.Holds env) : (conjProps ps).Holds env := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    cases ps with
    | nil => exact valid p (List.mem_cons_self ..)
    | cons q qs =>
      exact ⟨valid p (List.mem_cons_self ..), ih (fun r hr => valid r (List.mem_cons_of_mem _ hr))⟩

def joinFacts : Option (List LawProp) → Option (List LawProp) → Option (List LawProp)
  | none, none => none
  | none, some fNo => some fNo
  | some fYes, none => some fYes
  | some fYes, some fNo =>
    let shared := (fYes.filter (fun p => fNo.contains p || provePoint fNo p) ++
      fNo.filter (fun p => !fYes.contains p && provePoint fYes p)).eraseDups
    let yesOnly := fYes.filter (fun p => !shared.contains p)
    let noOnly := fNo.filter (fun p => !shared.contains p)
    some (.or (conjProps yesOnly) (conjProps noOnly) :: shared)

theorem joinFacts_sound (fYes fNo : Option (List LawProp)) (outFacts : List LawProp)
    (hJoin : joinFacts fYes fNo = some outFacts) (env : Env)
    (hBranch : (∃ ys, fYes = some ys ∧ ∀ p ∈ ys, p.Holds env) ∨
      (∃ ns, fNo = some ns ∧ ∀ p ∈ ns, p.Holds env)) :
    ∀ p ∈ outFacts, p.Holds env := by
  cases fYes with
  | none =>
    cases fNo with
    | none => cases hJoin
    | some ns =>
      cases hJoin
      rcases hBranch with ⟨ys, hEq, _⟩ | ⟨ns', hEq, hValid⟩
      · cases hEq
      · cases hEq; exact hValid
  | some ys =>
    cases fNo with
    | none =>
      cases hJoin
      rcases hBranch with ⟨ys', hEq, hValid⟩ | ⟨ns, hEq, _⟩
      · cases hEq; exact hValid
      · cases hEq
    | some ns =>
      dsimp [joinFacts] at hJoin
      cases hJoin
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hShared
      · rcases hBranch with ⟨ys', hEq, hValid⟩ | ⟨ns', hEq, hValid⟩
        · cases hEq
          exact Or.inl (conjProps_sound _ env fun q hq =>
            hValid q (List.mem_filter.mp hq).1)
        · cases hEq
          exact Or.inr (conjProps_sound _ env fun q hq =>
            hValid q (List.mem_filter.mp hq).1)
      · have hMem := List.mem_eraseDups.mp hShared
        rcases List.mem_append.mp hMem with hL | hR
        · obtain ⟨hInY, hCond⟩ := List.mem_filter.mp hL
          rcases hBranch with ⟨ys', hEq, hValid⟩ | ⟨ns', hEq, hValid⟩
          · cases hEq; exact hValid p hInY
          · cases hEq
            rcases Bool.or_eq_true_iff.mp hCond with hCont | hPrv
            · exact hValid p (List.contains_iff_mem.mp hCont)
            · exact provePoint_sound ns p env hPrv hValid
        · obtain ⟨hInN, hCond⟩ := List.mem_filter.mp hR
          rcases hBranch with ⟨ys', hEq, hValid⟩ | ⟨ns', hEq, hValid⟩
          · cases hEq
            have hPrv := (Bool.and_eq_true .. |>.mp hCond).2
            exact provePoint_sound ys p env hPrv hValid
          · cases hEq; exact hValid p hInN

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

inductive ExecResult (S : Type) where
  | cont (state : S)
  | ret (value : Nat)
  deriving Repr, DecidableEq

def filterAvoidsMany (ids : List Nat) (p : LawProp) : LawProp :=
  ids.foldr filterAvoids p

theorem filterAvoidsMany_sound (ids : List Nat) (p : LawProp) (env env' : Env)
    (hAgree : ∀ i, i ∉ ids → env' i = env i) (hP : p.Holds env) :
    (filterAvoidsMany ids p).Holds env' := by
  induction ids generalizing env' with
  | nil =>
    have hEq : env' = env := funext (fun i => hAgree i (by simp))
    rw [hEq]; exact hP
  | cons id rest ih =>
    dsimp [filterAvoidsMany]
    have hRest : (filterAvoidsMany rest p).Holds (update env' id (env id)) := by
      apply ih
      intro i hi
      dsimp [update]
      split
      · next hEq => rw [hEq]
      · next hNe => exact hAgree i (by simp [hNe, hi])
    have hUpd := filterAvoids_sound id (filterAvoidsMany rest p) (update env' id (env id)) (env' id) hRest
    have hFun : update (update env' id (env id)) id (env' id) = env' := by
      funext i; dsimp [update]; split <;> simp_all
    rwa [hFun] at hUpd

def updatesSubst (updates : List (Nat × LawExpr)) : Nat → LawExpr :=
  fun i => match updates.find? (fun p => p.1 == i) with
    | some (_, e) => e
    | none => .var i

def applyUpdates (updates : List (Nat × LawExpr)) (env : Env) : Env :=
  argumentsEnv (updatesSubst updates) env

theorem applyUpdates_eq_of_not_mem (updates : List (Nat × LawExpr)) (env : Env) (i : Nat)
    (hNot : i ∉ updates.map Prod.fst) : applyUpdates updates env i = env i := by
  dsimp [applyUpdates, argumentsEnv, updatesSubst]
  cases hFind : updates.find? (fun p => p.1 == i) with
  | none => rfl
  | some p =>
    have hMem := List.mem_of_find?_eq_some hFind
    have hEq : p.1 = i := by simpa using List.find?_some hFind
    exact False.elim (hNot (hEq ▸ List.mem_map_of_mem hMem))

theorem applyUpdates_singleton (id : Nat) (e : LawExpr) (env : Env) :
    applyUpdates [(id, e)] env = update env id (e.eval env) := by
  funext i
  dsimp [applyUpdates, argumentsEnv, updatesSubst, update]
  by_cases h : id = i
  · subst h; simp
  · have hNe : (id == i) = false := beq_false_of_ne h
    simp [hNe, Ne.symm h, LawExpr.eval]

theorem LawExpr.eval_congr_of_avoids (e : LawExpr) (env env' : Env)
    (h : ∀ v, LawExpr.avoids v e = false → env' v = env v) : e.eval env' = e.eval env := by
  induction e with
  | var id => exact h id (by simp [LawExpr.avoids])
  | const _ => rfl
  | add a b iha ihb =>
    simp only [LawExpr.eval]
    rw [iha (fun v hv => h v (by simp [LawExpr.avoids, hv])),
        ihb (fun v hv => h v (by simp [LawExpr.avoids, hv]))]
  | sub a b iha ihb =>
    simp only [LawExpr.eval]
    rw [iha (fun v hv => h v (by simp [LawExpr.avoids, hv])),
        ihb (fun v hv => h v (by simp [LawExpr.avoids, hv]))]
  | mulConst c a iha =>
    simp only [LawExpr.eval]
    rw [iha (fun v hv => h v (by simp [LawExpr.avoids, hv]))]
  | min a b iha ihb =>
    simp only [LawExpr.eval]
    rw [iha (fun v hv => h v (by simp [LawExpr.avoids, hv])),
        ihb (fun v hv => h v (by simp [LawExpr.avoids, hv]))]
  | max a b iha ihb =>
    simp only [LawExpr.eval]
    rw [iha (fun v hv => h v (by simp [LawExpr.avoids, hv])),
        ihb (fun v hv => h v (by simp [LawExpr.avoids, hv]))]
  | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
  | bitAnd a b iha ihb | bitOr a b iha ihb | bitXor a b iha ihb
  | shiftLeft a b iha ihb | shiftRight a b iha ihb =>
    simp only [LawExpr.eval]
    rw [iha (fun v hv => h v (by simp [LawExpr.avoids, hv])),
        ihb (fun v hv => h v (by simp [LawExpr.avoids, hv]))]
  | wrap bits a iha =>
    simp only [LawExpr.eval]
    rw [iha (fun v hv => h v (by simp [LawExpr.avoids, hv]))]

def runWhileAux (guard : LawProp) (runBody : Env → ExecResult Env)
    (updates : List (Nat × LawExpr)) : Nat → Env → ExecResult Env
  | 0, env => .cont env
  | fuel + 1, env =>
    if guard.evalBool env then
      match runBody env with
      | .cont env' => runWhileAux guard runBody updates fuel (applyUpdates updates env')
      | .ret v => .ret v
    else .cont env

def runForAux (idx : Nat) (runBody : Env → ExecResult Env)
    (updates : List (Nat × LawExpr)) : Nat → Env → ExecResult Env
  | 0, env => .cont env
  | steps + 1, env =>
    match runBody env with
    | .cont env' =>
      runForAux idx runBody updates steps (applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env')
    | .ret v => .ret v

/-- The runtime semantics erase assertions. -/
def Code.runAuxWith (fnEnv : String → List Nat → Nat) (env : Env) : Code → ExecResult Env
  | .ret value => .ret (value.eval env)
  | .cont => .cont env
  | .unreachable => .ret 0
  | .bind id value next => next.runAuxWith fnEnv (update env id (value.eval env))
  | .floatBin id kind op lhs rhs next =>
    next.runAuxWith fnEnv (update env id (Aethel.StrictFloat.evalNat kind op (lhs.eval env) (rhs.eval env)))
  | .callBind id callee args next =>
    next.runAuxWith fnEnv (update env id (fnEnv callee (args.map (·.eval env))))
  | .branch guard yes no =>
    if guard.evalBool env then yes.runAuxWith fnEnv env else no.runAuxWith fnEnv env
  | .ifJoin guard yes no next =>
    match (if guard.evalBool env then yes.runAuxWith fnEnv env else no.runAuxWith fnEnv env) with
    | .cont env' => next.runAuxWith fnEnv env'
    | .ret v => .ret v
  | .whileLoop guard _ measure body updates next =>
    match runWhileAux guard (fun e => body.runAuxWith fnEnv e) updates (measure.eval env + 1) env with
    | .cont env' => next.runAuxWith fnEnv env'
    | .ret v => .ret v
  | .forRange idx lo hi _ body updates next =>
    let loVal := lo.eval env
    let hiVal := hi.eval env
    match runForAux idx (fun e => body.runAuxWith fnEnv e) updates (hiVal - loVal) (update env idx loVal) with
    | .cont env' => next.runAuxWith fnEnv env'
    | .ret v => .ret v
  | .applyLaw _ _ next | .assert _ next => next.runAuxWith fnEnv env

def Code.runAux (env : Env) (code : Code) : ExecResult Env :=
  code.runAuxWith (fun _ _ => 0) env

def Code.run (env : Env) (code : Code) : Nat :=
  match code.runAux env with
  | .ret value => value
  | .cont _ => 0

/-- Every assertion on the actual execution path holds, and no unreachable branch is entered. -/
def Code.Safe (env : Env) : Code → Prop
  | .ret _ | .cont => True
  | .unreachable => False
  | .bind id value next => next.Safe (update env id (value.eval env))
  | .floatBin id kind op lhs rhs next =>
    next.Safe (update env id (Aethel.StrictFloat.evalNat kind op (lhs.eval env) (rhs.eval env)))
  | .callBind id _ _ next => ∀ v, next.Safe (update env id v)
  | .branch guard yes no =>
    (guard.Holds env → yes.Safe env) ∧ (¬ guard.Holds env → no.Safe env)
  | .ifJoin guard yes no next =>
    (guard.Holds env → yes.Safe env ∧ (∀ env', yes.runAux env = .cont env' → next.Safe env')) ∧
    (¬ guard.Holds env → no.Safe env ∧ (∀ env', no.runAux env = .cont env' → next.Safe env'))
  | .whileLoop _ _ _ _ _ _ | .forRange _ _ _ _ _ _ _ => True
  | .applyLaw law arguments next =>
    (∀ p ∈ law.premises, (substituteProp arguments p).Holds env) ∧
    (substituteProp arguments law.conclusion).Holds env ∧ next.Safe env
  | .assert goal next => goal.Holds env ∧ next.Safe env

def Code.checkBlock (facts : List LawProp) : Code → Option (Option (List LawProp))
  | .ret _ => some none
  | .cont => some (some facts)
  | .unreachable => if provePoint facts .ff then some none else none
  | .bind id value next =>
    next.checkBlock (bindingFacts id value ++ facts.map (filterAvoids id))
  | .floatBin id kind _op _lhs _rhs next =>
    next.checkBlock (.lt (.var id) (.const (2 ^ kind.format.numBits)) :: facts.map (filterAvoids id))
  | .callBind id _ _ next =>
    next.checkBlock (facts.map (filterAvoids id))
  | .branch guard yes no =>
    match yes.checkBlock (guard :: facts) with
    | none => none
    | some outYes =>
      match no.checkBlock (.not guard :: facts) with
      | none => none
      | some outNo => some (joinFacts outYes outNo)
  | .ifJoin guard yes no next =>
    match yes.checkBlock (guard :: facts) with
    | none => none
    | some outYes =>
      match no.checkBlock (.not guard :: facts) with
      | none => none
      | some outNo =>
        match joinFacts outYes outNo with
        | none => some none
        | some joined => next.checkBlock joined
  | .whileLoop _ _ _ _ _ _ | .forRange _ _ _ _ _ _ _ => none
  | .applyLaw law arguments next =>
    if law.checkApplication arguments facts then
      next.checkBlock (substituteProp arguments law.conclusion :: facts)
    else none
  | .assert goal next =>
    if provePoint facts goal then next.checkBlock (goal :: facts) else none

def Code.check (facts : List LawProp) (code : Code) : Bool :=
  (code.checkBlock facts).isSome

theorem Code.checkBlock_sound (code : Code) (facts : List LawProp) (out : Option (List LawProp))
    (env : Env) (accepted : code.checkBlock facts = some out)
    (valid : ∀ p ∈ facts, p.Holds env) :
    code.Safe env ∧
      (∀ env', code.runAux env = .cont env' →
        ∃ outFacts, out = some outFacts ∧ ∀ p ∈ outFacts, p.Holds env') := by
  induction code generalizing facts out env with
  | ret value =>
    cases accepted
    exact ⟨trivial, fun _ h => by cases h⟩
  | whileLoop _ _ _ _ _ _ | forRange _ _ _ _ _ _ _ => cases accepted
  | cont =>
    cases accepted
    exact ⟨trivial, fun env' h => by cases h; exact ⟨facts, rfl, valid⟩⟩
  | unreachable =>
    dsimp [Code.checkBlock] at accepted
    split at accepted
    · next hPrv => exact False.elim (provePoint_sound facts .ff env hPrv valid)
    · cases accepted
  | bind id value next ih =>
    exact ih (bindingFacts id value ++ facts.map (filterAvoids id)) out
      (update env id (value.eval env)) accepted (fun p hp => by
        rcases List.mem_append.mp hp with fresh | retained
        · exact bindingFacts_sound env id value p fresh
        · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp retained
          exact filterAvoids_sound id old env (value.eval env) (valid old hOld))
  | floatBin id kind op lhs rhs next ih =>
    have hFacts : ∀ p ∈ (.lt (.var id) (.const (2 ^ kind.format.numBits)) ::
        facts.map (filterAvoids id)), p.Holds
        (update env id (Aethel.StrictFloat.evalNat kind op (lhs.eval env) (rhs.eval env))) := by
      intro p hp
      rcases List.mem_cons.mp hp with heq | hretained
      · subst p
        simp only [LawProp.Holds, LawExpr.eval, update, ↓reduceIte]
        exact Aethel.StrictFloat.evalNat_lt kind op _ _
      · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hretained
        exact filterAvoids_sound id old env _ (valid old hOld)
    have hNext := ih _ out _ accepted hFacts
    constructor
    · simpa [Code.Safe, Code.runAuxWith] using hNext.1
    · simpa [Code.runAux, Code.runAuxWith] using hNext.2
  | callBind id callee args next ih =>
    constructor
    · intro v
      exact (ih (facts.map (filterAvoids id)) out (update env id v) accepted (fun p hp => by
        obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hp
        exact filterAvoids_sound id old env v (valid old hOld))).1
    · intro env' hRun
      exact (ih (facts.map (filterAvoids id)) out (update env id 0) accepted (fun p hp => by
        obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hp
        exact filterAvoids_sound id old env 0 (valid old hOld))).2 env' hRun
  | branch guard yes no ihYes ihNo =>
    dsimp [Code.checkBlock] at accepted
    cases hYes : yes.checkBlock (guard :: facts) with
    | none => rw [hYes] at accepted; cases accepted
    | some outYes =>
      rw [hYes] at accepted
      cases hNo : no.checkBlock (.not guard :: facts) with
      | none => rw [hNo] at accepted; cases accepted
      | some outNo =>
        rw [hNo] at accepted
        cases accepted
        have hY := fun (hG : guard.Holds env) =>
          ihYes (guard :: facts) outYes env hYes (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hG
            · exact valid p hp')
        have hN := fun (hNg : ¬ guard.Holds env) =>
          ihNo (.not guard :: facts) outNo env hNo (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hNg
            · exact valid p hp')
        refine ⟨⟨fun hG => (hY hG).1, fun hNg => (hN hNg).1⟩, fun env' hRun => ?_⟩
        dsimp [Code.runAux, Code.runAuxWith] at hRun
        split at hRun
        · next hBool =>
          have hG := (LawProp.evalBool_eq_true_iff env guard).mp hBool
          obtain ⟨ys, hOutY, hValidY⟩ := (hY hG).2 env' hRun
          have hJoin : ∃ joined, joinFacts outYes outNo = some joined := by
            subst hOutY
            cases outNo <;> simp [joinFacts]
          obtain ⟨joined, hJ⟩ := hJoin
          exact ⟨joined, hJ, joinFacts_sound outYes outNo joined hJ env' (Or.inl ⟨ys, hOutY, hValidY⟩)⟩
        · next hBool =>
          have hNg := (LawProp.evalBool_eq_false_iff env guard).mp (Bool.eq_false_iff.mpr hBool)
          obtain ⟨ns, hOutN, hValidN⟩ := (hN hNg).2 env' hRun
          have hJoin : ∃ joined, joinFacts outYes outNo = some joined := by
            subst hOutN
            cases outYes <;> simp [joinFacts]
          obtain ⟨joined, hJ⟩ := hJoin
          exact ⟨joined, hJ, joinFacts_sound outYes outNo joined hJ env' (Or.inr ⟨ns, hOutN, hValidN⟩)⟩
  | ifJoin guard yes no next ihYes ihNo ihNext =>
    dsimp [Code.checkBlock] at accepted
    cases hYes : yes.checkBlock (guard :: facts) with
    | none => rw [hYes] at accepted; cases accepted
    | some outYes =>
      rw [hYes] at accepted
      dsimp only at accepted
      cases hNo : no.checkBlock (.not guard :: facts) with
      | none => rw [hNo] at accepted; cases accepted
      | some outNo =>
        rw [hNo] at accepted
        dsimp only at accepted
        have hY := fun (hG : guard.Holds env) =>
          ihYes (guard :: facts) outYes env hYes (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hG
            · exact valid p hp')
        have hN := fun (hNg : ¬ guard.Holds env) =>
          ihNo (.not guard :: facts) outNo env hNo (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hNg
            · exact valid p hp')
        cases hJF : joinFacts outYes outNo with
        | none =>
          rw [hJF] at accepted
          dsimp only at accepted
          cases accepted
          constructor
          · constructor
            · intro hG
              refine ⟨(hY hG).1, fun env' hCont => ?_⟩
              obtain ⟨ys, hOutY, _⟩ := (hY hG).2 env' hCont
              subst hOutY
              cases outNo <;> simp [joinFacts] at hJF
            · intro hNg
              refine ⟨(hN hNg).1, fun env' hCont => ?_⟩
              obtain ⟨ns, hOutN, _⟩ := (hN hNg).2 env' hCont
              subst hOutN
              cases outYes <;> simp [joinFacts] at hJF
          · intro env' hRun
            dsimp [Code.runAux, Code.runAuxWith] at hRun
            split at hRun
            · next envMid hArm =>
              split at hArm
              · next hBool =>
                have hG := (LawProp.evalBool_eq_true_iff env guard).mp hBool
                obtain ⟨ys, hOutY, _⟩ := (hY hG).2 envMid hArm
                subst hOutY
                cases outNo <;> simp [joinFacts] at hJF
              · next hBool =>
                have hNg := (LawProp.evalBool_eq_false_iff env guard).mp (Bool.eq_false_iff.mpr hBool)
                obtain ⟨ns, hOutN, _⟩ := (hN hNg).2 envMid hArm
                subst hOutN
                cases outYes <;> simp [joinFacts] at hJF
            · cases hRun
        | some joined =>
          rw [hJF] at accepted
          dsimp only at accepted
          constructor
          · constructor
            · intro hG
              refine ⟨(hY hG).1, fun env' hCont => ?_⟩
              obtain ⟨ys, hOutY, hValidY⟩ := (hY hG).2 env' hCont
              have hJValid := joinFacts_sound outYes outNo joined hJF env' (Or.inl ⟨ys, hOutY, hValidY⟩)
              exact (ihNext joined out env' accepted hJValid).1
            · intro hNg
              refine ⟨(hN hNg).1, fun env' hCont => ?_⟩
              obtain ⟨ns, hOutN, hValidN⟩ := (hN hNg).2 env' hCont
              have hJValid := joinFacts_sound outYes outNo joined hJF env' (Or.inr ⟨ns, hOutN, hValidN⟩)
              exact (ihNext joined out env' accepted hJValid).1
          · intro env' hRun
            dsimp [Code.runAux, Code.runAuxWith] at hRun
            split at hRun
            · next envMid hArm =>
              split at hArm
              · next hBool =>
                have hG := (LawProp.evalBool_eq_true_iff env guard).mp hBool
                obtain ⟨ys, hOutY, hValidY⟩ := (hY hG).2 envMid hArm
                have hJValid := joinFacts_sound outYes outNo joined hJF envMid (Or.inl ⟨ys, hOutY, hValidY⟩)
                exact (ihNext joined out envMid accepted hJValid).2 env' hRun
              · next hBool =>
                have hNg := (LawProp.evalBool_eq_false_iff env guard).mp (Bool.eq_false_iff.mpr hBool)
                obtain ⟨ns, hOutN, hValidN⟩ := (hN hNg).2 envMid hArm
                have hJValid := joinFacts_sound outYes outNo joined hJF envMid (Or.inr ⟨ns, hOutN, hValidN⟩)
                exact (ihNext joined out envMid accepted hJValid).2 env' hRun
            · cases hRun
  | applyLaw law arguments next ih =>
    dsimp [Code.checkBlock] at accepted
    split at accepted
    · next hApp =>
      have proved := law.checkApplication_sound arguments facts env hApp valid
      have hNext := ih (substituteProp arguments law.conclusion :: facts) out env accepted (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact proved
        · exact valid p hp')
      refine ⟨⟨?_, proved, hNext.1⟩, hNext.2⟩
      simp only [Declaration.checkApplication, Bool.and_eq_true, List.all_eq_true] at hApp
      exact fun p hp => provePoint_sound facts _ env (hApp.2 p hp) valid
    · cases accepted
  | assert goal next ih =>
    dsimp [Code.checkBlock] at accepted
    split at accepted
    · next hGoal =>
      have proved := provePoint_sound facts goal env hGoal valid
      have hNext := ih (goal :: facts) out env accepted (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact proved
        · exact valid p hp')
      exact ⟨⟨proved, hNext.1⟩, hNext.2⟩
    · cases accepted

theorem Code.check_sound (code : Code) (facts : List LawProp) (env : Env)
    (accepted : code.check facts = true) (valid : ∀ p ∈ facts, p.Holds env) :
    code.Safe env := by
  obtain ⟨out, hOut⟩ := Option.isSome_iff_exists.mp accepted
  exact (code.checkBlock_sound facts out env hOut valid).1

def Code.erase : Code → Code
  | .ret value => .ret value
  | .cont => .cont
  | .unreachable => .unreachable
  | .bind id value next => .bind id value next.erase
  | .floatBin id kind op lhs rhs next => .floatBin id kind op lhs rhs next.erase
  | .callBind id callee args next => .callBind id callee args next.erase
  | .branch guard yes no => .branch guard yes.erase no.erase
  | .ifJoin guard yes no next => .ifJoin guard yes.erase no.erase next.erase
  | .whileLoop guard modified measure body updates next => .whileLoop guard modified measure body.erase updates next.erase
  | .forRange idx lo hi modified body updates next => .forRange idx lo hi modified body.erase updates next.erase
  | .applyLaw _ _ next | .assert _ next => next.erase

theorem Code.erase_preserves_runAuxWith (fnEnv : String → List Nat → Nat) (code : Code) (env : Env) :
    code.erase.runAuxWith fnEnv env = code.runAuxWith fnEnv env := by
  induction code generalizing env with
  | ret | cont | unreachable => rfl
  | bind id value next ih => exact ih _
  | floatBin id kind op lhs rhs next ih => exact ih _
  | callBind id callee args next ih => exact ih _
  | branch guard yes no ihYes ihNo =>
    simp [Code.erase, Code.runAuxWith, ihYes, ihNo]
  | ifJoin guard yes no next ihYes ihNo ihNext =>
    dsimp [Code.erase]
    simp only [Code.runAuxWith]
    rw [ihYes, ihNo]
    split <;> simp [ihNext]
  | applyLaw law arguments next ih =>
    simp only [Code.erase, Code.runAuxWith]; exact ih _
  | assert goal next ih =>
    simp only [Code.erase, Code.runAuxWith]; exact ih _
  | whileLoop guard modified measure body updates next ihBody ihNext =>
    dsimp [Code.erase, Code.runAuxWith]
    have hW : ∀ fuel e, runWhileAux guard (fun x => body.erase.runAuxWith fnEnv x) updates fuel e =
        runWhileAux guard (fun x => body.runAuxWith fnEnv x) updates fuel e := by
      intro fuel
      induction fuel with
      | zero => intro _; rfl
      | succ fuel ihF =>
        intro e
        dsimp [runWhileAux]
        split
        · rw [ihBody e]; cases body.runAuxWith fnEnv e <;> simp [ihF]
        · rfl
    rw [hW]
    cases runWhileAux guard (fun e => body.runAuxWith fnEnv e) updates (measure.eval env + 1) env <;> simp [ihNext]
  | forRange idx lo hi modified body updates next ihBody ihNext =>
    dsimp [Code.erase, Code.runAuxWith]
    have hF : ∀ steps e, runForAux idx (fun x => body.erase.runAuxWith fnEnv x) updates steps e =
        runForAux idx (fun x => body.runAuxWith fnEnv x) updates steps e := by
      intro steps
      induction steps with
      | zero => intro _; rfl
      | succ steps ihS =>
        intro e
        dsimp [runForAux]
        rw [ihBody e]; cases body.runAuxWith fnEnv e <;> simp [ihS]
    rw [hF]
    cases runForAux idx (fun e => body.runAuxWith fnEnv e) updates (hi.eval env - lo.eval env) (update env idx (lo.eval env)) <;> simp [ihNext]

theorem Code.erase_preserves_runAux (code : Code) (env : Env) :
    code.erase.runAux env = code.runAux env :=
  code.erase_preserves_runAuxWith _ env

theorem Code.erase_preserves_run (code : Code) (env : Env) :
    code.erase.run env = code.run env := by
  simp [Code.run, code.erase_preserves_runAux env]

theorem Code.check_entry_sound (code : Code)
    (accepted : code.check [] = true) (env : Env) : code.Safe env :=
  code.check_sound [] env accepted (by simp)

def witnessEnv (values : List Nat) : Env :=
  fun i => values[i]?.getD 0

private def exprConsts : LawExpr → List Nat
  | .var _ => []
  | .const n => [n]
  | .add a b | .sub a b | .min a b | .max a b => exprConsts a ++ exprConsts b
  | .mul a b | .div a b | .mod a b | .bitAnd a b | .bitOr a b | .bitXor a b
  | .shiftLeft a b | .shiftRight a b => exprConsts a ++ exprConsts b
  | .wrap _ a => exprConsts a
  | .mulConst _ a => exprConsts a

private def propConsts : LawProp → List Nat
  | .tt | .ff => []
  | .eq a b | .ne a b | .le a b | .lt a b => exprConsts a ++ exprConsts b
  | .not p => propConsts p
  | .and p q | .or p q | .imp p q => propConsts p ++ propConsts q

private def candidateValues (facts : List LawProp) (bits : Nat) : List Nat :=
  let factConsts := (facts.flatMap propConsts).flatMap fun c => [c - 1, c, c + 1]
  ([0, 1, 2, 3, 4, 5, 7, 8, 10, 15, 16, 127, 255] ++ factConsts).eraseDups.filter (· < 2 ^ bits)

private def exprVarsLt (k : Nat) : LawExpr → Bool
  | .var id => decide (id < k)
  | .const _ => true
  | .add a b | .sub a b | .min a b | .max a b => exprVarsLt k a && exprVarsLt k b
  | .mul a b | .div a b | .mod a b | .bitAnd a b | .bitOr a b | .bitXor a b
  | .shiftLeft a b | .shiftRight a b => exprVarsLt k a && exprVarsLt k b
  | .wrap _ a => exprVarsLt k a
  | .mulConst _ a => exprVarsLt k a

private def findDefExpr (facts : List LawProp) (k : Nat) : Option LawExpr :=
  facts.findSome? fun
    | .eq (.var v) rhs => if v == k && exprVarsLt k rhs then some rhs else none
    | _ => none

private def searchWitness (facts : List LawProp) : Nat → List Nat → List Nat → Option (List Nat)
  | _, [], prefixVals =>
    if facts.all (·.evalBool (witnessEnv prefixVals.reverse)) then some prefixVals.reverse else none
  | freeBudget, bits :: rest, prefixVals =>
    let k := prefixVals.length
    match findDefExpr facts k with
    | some rhs =>
      let v := rhs.eval (witnessEnv prefixVals.reverse)
      searchWitness facts freeBudget rest (v :: prefixVals)
    | none =>
      match freeBudget with
      | 0 => searchWitness facts 0 rest (0 :: prefixVals)
      | b + 1 =>
        (candidateValues facts bits).findSome? fun v =>
          searchWitness facts b rest (v :: prefixVals)

def findReachableWitness (widths : List Nat) (facts : List LawProp) : Option (List Nat) :=
  searchWitness facts 4 widths []

private theorem searchWitness_sound (facts : List LawProp) (freeBudget : Nat) (widths prefixVals witness : List Nat)
    (hFound : searchWitness facts freeBudget widths prefixVals = some witness) :
    ∀ p ∈ facts, p.Holds (witnessEnv witness) := by
  induction widths generalizing freeBudget prefixVals with
  | nil =>
    dsimp [searchWitness] at hFound
    split at hFound
    · next hAll =>
      cases hFound
      intro p hp
      exact (LawProp.evalBool_eq_true_iff _ _).mp (List.all_eq_true.mp hAll p hp)
    · cases hFound
  | cons b bs ih =>
    dsimp [searchWitness] at hFound
    split at hFound
    · exact ih _ _ hFound
    · split at hFound
      · exact ih _ _ hFound
      · obtain ⟨v, _, hSub⟩ := List.exists_of_findSome?_eq_some hFound
        exact ih _ (v :: prefixVals) hSub

theorem findReachableWitness_sound {widths : List Nat} {facts : List LawProp} {witness : List Nat}
    (hFound : findReachableWitness widths facts = some witness) :
    ∀ p ∈ facts, p.Holds (witnessEnv witness) :=
  searchWitness_sound facts 4 widths [] witness hFound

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

import Aethel.Laws.PointCollections

namespace Aethel.PointCollections

open LawAutoProver PointLaws

/-- A sufficient compositional loop obligation. The runner treats measure
exhaustion as a normal exit. Require that every such exit really disables
the guard, including loops in embedded helper bodies. Loop-free code
satisfies this condition by reduction. -/
def ArrFlow.GuardedExits (fuel : Nat) : ArrFlow → Prop
  | .ret _ | .cont | .unreachable => True
  | .bind _ _ n | .obligations _ n | .assert _ n | .arrayInit _ _ n
  | .arrayRead _ _ _ n | .arrayWrite _ _ _ _ n | .arraySwap _ _ _ _ n
  | .arrayCopy _ _ n => n.GuardedExits fuel
  | .branch _ y n => y.GuardedExits fuel ∧ n.GuardedExits fuel
  | .ifJoin _ y n k => y.GuardedExits fuel ∧ n.GuardedExits fuel ∧ k.GuardedExits fuel
  | .call _ _ _ _ _ _ _ b n | .forRange _ _ _ _ b _ _ n =>
    b.GuardedExits fuel ∧ n.GuardedExits fuel
  | .whileLoop g _ m b u a n =>
    b.GuardedExits fuel ∧ n.GuardedExits fuel ∧
    ∀ st out, runArrWhile g (b.runAux fuel) u a (m.eval st + 1) st = some (out, none) →
      g.evalBool out = false

private theorem while_eval {g : ArrProp} {invs : List ArrProp} {m : ArrExpr}
    {b n : ArrFlow} {u : List (Nat × ArrExpr)} {a : List (Nat × Nat)} {fuel : Nat}
    (body : ∀ s t r, b.runAux fuel s = some (t, r) → b.Evaluates s t r)
    (steps : Nat) (s t out : ArrState) (r result : Option Nat)
    (run : runArrWhile g (b.runAux fuel) u a steps s = some (t, r))
    (finish : match (generalizing := false) r with
      | none => g.evalBool t = false ∧ n.Evaluates t out result
      | some v => out = t ∧ result = some v) :
    (ArrFlow.whileLoop g invs m b u a n).Evaluates s out result := by
  induction steps generalizing s with
  | zero =>
    simp [runArrWhile] at run
    obtain ⟨rfl, rfl⟩ := run
    exact .whileLoop_false finish.1 finish.2
  | succ steps ih =>
    simp only [runArrWhile] at run
    split at run
    · rename_i hg
      split at run
      · contradiction
      · rename_i mid v hb
        cases run
        obtain ⟨rfl, rfl⟩ := finish
        exact .whileLoop_step_ret hg (body _ _ _ hb)
      · rename_i mid hb
        exact .whileLoop_step_cont hg (body _ _ _ hb) (ih _ run)
    · cases run
      exact .whileLoop_false finish.1 finish.2

private theorem for_eval {idx : Nat} {b : ArrFlow} {u : List (Nat × ArrExpr)}
    {a : List (Nat × Nat)} {fuel : Nat}
    (body : ∀ s t r, b.runAux fuel s = some (t, r) → b.Evaluates s t r)
    (steps : Nat) (s t : ArrState) (r : Option Nat)
    (run : runArrFor idx (b.runAux fuel) u a steps s = some (t, r)) :
    ArrFlow.ForEvaluates idx b u a steps s t r := by
  induction steps generalizing s with
  | zero => cases run; exact .zero
  | succ steps ih =>
    simp only [runArrFor] at run
    split at run
    · contradiction
    · rename_i mid v hb
      cases run
      exact .step_ret (body _ _ _ hb)
    · rename_i mid hb
      exact .step_cont (body _ _ _ hb) (ih _ run)

theorem ArrFlow.evaluates_of_runAux {flow : ArrFlow} {fuel : Nat}
    (valid : flow.GuardedExits fuel) (s t : ArrState) (r : Option Nat)
    (run : flow.runAux fuel s = some (t, r)) : flow.Evaluates s t r := by
  induction flow generalizing s t r <;> simp only [GuardedExits] at valid <;>
    simp only [runAux] at run
  case ret => cases run; exact .ret
  case cont => cases run; exact .cont
  case unreachable => contradiction
  case bind ih => exact .bind (ih valid _ _ _ run)
  case assert ih => exact .assert (ih valid _ _ _ run)
  case obligations ih => exact .obligations (ih valid _ _ _ run)
  case arrayInit ih => exact .arrayInit (ih valid _ _ _ run)
  case arrayCopy ih => exact .arrayCopy (ih valid _ _ _ run)
  case arrayRead ih =>
    split at run
    · exact .arrayRead (by assumption) (ih valid _ _ _ run)
    · contradiction
  case arrayWrite ih =>
    split at run
    · exact .arrayWrite (by assumption) (ih valid _ _ _ run)
    · contradiction
  case arraySwap ih =>
    split at run
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .arraySwap h.1 h.2 (ih valid _ _ _ run)
    · contradiction
  case branch iy ino =>
    split at run
    · exact .branch_true (by assumption) (iy valid.1 _ _ _ run)
    · exact .branch_false (by simp_all) (ino valid.2 _ _ _ run)
  case call ib ik =>
    split at run
    · contradiction
    · exact .call_body_cont (ib valid.1 _ _ _ (by assumption)) (ik valid.2 _ _ _ run)
    · exact .call_body_ret (ib valid.1 _ _ _ (by assumption)) (ik valid.2 _ _ _ run)
  case ifJoin g y n k iy ino ik =>
    cases hg : g.evalBool s <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at run <;>
      split at run
    · contradiction
    · cases run; exact .ifJoin_false_ret hg (ino valid.2.1 _ _ _ (by assumption))
    · exact .ifJoin_false_cont hg (ino valid.2.1 _ _ _ (by assumption)) (ik valid.2.2 _ _ _ run)
    · contradiction
    · cases run; exact .ifJoin_true_ret hg (iy valid.1 _ _ _ (by assumption))
    · exact .ifJoin_true_cont hg (iy valid.1 _ _ _ (by assumption)) (ik valid.2.2 _ _ _ run)
  case whileLoop g inv m b u a n ib ik =>
    cases hw : runArrWhile g (b.runAux fuel) u a (m.eval s + 1) s with
    | none => simp [hw] at run
    | some p =>
      obtain ⟨mid, res⟩ := p
      cases res <;> simp [hw] at run
      · exact while_eval (ib valid.1) _ _ _ _ _ _ hw
          ⟨valid.2.2 _ _ hw, ik valid.2.1 _ _ _ run⟩
      · exact while_eval (ib valid.1) _ _ _ _ _ _ hw ⟨run.1.symm, run.2.symm⟩
  case forRange i lo hi inv b u a n ib ik =>
    cases hf : runArrFor i (b.runAux fuel) u a (hi.eval s - lo.eval s)
        (updateEnv s.1 i (lo.eval s), s.2) with
    | none => simp [hf] at run
    | some p =>
      obtain ⟨mid, res⟩ := p
      cases res <;> simp [hf] at run
      · exact .forRange_cont (for_eval (ib valid.1) _ _ _ _ hf) (ik valid.2 _ _ _ run)
      · obtain ⟨rfl, rfl⟩ := run
        exact .forRange_ret (for_eval (ib valid.1) _ _ _ _ hf)

/-- Admission supplies a successful run. Determinism identifies that run
with any independently derived finite evaluation, at the same fuel. -/
theorem ArrAccepted.runAux_iff_evaluates
    {ensures : ArrExpr → List ArrProp} {facts : List ArrProp} {flow : ArrFlow}
    {out : Option (List ArrProp)} (acc : ArrAccepted ensures facts flow out)
    {fuel : Nat} (valid : flow.GuardedExits fuel) (s t : ArrState) (r : Option Nat)
    (holds : ∀ f ∈ facts, f.Holds s) :
    flow.runAux fuel s = some (t, r) ↔ flow.Evaluates s t r := by
  refine ⟨ArrFlow.evaluates_of_runAux valid s t r, fun eval => ?_⟩
  cases run : flow.runAux fuel s with
  | none => exact ((acc.safe_and_cont fuel s holds).1 run).elim
  | some p =>
    obtain ⟨mid, value⟩ := p
    obtain ⟨rfl, rfl⟩ := eval.deterministic (ArrFlow.evaluates_of_runAux valid _ _ _ run)
    rfl

end Aethel.PointCollections

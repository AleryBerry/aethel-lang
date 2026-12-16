import Aethel.Laws.ZigLite
namespace Aethel.PointPackage
open Aethel.PointCollections

/-- The range header evaluates the upper bound after writing the index.
The body must also leave the cached upper bound alone. -/
def ArrLowerShape (cap : Nat) (cast : Bool) (p : String) (lbl : Option String) :
    ArrFlow → Prop
  | .ret _ | .cont | .unreachable => True
  | .bind _ _ n | .obligations _ n | .assert _ n | .arrayInit _ _ n
  | .arrayRead _ _ _ n | .arrayWrite _ _ _ _ n | .arraySwap _ _ _ _ n
  | .arrayCopy _ _ n => ArrLowerShape cap cast p lbl n
  | .branch _ y n => ArrLowerShape cap cast p lbl y ∧ ArrLowerShape cap cast p lbl n
  | .ifJoin _ y n k => ArrLowerShape cap cast p lbl y ∧ ArrLowerShape cap cast p lbl n ∧
    ArrLowerShape cap cast p lbl k
  | .whileLoop _ _ _ b _ _ n => ArrLowerShape cap cast p lbl b ∧ ArrLowerShape cap cast p lbl n
  | .forRange i lo hi _ b _ _ n =>
    ArrLowerShape cap cast p lbl b ∧ ArrLowerShape cap cast p lbl n ∧
    (∀ s : ArrState, hi.eval (updateEnv s.1 i (lo.eval s), s.2) = hi.eval s) ∧
    ∀ code, lowerArrM cap cast p lbl b = .ok code →
      ¬blockMayWriteScalar s!"{p}__hi_{i}" (zblock code)
  | .call _ sa aa _ outs _ _ body n =>
    sa = [] ∧ aa = [] ∧ outs = [] ∧ (∃ v, body = .ret (.const v)) ∧ ArrLowerShape cap cast p lbl n

private theorem bind_ok {α β} {x : Except String α} {f : α → Except String β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x <;> simp [bind, Except.bind]

set_option maxHeartbeats 3000000 in
theorem lowerArrM_correct (cap : Nat) (cast : Bool) (p : String) (lbl : Option String)
    (fuel : Nat) (flow : ArrFlow) (s t : ArrState) (r : Option Nat) (z : ZigLiteState)
    (agree : z.Agrees p s) (shape : ArrLowerShape cap cast p lbl flow)
    (valid : ArrFlowLowerValid (cast && lbl.isNone) fuel flow s)
    (run : flow.runAux fuel s = some (t, r))
    (code : List ZigStmt) (lower : lowerArrM cap cast p lbl flow = .ok code) :
    ∃ out, ZigLiteBlockExec z (zblock code) out (expectedControl lbl r) ∧
      (r = none → out.Agrees p t) := by
  induction flow generalizing s t r z code <;>
    simp only [ArrLowerShape] at shape <;>
    rw [ArrFlowLowerValid] at valid <;>
    rw [ArrFlow.runAux] at run <;>
    rw [lowerArrM] at lower
  case cont => cases run; cases lower; exact ⟨z, .nil z, fun _ => agree⟩
  case unreachable => contradiction
  case obligations ih | assert ih => exact ih _ _ _ _ agree shape valid run _ lower
  all_goals simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at lower
  case ret e =>
    obtain ⟨v, hv, hl⟩ := lower
    cases run
    have eq := lowerExpr_correct p s z agree e v hv
    refine ⟨z, ?_, by simp⟩
    rw [← eq]
    cases lbl with
    | some l => cases hl; exact .stop .breakLabel expectedControl_ne_normal
    | none =>
      cases cast
      · cases hl; exact .stop .returnValue expectedControl_ne_normal
      · cases hl; exact .stop (.returnU8 (eq ▸ valid rfl)) expectedControl_ne_normal
  case whileLoop g inv m b u a n ib ik =>
    obtain ⟨go, hg, bc, hb, temps, ht, nc, hn, rfl⟩ := lower
    obtain ⟨nu, na, hv, vk⟩ := valid
    cases hw : runArrWhile g (b.runAux fuel) u a (m.eval s + 1) s with
    | none => simp [hw] at run
    | some pair =>
      obtain ⟨mid, res⟩ := pair
      obtain ⟨z', ex, ag⟩ := lowerArr_while_exec cap cast p lbl _ fuel g go b bc u a temps
        nu na ht (fun x y h v t' r' h' => ib x t' r' y h shape.1 v h' _ hb)
        _ _ _ _ _ agree hg hv hw
      cases res <;> simp [hw] at run
      · obtain ⟨out, step, done'⟩ := ik _ _ _ _ (ag rfl) shape.2 (vk _ hw) run _ hn
        exact ⟨out, .continue ex step, done'⟩
      · obtain ⟨rfl, rfl⟩ := run
        exact ⟨z', .stop ex expectedControl_ne_normal, by simp⟩
  case forRange i lo hi inv b u a n ib ik =>
    obtain ⟨le, hl, he, hh, bc, hb, temps, ht, nc, hn, rfl⟩ := lower
    obtain ⟨nu, na, ni, hv, vk⟩ := valid
    obtain ⟨sb, sn, stable, frame⟩ := shape
    let x := z.setScalar (localName p i) (evalZigLiteExpr z le)
    have ax : x.Agrees p (updateEnv s.1 i (lo.eval s), s.2) := by
      unfold x
      rw [lowerExpr_correct p s z agree lo le hl]
      exact agrees_setScalar_local agree i _
    let y := x.setScalar s!"{p}__hi_{i}" (evalZigLiteExpr x he)
    have ay := agrees_setScalar_other (name := s!"{p}__hi_{i}") ax (evalZigLiteExpr x he)
      (fun k => tempName_ne_localName p "__hi_" i k rfl)
      (fun k => tempName_ne_lenName p "__hi_" i k rfl)
    have bound : y.scalars s!"{p}__hi_{i}" = hi.eval s := by
      simp only [y, ZigLiteState.setScalar, ↓reduceIte]
      exact (lowerExpr_correct p _ x ax hi he hh).trans (stable s)
    cases hf : runArrFor i (b.runAux fuel) u a (hi.eval s - lo.eval s)
        (updateEnv s.1 i (lo.eval s), s.2) with
    | none => simp [hf] at run
    | some pair =>
      obtain ⟨mid, res⟩ := pair
      have body := fun x' t' r' z' ag v h => ib x' t' r' z' ag sb v h _ hb
      obtain ⟨z', ex, ag⟩ := lowerArr_for_loop_exec p lbl _ fuel i (hi.eval s) b bc u a temps
        nu na ni ht (fun x' z' ag v t' r' h => by
          obtain ⟨o, e, f⟩ := body x' t' r' z' ag v h
          exact ⟨o, e, fun hr => ⟨f hr, (zigLite_preserves_scalar_mutual _).1 _ _ _ _ e
            (frame bc hb)⟩⟩)
        _ _ _ _ y ay bound hv hf
      cases res <;> simp [hf] at run
      · obtain ⟨out, step, done'⟩ := ik _ _ _ _ (ag rfl) sn (vk _ hf) run _ hn
        exact ⟨out, .continue .assignScalar (.continue .constDecl (.continue ex step)), done'⟩
      · obtain ⟨rfl, rfl⟩ := run
        exact ⟨z', .continue .assignScalar (.continue .constDecl
          (.stop ex expectedControl_ne_normal)), by simp⟩
  case bind i e n ih =>
    obtain ⟨v, hv, nc, hn, rfl⟩ := lower
    have ag := agrees_setScalar_local agree i (evalZigLiteExpr z v)
    rw [← lowerExpr_correct p s z agree e v hv] at valid run
    obtain ⟨out, ex, post⟩ := ih _ _ _ _ ag shape valid run _ hn
    exact ⟨out, .continue .assignScalar ex, post⟩
  case arrayInit i es n ih =>
    obtain ⟨vs, hv, nc, hn, rfl⟩ := lower
    obtain ⟨mid, step, ag⟩ := arrayInit_exec p s z agree i es vs hv
    obtain ⟨out, ex, post⟩ := ih _ _ _ _ ag shape valid run _ hn
    exact ⟨out, .continue step ex, post⟩
  case arrayRead d a i n ih =>
    obtain ⟨v, hv, nc, hn, rfl⟩ := lower
    split at run <;> try contradiction
    rename_i h
    have ag := agrees_setScalar_local agree d (evalZigLiteExpr z (.index (arrIdent p a) v))
    simp only [arrIdent, ident, evalZigLiteExpr, agree.2.1, lowerExpr_correct p s z agree i v hv] at ag
    obtain ⟨out, ex, post⟩ := ih _ _ _ _ ag shape (valid h) run _ hn
    refine ⟨out, .continue .assignScalar ?_, post⟩
    simpa only [arrIdent, ident, evalZigLiteExpr, agree.2.1, lowerExpr_correct p s z agree i v hv] using ex
  case arrayCopy d a n ih =>
    obtain ⟨nc, hn, rfl⟩ := lower
    obtain ⟨mid, step, ag⟩ := copyArr_exec agree d a
    obtain ⟨out, ex, post⟩ := ih _ _ _ _ ag shape valid run _ hn
    exact ⟨out, step.append_any ex, post⟩
  case arrayWrite d a i j n ih =>
    obtain ⟨iv, hi, jv, hj, nc, hn, rfl⟩ := lower
    split at run <;> try contradiction
    rename_i h
    obtain ⟨mid, step, ag⟩ := arrayWrite_exec agree d a i j iv jv hi hj valid.1
    obtain ⟨out, ex, post⟩ := ih _ _ _ _ ag shape (valid.2 h) run _ hn
    exact ⟨out, step.append_any ex, post⟩
  case arraySwap d a i j n ih =>
    obtain ⟨iv, hi, jv, hj, nc, hn, rfl⟩ := lower
    split at run <;> try contradiction
    rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨mid, step, ag⟩ := arraySwap_exec agree d a i j iv jv hi hj valid.1
    obtain ⟨out, ex, post⟩ := ih _ _ _ _ ag shape (valid.2 h) run _ hn
    exact ⟨out, step.append_any ex, post⟩
  case branch g y n iy ino =>
    obtain ⟨go, hg, yc, hy, nc, hn, rfl⟩ := lower
    have test := lowerProp_correct p s z agree g go hg
    cases h : g.evalBool s <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at run
    · obtain ⟨out, ex, post⟩ := ino _ _ _ _ agree shape.2 (valid.2 h) run _ hn
      have zero : evalZigLiteExpr z go = 0 := by simpa [h] using test
      refine ⟨out, ?_, post⟩
      cases r
      · exact .continue (.ifNo zero ex) (.nil _)
      · exact .stop (.ifNo zero ex) expectedControl_ne_normal
    · obtain ⟨out, ex, post⟩ := iy _ _ _ _ agree shape.1 (valid.1 h) run _ hy
      refine ⟨out, ?_, post⟩
      cases r
      · exact .continue (.ifYes (test.mpr h) ex) (.nil _)
      · exact .stop (.ifYes (test.mpr h) ex) expectedControl_ne_normal
  case ifJoin g y n k iy ino ik =>
    obtain ⟨go, hg, yc, hy, nc, hn, kc, hk, rfl⟩ := lower
    have test := lowerProp_correct p s z agree g go hg
    cases h : g.evalBool s <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at run
    · obtain ⟨v, vk⟩ := valid.2 h
      have zero : evalZigLiteExpr z go = 0 := by simpa [h] using test
      cases hb : n.runAux fuel s with
      | none => simp [hb] at run
      | some pair =>
        obtain ⟨mid, res⟩ := pair
        obtain ⟨z', ex, ag⟩ := ino _ _ _ _ agree shape.2.1 v hb _ hn
        cases res <;> simp [hb] at run
        · obtain ⟨out, step, post⟩ := ik _ _ _ _ (ag rfl) shape.2.2 (vk _ hb) run _ hk
          exact ⟨out, .continue (.ifNo zero ex) step, post⟩
        · obtain ⟨rfl, rfl⟩ := run
          exact ⟨z', .stop (.ifNo zero ex) expectedControl_ne_normal, by simp⟩
    · obtain ⟨v, vk⟩ := valid.1 h
      cases hb : y.runAux fuel s with
      | none => simp [hb] at run
      | some pair =>
        obtain ⟨mid, res⟩ := pair
        obtain ⟨z', ex, ag⟩ := iy _ _ _ _ agree shape.1 v hb _ hy
        cases res <;> simp [hb] at run
        · obtain ⟨out, step, post⟩ := ik _ _ _ _ (ag rfl) shape.2.2 (vk _ hb) run _ hk
          exact ⟨out, .continue (.ifYes (test.mpr h) ex) step, post⟩
        · obtain ⟨rfl, rfl⟩ := run
          exact ⟨z', .stop (.ifYes (test.mpr h) ex) expectedControl_ne_normal, by simp⟩
  case call name sa aa id outs pre post b n ib ik =>
    obtain ⟨rfl, rfl, rfl, ⟨v, rfl⟩, sn⟩ := shape
    obtain ⟨args, ha, bc, hb, nc, hn, rfl⟩ := lower
    simp [List.mapM_nil, pure, Except.pure] at ha
    subst args
    simp [lowerArrM, lowerExpr, bind, Except.bind, pure, Except.pure] at hb
    subst bc
    simp [ArrFlow.runAux, arrCallInputState, arrCallOutputState, ArrExpr.eval] at run valid
    let scope := s!"{p}call_{name}_{id}"
    let tmp := s!"{scope}_result"
    have ag : (z.setScalar tmp v).Agrees p s := by
      apply agrees_setScalar_other agree
      all_goals
        intro k heq
        have h := congrArg String.toList heq
        simp only [tmp, scope, localName, lenName, toString, String.toList_append, List.append_assoc] at h
        have hc := congrArg List.head? (List.append_cancel_left h)
        simp at hc
    obtain ⟨out, step, done'⟩ := ik _ _ _ _ (agrees_setScalar_local ag id v) sn valid.2 run _ hn
    refine ⟨out, ?_, done'⟩
    refine .continue (.indented (.nil _)) (.continue (.labelledBreak
      (.stop .breakLabel (by simp))) (.continue .assignScalar ?_))
    simpa only [tmp, scope, List.append, List.flatMap_nil, ident, evalZigLiteExpr, ZigLiteState.setScalar, ↓reduceIte] using step

/-- Forward simulation for the supported collection fragment. Normal
continuations preserve state agreement. Returns preserve the control value. -/
theorem lowerArr_correct (cap : Nat) (cast : Bool) (p : String) (lbl : Option String)
    (fuel : Nat) (flow : ArrFlow) (s t : ArrState) (r : Option Nat) (z : ZigLiteState)
    (agree : z.Agrees p s) (shape : ArrLowerShape cap cast p lbl flow)
    (valid : ArrFlowLowerValid (cast && lbl.isNone) fuel flow s)
    (run : flow.runAux fuel s = some (t, r))
    (code : ZigBlock) (lower : lowerArr cap cast p lbl flow = .ok code) :
    ∃ out, ZigLiteBlockExec z code out (expectedControl lbl r) ∧
      (r = none → out.Agrees p t) := by
  simp only [lowerArr, bind_ok, pure, Except.pure, Except.ok.injEq] at lower
  obtain ⟨stmts, h, rfl⟩ := lower
  exact lowerArrM_correct cap cast p lbl fuel flow s t r z agree shape valid run stmts h

end Aethel.PointPackage

import Aethel.Laws.PointFlow

namespace Aethel.PointPackage

open LawAutoProver PointLaws

/-- Check that every variable in `e` is a parameter slot `< arity` (no `result` or local slots). -/
def exprVarsBelow (arity : Nat) : LawExpr → Bool
  | .var id => decide (id < arity)
  | .const _ => true
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b
  | .shiftLeft a b | .shiftRight a b | .min a b | .max a b =>
    exprVarsBelow arity a && exprVarsBelow arity b
  | .mulConst _ a | .wrap _ a => exprVarsBelow arity a

theorem exprVarsBelow_eval (arity : Nat) (e : LawExpr) (hBelow : exprVarsBelow arity e = true)
    (env env' : Env) (hAgree : ∀ i < arity, env i = env' i) :
    e.eval env = e.eval env' := by
  induction e with
  | var id =>
    simp only [exprVarsBelow, decide_eq_true_eq] at hBelow
    exact hAgree id hBelow
  | const _ => rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
  | bitAnd a b iha ihb | bitOr a b iha ihb | bitXor a b iha ihb
  | shiftLeft a b iha ihb | shiftRight a b iha ihb | min a b iha ihb | max a b iha ihb =>
    simp only [exprVarsBelow, Bool.and_eq_true] at hBelow
    simp [LawExpr.eval, iha hBelow.1, ihb hBelow.2]
  | mulConst _ a ih | wrap _ a ih =>
    simp only [exprVarsBelow] at hBelow
    simp [LawExpr.eval, ih hBelow]

/-- Append `suffix` to every `.cont` exit of `flow`. -/
def seqFlow (flow suffix : Flow) : Flow :=
  match flow with
  | .cont => suffix
  | .ret v => .ret v
  | .unreachable l => .unreachable l
  | .bind id v next => .bind id v (seqFlow next suffix)
  | .castWidth id src dst v next => .castWidth id src dst v (seqFlow next suffix)
  | .floatBin id k op l r next => .floatBin id k op l r (seqFlow next suffix)
  | .callBind id callee args next => .callBind id callee args (seqFlow next suffix)
  | .branch g y n => .branch g (seqFlow y suffix) (seqFlow n suffix)
  | .ifJoin g y n next => .ifJoin g y n (seqFlow next suffix)
  | .whileLoop g m inv meas b upds next => .whileLoop g m inv meas b upds (seqFlow next suffix)
  | .whileUnmeasured g m inv b upds next => .whileUnmeasured g m inv b upds (seqFlow next suffix)
  | .forRange idx lo hi m inv b upds next => .forRange idx lo hi m inv b upds (seqFlow next suffix)
  | .obligations gs next => .obligations gs (seqFlow next suffix)
  | .assertion ls cs next => .assertion ls cs (seqFlow next suffix)
  | .application c q n a next => .application c q n a (seqFlow next suffix)

private theorem seqFlow_evaluates_both (fnEnv : FnEnv) (suffix : Flow) :
    ∀ {f e r}, Flow.Evaluates fnEnv f e r →
      (∀ v, r = .ret v → Flow.Evaluates fnEnv (seqFlow f suffix) e (.ret v)) ∧
      (∀ e', r = .cont e' → ∀ res, Flow.Evaluates fnEnv suffix e' res →
        Flow.Evaluates fnEnv (seqFlow f suffix) e res) := by
  refine @Flow.Evaluates.rec fnEnv
    (motive_1 := fun f e r _ =>
      (∀ v, r = .ret v → Flow.Evaluates fnEnv (seqFlow f suffix) e (.ret v)) ∧
      (∀ e', r = .cont e' → ∀ res, Flow.Evaluates fnEnv suffix e' res →
        Flow.Evaluates fnEnv (seqFlow f suffix) e res))
    (motive_2 := fun idx body upds steps e r _ =>
      Flow.ForEvaluates fnEnv idx body upds steps e r)
    (ret := fun {e val} => ⟨fun v hv => (by cases hv; exact .ret), fun _ hc => (by cases hc)⟩)
    (cont := fun {e} => ⟨fun _ hv => (by cases hv), fun e' hc res hS => (by cases hc; exact hS)⟩)
    (unreachable := fun {e ls} => ⟨fun v hv => (by cases hv; exact .unreachable), fun _ hc => (by cases hc)⟩)
    (bind := fun _ ih => ⟨fun v hv => .bind (ih.1 v hv), fun e' hc res hS => .bind (ih.2 e' hc res hS)⟩)
    (castWidth := fun _ ih => ⟨fun v hv => .castWidth (ih.1 v hv), fun e' hc res hS => .castWidth (ih.2 e' hc res hS)⟩)
    (floatBin := fun _ ih => ⟨fun v hv => .floatBin (ih.1 v hv), fun e' hc res hS => .floatBin (ih.2 e' hc res hS)⟩)
    (callBind := fun _ ih => ⟨fun v hv => .callBind (ih.1 v hv), fun e' hc res hS => .callBind (ih.2 e' hc res hS)⟩)
    (branch_true := fun hG _ ih => ⟨fun v hv => .branch_true hG (ih.1 v hv), fun e' hc res hS => .branch_true hG (ih.2 e' hc res hS)⟩)
    (branch_false := fun hG _ ih => ⟨fun v hv => .branch_false hG (ih.1 v hv), fun e' hc res hS => .branch_false hG (ih.2 e' hc res hS)⟩)
    (ifJoin_true_ret := fun hG hY _ => ⟨fun v hv => (by cases hv; exact .ifJoin_true_ret hG hY), fun _ hc => (by cases hc)⟩)
    (ifJoin_false_ret := fun hG hNo _ => ⟨fun v hv => (by cases hv; exact .ifJoin_false_ret hG hNo), fun _ hc => (by cases hc)⟩)
    (ifJoin_true_cont := fun hG hArm _ _ ihN =>
      ⟨fun v hv => .ifJoin_true_cont hG hArm (ihN.1 v hv),
       fun e' hc res hS => .ifJoin_true_cont hG hArm (ihN.2 e' hc res hS)⟩)
    (ifJoin_false_cont := fun hG hArm _ _ ihN =>
      ⟨fun v hv => .ifJoin_false_cont hG hArm (ihN.1 v hv),
       fun e' hc res hS => .ifJoin_false_cont hG hArm (ihN.2 e' hc res hS)⟩)
    (whileLoop_false := fun hG _ ih =>
      ⟨fun v hv => .whileLoop_false hG (ih.1 v hv),
       fun e' hc res hS => .whileLoop_false hG (ih.2 e' hc res hS)⟩)
    (whileLoop_step_ret := fun hG hB _ =>
      ⟨fun v hv => (by cases hv; exact .whileLoop_step_ret hG hB), fun _ hc => (by cases hc)⟩)
    (whileLoop_step_cont := fun hG hB _ _ ihL =>
      ⟨fun v hv => .whileLoop_step_cont hG hB (ihL.1 v hv),
       fun e' hc res hS => .whileLoop_step_cont hG hB (ihL.2 e' hc res hS)⟩)
    (whileUnmeasured_false := fun hG _ ih =>
      ⟨fun v hv => .whileUnmeasured_false hG (ih.1 v hv),
       fun e' hc res hS => .whileUnmeasured_false hG (ih.2 e' hc res hS)⟩)
    (whileUnmeasured_step_ret := fun hG hB _ =>
      ⟨fun v hv => (by cases hv; exact .whileUnmeasured_step_ret hG hB), fun _ hc => (by cases hc)⟩)
    (whileUnmeasured_step_cont := fun hG hB _ _ ihL =>
      ⟨fun v hv => .whileUnmeasured_step_cont hG hB (ihL.1 v hv),
       fun e' hc res hS => .whileUnmeasured_step_cont hG hB (ihL.2 e' hc res hS)⟩)
    (forRange_ret := fun hFor _ => ⟨fun v hv => (by cases hv; exact .forRange_ret hFor), fun _ hc => (by cases hc)⟩)
    (forRange_cont := fun hFor _ _ ihN =>
      ⟨fun v hv => .forRange_cont hFor (ihN.1 v hv),
       fun e' hc res hS => .forRange_cont hFor (ihN.2 e' hc res hS)⟩)
    (obligations := fun _ ih => ⟨fun v hv => .obligations (ih.1 v hv), fun e' hc res hS => .obligations (ih.2 e' hc res hS)⟩)
    (assertion := fun _ ih => ⟨fun v hv => .assertion (ih.1 v hv), fun e' hc res hS => .assertion (ih.2 e' hc res hS)⟩)
    (application := fun _ ih => ⟨fun v hv => .application (ih.1 v hv), fun e' hc res hS => .application (ih.2 e' hc res hS)⟩)
    (zero := .zero)
    (step_ret := fun hB _ => .step_ret hB)
    (step_cont := fun hB _ _ ihR => .step_cont hB ihR)

private theorem seqFlow_evaluates_ret (fnEnv : FnEnv) (flow suffix : Flow) (env : Env) (v : Nat) :
    Flow.Evaluates fnEnv flow env (.ret v) →
    Flow.Evaluates fnEnv (seqFlow flow suffix) env (.ret v) :=
  fun h => (seqFlow_evaluates_both fnEnv suffix h).1 v rfl

private theorem seqFlow_evaluates_cont (fnEnv : FnEnv) (flow suffix : Flow) (env env' : Env) (res : ExecResult Env) :
    Flow.Evaluates fnEnv flow env (.cont env') →
    Flow.Evaluates fnEnv suffix env' res →
    Flow.Evaluates fnEnv (seqFlow flow suffix) env res :=
  fun hF hS => (seqFlow_evaluates_both fnEnv suffix hF).2 env' rfl res hS

private theorem seqFlow_evaluates_inv (fnEnv : FnEnv) (flow suffix : Flow) (env : Env) (res : ExecResult Env) :
    Flow.Evaluates fnEnv (seqFlow flow suffix) env res →
    (∃ v, res = .ret v ∧ Flow.Evaluates fnEnv flow env (.ret v)) ∨
    (∃ env', Flow.Evaluates fnEnv flow env (.cont env') ∧ Flow.Evaluates fnEnv suffix env' res) := by
  intro hEv
  induction flow generalizing env res with
  | ret v =>
    cases hEv
    exact Or.inl ⟨v.eval env, rfl, .ret⟩
  | cont =>
    exact Or.inr ⟨env, .cont, hEv⟩
  | unreachable l =>
    cases hEv
    exact Or.inl ⟨0, rfl, .unreachable⟩
  | bind id val next ih =>
    cases hEv with
    | bind hN =>
      rcases ih _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .bind h1⟩
      · exact Or.inr ⟨e', .bind h1, h2⟩
  | castWidth id src dst val next ih =>
    cases hEv with
    | castWidth hN =>
      rcases ih _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .castWidth h1⟩
      · exact Or.inr ⟨e', .castWidth h1, h2⟩
  | floatBin id k op l r next ih =>
    cases hEv with
    | floatBin hN =>
      rcases ih _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .floatBin h1⟩
      · exact Or.inr ⟨e', .floatBin h1, h2⟩
  | callBind id c args next ih =>
    cases hEv with
    | callBind hN =>
      rcases ih _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .callBind h1⟩
      · exact Or.inr ⟨e', .callBind h1, h2⟩
  | branch g y n ihy ihn =>
    cases hEv with
    | branch_true hG hY =>
      rcases ihy _ _ hY with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .branch_true hG h1⟩
      · exact Or.inr ⟨e', .branch_true hG h1, h2⟩
    | branch_false hG hN =>
      rcases ihn _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .branch_false hG h1⟩
      · exact Or.inr ⟨e', .branch_false hG h1, h2⟩
  | ifJoin g y n next _ _ ihn =>
    cases hEv with
    | ifJoin_true_ret hG hY => exact Or.inl ⟨_, rfl, .ifJoin_true_ret hG hY⟩
    | ifJoin_false_ret hG hNo => exact Or.inl ⟨_, rfl, .ifJoin_false_ret hG hNo⟩
    | ifJoin_true_cont hG hArm hN =>
      rcases ihn _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .ifJoin_true_cont hG hArm h1⟩
      · exact Or.inr ⟨e', .ifJoin_true_cont hG hArm h1, h2⟩
    | ifJoin_false_cont hG hArm hN =>
      rcases ihn _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .ifJoin_false_cont hG hArm h1⟩
      · exact Or.inr ⟨e', .ifJoin_false_cont hG hArm h1, h2⟩
  | whileLoop g m inv meas b upds next _ ihn =>
    suffices hL : ∀ {f e r}, Flow.Evaluates fnEnv f e r →
        f = Flow.whileLoop g m inv meas b upds (seqFlow next suffix) →
        r = res →
        (∃ v, res = .ret v ∧ Flow.Evaluates fnEnv (.whileLoop g m inv meas b upds next) e (.ret v)) ∨
        (∃ env', Flow.Evaluates fnEnv (.whileLoop g m inv meas b upds next) e (.cont env') ∧ Flow.Evaluates fnEnv suffix env' res) from
      hL hEv rfl rfl
    intro f e r hW
    refine @Flow.Evaluates.rec fnEnv
      (motive_1 := fun f e r _ =>
        f = Flow.whileLoop g m inv meas b upds (seqFlow next suffix) →
        r = res →
        (∃ v, res = .ret v ∧ Flow.Evaluates fnEnv (.whileLoop g m inv meas b upds next) e (.ret v)) ∨
        (∃ env', Flow.Evaluates fnEnv (.whileLoop g m inv meas b upds next) e (.cont env') ∧ Flow.Evaluates fnEnv suffix env' res))
      (motive_2 := fun _ _ _ _ _ _ _ => True)
      (whileLoop_false := fun hG hN _ hEq hR => by
        cases hEq; subst hR
        rcases ihn _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
        · exact Or.inl ⟨v, rfl, .whileLoop_false hG h1⟩
        · exact Or.inr ⟨e', .whileLoop_false hG h1, h2⟩)
      (whileLoop_step_ret := fun hG hB _ hEq hR => by
        cases hEq; subst hR
        exact Or.inl ⟨_, rfl, .whileLoop_step_ret hG hB⟩)
      (whileLoop_step_cont := fun hG hB _ _ ihS hEq hR => by
        cases hEq; subst hR
        rcases ihS rfl rfl with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
        · exact Or.inl ⟨v, rfl, .whileLoop_step_cont hG hB h1⟩
        · exact Or.inr ⟨e', .whileLoop_step_cont hG hB h1, h2⟩)
      (ret := fun hEq => by cases hEq)
      (cont := fun hEq => by cases hEq)
      (unreachable := fun hEq => by cases hEq)
      (bind := fun _ _ hEq => by cases hEq)
      (castWidth := fun _ _ hEq => by cases hEq)
      (floatBin := fun _ _ hEq => by cases hEq)
      (callBind := fun _ _ hEq => by cases hEq)
      (branch_true := fun _ _ _ hEq => by cases hEq)
      (branch_false := fun _ _ _ hEq => by cases hEq)
      (ifJoin_true_ret := fun _ _ _ hEq => by cases hEq)
      (ifJoin_false_ret := fun _ _ _ hEq => by cases hEq)
      (ifJoin_true_cont := fun _ _ _ _ _ hEq => by cases hEq)
      (ifJoin_false_cont := fun _ _ _ _ _ hEq => by cases hEq)
      (whileUnmeasured_false := fun _ _ _ hEq => by cases hEq)
      (whileUnmeasured_step_ret := fun _ _ _ hEq => by cases hEq)
      (whileUnmeasured_step_cont := fun _ _ _ _ _ hEq => by cases hEq)
      (forRange_ret := fun _ _ hEq => by cases hEq)
      (forRange_cont := fun _ _ _ _ hEq => by cases hEq)
      (obligations := fun _ _ hEq => by cases hEq)
      (assertion := fun _ _ hEq => by cases hEq)
      (application := fun _ _ hEq => by cases hEq)
      (zero := trivial)
      (step_ret := fun _ _ => trivial)
      (step_cont := fun _ _ _ _ => trivial)
      _ _ _ hW
  | whileUnmeasured g m inv b upds next _ ihn =>
    suffices hL : ∀ {f e r}, Flow.Evaluates fnEnv f e r →
        f = Flow.whileUnmeasured g m inv b upds (seqFlow next suffix) →
        r = res →
        (∃ v, res = .ret v ∧ Flow.Evaluates fnEnv (.whileUnmeasured g m inv b upds next) e (.ret v)) ∨
        (∃ env', Flow.Evaluates fnEnv (.whileUnmeasured g m inv b upds next) e (.cont env') ∧ Flow.Evaluates fnEnv suffix env' res) from
      hL hEv rfl rfl
    intro f e r hW
    refine @Flow.Evaluates.rec fnEnv
      (motive_1 := fun f e r _ =>
        f = Flow.whileUnmeasured g m inv b upds (seqFlow next suffix) →
        r = res →
        (∃ v, res = .ret v ∧ Flow.Evaluates fnEnv (.whileUnmeasured g m inv b upds next) e (.ret v)) ∨
        (∃ env', Flow.Evaluates fnEnv (.whileUnmeasured g m inv b upds next) e (.cont env') ∧ Flow.Evaluates fnEnv suffix env' res))
      (motive_2 := fun _ _ _ _ _ _ _ => True)
      (whileUnmeasured_false := fun hG hN _ hEq hR => by
        cases hEq; subst hR
        rcases ihn _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
        · exact Or.inl ⟨v, rfl, .whileUnmeasured_false hG h1⟩
        · exact Or.inr ⟨e', .whileUnmeasured_false hG h1, h2⟩)
      (whileUnmeasured_step_ret := fun hG hB _ hEq hR => by
        cases hEq; subst hR
        exact Or.inl ⟨_, rfl, .whileUnmeasured_step_ret hG hB⟩)
      (whileUnmeasured_step_cont := fun hG hB _ _ ihS hEq hR => by
        cases hEq; subst hR
        rcases ihS rfl rfl with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
        · exact Or.inl ⟨v, rfl, .whileUnmeasured_step_cont hG hB h1⟩
        · exact Or.inr ⟨e', .whileUnmeasured_step_cont hG hB h1, h2⟩)
      (ret := fun hEq => by cases hEq)
      (cont := fun hEq => by cases hEq)
      (unreachable := fun hEq => by cases hEq)
      (bind := fun _ _ hEq => by cases hEq)
      (castWidth := fun _ _ hEq => by cases hEq)
      (floatBin := fun _ _ hEq => by cases hEq)
      (callBind := fun _ _ hEq => by cases hEq)
      (branch_true := fun _ _ _ hEq => by cases hEq)
      (branch_false := fun _ _ _ hEq => by cases hEq)
      (ifJoin_true_ret := fun _ _ _ hEq => by cases hEq)
      (ifJoin_false_ret := fun _ _ _ hEq => by cases hEq)
      (ifJoin_true_cont := fun _ _ _ _ _ hEq => by cases hEq)
      (ifJoin_false_cont := fun _ _ _ _ _ hEq => by cases hEq)
      (whileLoop_false := fun _ _ _ hEq => by cases hEq)
      (whileLoop_step_ret := fun _ _ _ hEq => by cases hEq)
      (whileLoop_step_cont := fun _ _ _ _ _ hEq => by cases hEq)
      (forRange_ret := fun _ _ hEq => by cases hEq)
      (forRange_cont := fun _ _ _ _ hEq => by cases hEq)
      (obligations := fun _ _ hEq => by cases hEq)
      (assertion := fun _ _ hEq => by cases hEq)
      (application := fun _ _ hEq => by cases hEq)
      (zero := trivial)
      (step_ret := fun _ _ => trivial)
      (step_cont := fun _ _ _ _ => trivial)
      _ _ _ hW
  | forRange idx lo hi m inv b upds next _ ihn =>
    cases hEv with
    | forRange_ret hF => exact Or.inl ⟨_, rfl, .forRange_ret hF⟩
    | forRange_cont hF hN =>
      rcases ihn _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .forRange_cont hF h1⟩
      · exact Or.inr ⟨e', .forRange_cont hF h1, h2⟩
  | obligations gs next ih =>
    cases hEv with
    | obligations hN =>
      rcases ih _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .obligations h1⟩
      · exact Or.inr ⟨e', .obligations h1, h2⟩
  | assertion ls cs next ih =>
    cases hEv with
    | assertion hN =>
      rcases ih _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .assertion h1⟩
      · exact Or.inr ⟨e', .assertion h1, h2⟩
  | application c q n a next ih =>
    cases hEv with
    | application hN =>
      rcases ih _ _ hN with ⟨v, rfl, h1⟩ | ⟨e', h1, h2⟩
      · exact Or.inl ⟨v, rfl, .application h1⟩
      · exact Or.inr ⟨e', .application h1, h2⟩

/-- Eliminate `branch`/`ifJoin` nodes whose guard is proved always-true or always-false under `facts`. -/
def pruneDeadBranches (facts : List LawProp) : Flow → Flow
  | .ret v => .ret v
  | .cont => .cont
  | .unreachable l => .unreachable l
  | .bind id v next =>
    .bind id v (pruneDeadBranches (bindingFacts id v ++ facts.map (filterAvoids id)) next)
  | .castWidth id src dst v next =>
    .castWidth id src dst v (pruneDeadBranches (facts.map (filterAvoids id)) next)
  | .floatBin id k op l r next =>
    .floatBin id k op l r (pruneDeadBranches (facts.map (filterAvoids id)) next)
  | .callBind id c args next =>
    .callBind id c args (pruneDeadBranches (facts.map (filterAvoids id)) next)
  | .branch guard yes no =>
    if provePoint facts guard then
      pruneDeadBranches facts yes
    else if provePoint facts (.not guard) then
      pruneDeadBranches facts no
    else
      .branch guard (pruneDeadBranches (guard :: facts) yes) (pruneDeadBranches (.not guard :: facts) no)
  | .ifJoin guard yes no next =>
    if provePoint facts guard then
      let yes' := pruneDeadBranches facts yes
      let next' := pruneDeadBranches (facts.map (filterAvoidsMany yes.assignedVars)) next
      seqFlow yes' next'
    else if provePoint facts (.not guard) then
      let no' := pruneDeadBranches facts no
      let next' := pruneDeadBranches (facts.map (filterAvoidsMany no.assignedVars)) next
      seqFlow no' next'
    else
      .ifJoin guard
        (pruneDeadBranches (guard :: facts) yes)
        (pruneDeadBranches (.not guard :: facts) no)
        (pruneDeadBranches (facts.map (filterAvoidsMany (yes.assignedVars ++ no.assignedVars))) next)
  | .whileLoop g m inv meas b upds next =>
    .whileLoop g m inv meas b upds (pruneDeadBranches [.not g] next)
  | .whileUnmeasured g m inv b upds next =>
    .whileUnmeasured g m inv b upds (pruneDeadBranches [.not g] next)
  | .forRange idx lo hi m inv b upds next =>
    .forRange idx lo hi m inv b upds (pruneDeadBranches [] next)
  | .obligations gs next => .obligations gs (pruneDeadBranches facts next)
  | .assertion ls cs next => .assertion ls cs (pruneDeadBranches facts next)
  | .application c q n a next => .application c q n a (pruneDeadBranches facts next)

private theorem filterAvoids_evaluates (id : Nat) (facts : List LawProp) (env : Env) (val : Nat)
    (valid : FactsHold facts env) :
    FactsHold (facts.map (filterAvoids id)) (update env id val) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  exact filterAvoids_sound id q env val (valid q hq)

private theorem filterAvoidsMany_evaluates (ids : List Nat) (facts : List LawProp) (env env' : Env)
    (hAgree : ∀ i, i ∉ ids → env' i = env i) (valid : FactsHold facts env) :
    FactsHold (facts.map (filterAvoidsMany ids)) env' := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  exact filterAvoidsMany_sound ids q env env' hAgree (valid q hq)

private theorem flow_evaluates_preserves_unassigned (fnEnv : FnEnv) (flow : Flow) (env env' : Env) :
    Flow.Evaluates fnEnv flow env (.cont env') →
    ∀ i, i ∉ flow.assignedVars → env' i = env i := by
  intro hEv
  suffices h : ∀ {f e r}, Flow.Evaluates fnEnv f e r →
      ∀ e', r = .cont e' → ∀ i, i ∉ f.assignedVars → e' i = e i from
    h hEv env' rfl
  intro f e r hEv
  refine @Flow.Evaluates.rec fnEnv
    (motive_1 := fun f e r _ => ∀ e', r = .cont e' → ∀ i, i ∉ f.assignedVars → e' i = e i)
    (motive_2 := fun idx body upds steps e r _ =>
      ∀ e', r = .cont e' → ∀ i, i ≠ idx → i ∉ body.assignedVars → i ∉ upds.map Prod.fst → e' i = e i)
    (ret := fun _ hc => by cases hc)
    (cont := fun _ hc _ _ => by cases hc; rfl)
    (unreachable := fun _ hc => by cases hc)
    (bind := fun {e id val next res} _ ih e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_cons, not_or] at hi
      rw [ih e' hc i hi.2, update]; simp [hi.1])
    (castWidth := fun {e id src dst val next res} _ ih e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_cons, not_or] at hi
      rw [ih e' hc i hi.2, update]; simp [hi.1])
    (floatBin := fun {e id k op l r next res} _ ih e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_cons, not_or] at hi
      rw [ih e' hc i hi.2, update]; simp [hi.1])
    (callBind := fun {e id c args next res} _ ih e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_cons, not_or] at hi
      rw [ih e' hc i hi.2, update]; simp [hi.1])
    (branch_true := fun _ _ ih e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_append, not_or] at hi
      exact ih e' hc i hi.1)
    (branch_false := fun _ _ ih e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_append, not_or] at hi
      exact ih e' hc i hi.2)
    (ifJoin_true_ret := fun _ _ _ _ hc => by cases hc)
    (ifJoin_false_ret := fun _ _ _ _ hc => by cases hc)
    (ifJoin_true_cont := fun _ _ _ ihy ihn e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_append, not_or] at hi
      rw [ihn e' hc i hi.2, ihy _ rfl i hi.1.1])
    (ifJoin_false_cont := fun _ _ _ ihn ihnext e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_append, not_or] at hi
      rw [ihnext e' hc i hi.2, ihn _ rfl i hi.1.2])
    (whileLoop_false := fun _ _ ih e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_append, not_or] at hi
      exact ih e' hc i hi.2)
    (whileLoop_step_ret := fun _ _ _ _ hc => by cases hc)
    (whileLoop_step_cont := fun {e g m inv meas body upds next env1 res} _ _ _ ihB ihL e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_append, not_or] at hi
      rw [ihL e' hc i (by simp [Flow.assignedVars, hi]), applyUpdates_eq_of_not_mem upds env1 i hi.1.2, ihB env1 rfl i hi.1.1])
    (whileUnmeasured_false := fun _ _ ih e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_append, not_or] at hi
      exact ih e' hc i hi.2)
    (whileUnmeasured_step_ret := fun _ _ _ _ hc => by cases hc)
    (whileUnmeasured_step_cont := fun {e g m inv body upds next env1 res} _ _ _ ihB ihL e' hc i hi => by
      simp only [Flow.assignedVars, List.mem_append, not_or] at hi
      rw [ihL e' hc i (by simp [Flow.assignedVars, hi]), applyUpdates_eq_of_not_mem upds env1 i hi.1.2, ihB env1 rfl i hi.1.1])
    (forRange_ret := fun _ _ _ hc => by cases hc)
    (forRange_cont := fun {e idx lo hi m inv body upds next env' res} _ _ ihF ihN e' hc i hMem => by
      simp only [Flow.assignedVars, List.mem_cons, List.mem_append, not_or] at hMem
      rw [ihN e' hc i hMem.2, ihF env' rfl i hMem.1.1.1 hMem.1.1.2 hMem.1.2, update]; simp [hMem.1.1.1])
    (obligations := fun _ ih e' hc i hi => ih e' hc i hi)
    (assertion := fun _ ih e' hc i hi => ih e' hc i hi)
    (application := fun _ ih e' hc i hi => ih e' hc i hi)
    (zero := fun _ hc _ _ _ _ => by cases hc; rfl)
    (step_ret := fun _ _ _ hc => by cases hc)
    (step_cont := fun {idx body upds steps e env1 res} _ _ ihB ihR e' hc i hNe hNotB hNotU => by
      have hNotU' : i ∉ ((idx, LawExpr.add (.var idx) (.const 1)) :: upds).map Prod.fst := by
        simp [hNe, hNotU]
      rw [ihR e' hc i hNe hNotB hNotU, applyUpdates_eq_of_not_mem _ env1 i hNotU', ihB env1 rfl i hNotB])
    _ _ _ hEv

theorem pruneDeadBranches_equiv (fnEnv : FnEnv) (facts : List LawProp) (flow : Flow) (env : Env)
    (valid : FactsHold facts env) (res : ExecResult Env) :
    Flow.Evaluates fnEnv flow env res ↔ Flow.Evaluates fnEnv (pruneDeadBranches facts flow) env res := by
  induction flow generalizing facts env res with
  | ret _ | cont | unreachable _ => simp [pruneDeadBranches]
  | bind id val next ih =>
    dsimp [pruneDeadBranches]
    constructor
    · intro hEv; cases hEv with
      | bind hN => exact .bind ((ih _ _ (valid.bind id val) _).mp hN)
    · intro hEv; cases hEv with
      | bind hN => exact .bind ((ih _ _ (valid.bind id val) _).mpr hN)
  | castWidth id src dst val next ih =>
    dsimp [pruneDeadBranches]
    constructor
    · intro hEv; cases hEv with
      | castWidth hN => exact .castWidth ((ih _ _ (filterAvoids_evaluates id facts env _ valid) _).mp hN)
    · intro hEv; cases hEv with
      | castWidth hN => exact .castWidth ((ih _ _ (filterAvoids_evaluates id facts env _ valid) _).mpr hN)
  | floatBin id k op l r next ih =>
    dsimp [pruneDeadBranches]
    constructor
    · intro hEv; cases hEv with
      | floatBin hN => exact .floatBin ((ih _ _ (filterAvoids_evaluates id facts env _ valid) _).mp hN)
    · intro hEv; cases hEv with
      | floatBin hN => exact .floatBin ((ih _ _ (filterAvoids_evaluates id facts env _ valid) _).mpr hN)
  | callBind id c args next ih =>
    dsimp [pruneDeadBranches]
    constructor
    · intro hEv; cases hEv with
      | callBind hN => exact .callBind ((ih _ _ (filterAvoids_evaluates id facts env _ valid) _).mp hN)
    · intro hEv; cases hEv with
      | callBind hN => exact .callBind ((ih _ _ (filterAvoids_evaluates id facts env _ valid) _).mpr hN)
  | branch guard yes no ihy ihn =>
    dsimp [pruneDeadBranches]
    by_cases hT : provePoint facts guard = true
    · simp only [hT, ↓reduceIte]
      have hG : guard.evalBool env = true :=
        (LawProp.evalBool_eq_true_iff env guard).mpr (provePoint_sound facts guard env hT valid)
      constructor
      · intro hEv; cases hEv with
        | branch_true _ hY => exact (ihy facts env valid res).mp hY
        | branch_false hF _ => rw [hG] at hF; cases hF
      · intro hEv
        exact .branch_true hG ((ihy facts env valid res).mpr hEv)
    · simp only [hT, Bool.false_eq_true, ↓reduceIte]
      by_cases hF : provePoint facts (.not guard) = true
      · simp only [hF, ↓reduceIte]
        have hNg : guard.evalBool env = false :=
          (LawProp.evalBool_eq_false_iff env guard).mpr (provePoint_sound facts (.not guard) env hF valid)
        constructor
        · intro hEv; cases hEv with
          | branch_true hTr _ => rw [hNg] at hTr; cases hTr
          | branch_false _ hN => exact (ihn facts env valid res).mp hN
        · intro hEv
          exact .branch_false hNg ((ihn facts env valid res).mpr hEv)
      · simp only [hF, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hEv; cases hEv with
          | branch_true hG hY =>
            exact .branch_true hG ((ihy (guard :: facts) env (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp hG)) res).mp hY)
          | branch_false hG hN =>
            exact .branch_false hG ((ihn (.not guard :: facts) env (valid.cons ((LawProp.evalBool_eq_false_iff _ _).mp hG)) res).mp hN)
        · intro hEv; cases hEv with
          | branch_true hG hY =>
            exact .branch_true hG ((ihy (guard :: facts) env (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp hG)) res).mpr hY)
          | branch_false hG hN =>
            exact .branch_false hG ((ihn (.not guard :: facts) env (valid.cons ((LawProp.evalBool_eq_false_iff _ _).mp hG)) res).mpr hN)
  | ifJoin guard yes no next ihy ihn ihnext =>
    dsimp [pruneDeadBranches]
    by_cases hT : provePoint facts guard = true
    · simp only [hT, ↓reduceIte]
      have hG : guard.evalBool env = true :=
        (LawProp.evalBool_eq_true_iff env guard).mpr (provePoint_sound facts guard env hT valid)
      constructor
      · intro hEv; cases hEv with
        | ifJoin_true_ret _ hY =>
          exact seqFlow_evaluates_ret fnEnv _ _ env _ ((ihy facts env valid _).mp hY)
        | ifJoin_false_ret hF _ => rw [hG] at hF; cases hF
        | ifJoin_true_cont _ hY hN =>
          have hY' := (ihy facts env valid _).mp hY
          have hValidN := filterAvoidsMany_evaluates yes.assignedVars facts env _
            (flow_evaluates_preserves_unassigned fnEnv yes env _ hY) valid
          exact seqFlow_evaluates_cont fnEnv _ _ env _ res hY' ((ihnext _ _ hValidN res).mp hN)
        | ifJoin_false_cont hF _ _ => rw [hG] at hF; cases hF
      · intro hEv
        rcases seqFlow_evaluates_inv fnEnv _ _ env res hEv with ⟨v, rfl, hY'⟩ | ⟨env', hY', hN'⟩
        · exact .ifJoin_true_ret hG ((ihy facts env valid _).mpr hY')
        · have hY := (ihy facts env valid _).mpr hY'
          have hValidN := filterAvoidsMany_evaluates yes.assignedVars facts env env'
            (flow_evaluates_preserves_unassigned fnEnv yes env env' hY) valid
          exact .ifJoin_true_cont hG hY ((ihnext _ env' hValidN res).mpr hN')
    · simp only [hT, Bool.false_eq_true, ↓reduceIte]
      by_cases hF : provePoint facts (.not guard) = true
      · simp only [hF, ↓reduceIte]
        have hNg : guard.evalBool env = false :=
          (LawProp.evalBool_eq_false_iff env guard).mpr (provePoint_sound facts (.not guard) env hF valid)
        constructor
        · intro hEv; cases hEv with
          | ifJoin_true_ret hTr _ => rw [hNg] at hTr; cases hTr
          | ifJoin_false_ret _ hN =>
            exact seqFlow_evaluates_ret fnEnv _ _ env _ ((ihn facts env valid _).mp hN)
          | ifJoin_true_cont hTr _ _ => rw [hNg] at hTr; cases hTr
          | ifJoin_false_cont _ hNo hN =>
            have hNo' := (ihn facts env valid _).mp hNo
            have hValidN := filterAvoidsMany_evaluates no.assignedVars facts env _
              (flow_evaluates_preserves_unassigned fnEnv no env _ hNo) valid
            exact seqFlow_evaluates_cont fnEnv _ _ env _ res hNo' ((ihnext _ _ hValidN res).mp hN)
        · intro hEv
          rcases seqFlow_evaluates_inv fnEnv _ _ env res hEv with ⟨v, rfl, hNo'⟩ | ⟨env', hNo', hN'⟩
          · exact .ifJoin_false_ret hNg ((ihn facts env valid _).mpr hNo')
          · have hNo := (ihn facts env valid _).mpr hNo'
            have hValidN := filterAvoidsMany_evaluates no.assignedVars facts env env'
              (flow_evaluates_preserves_unassigned fnEnv no env env' hNo) valid
            exact .ifJoin_false_cont hNg hNo ((ihnext _ env' hValidN res).mpr hN')
      · simp only [hF, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hEv; cases hEv with
          | ifJoin_true_ret hG hY =>
            exact .ifJoin_true_ret hG ((ihy (guard :: facts) env (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp hG)) _).mp hY)
          | ifJoin_false_ret hG hNo =>
            exact .ifJoin_false_ret hG ((ihn (.not guard :: facts) env (valid.cons ((LawProp.evalBool_eq_false_iff _ _).mp hG)) _).mp hNo)
          | ifJoin_true_cont hG hY hN =>
            have hY' := (ihy (guard :: facts) env (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp hG)) _).mp hY
            have hAgree : ∀ i, i ∉ yes.assignedVars ++ no.assignedVars → _ = env i := fun i hi => by
              simp only [List.mem_append, not_or] at hi
              exact flow_evaluates_preserves_unassigned fnEnv yes env _ hY i hi.1
            have hValidN := filterAvoidsMany_evaluates (yes.assignedVars ++ no.assignedVars) facts env _ hAgree valid
            exact .ifJoin_true_cont hG hY' ((ihnext _ _ hValidN res).mp hN)
          | ifJoin_false_cont hG hNo hN =>
            have hNo' := (ihn (.not guard :: facts) env (valid.cons ((LawProp.evalBool_eq_false_iff _ _).mp hG)) _).mp hNo
            have hAgree : ∀ i, i ∉ yes.assignedVars ++ no.assignedVars → _ = env i := fun i hi => by
              simp only [List.mem_append, not_or] at hi
              exact flow_evaluates_preserves_unassigned fnEnv no env _ hNo i hi.2
            have hValidN := filterAvoidsMany_evaluates (yes.assignedVars ++ no.assignedVars) facts env _ hAgree valid
            exact .ifJoin_false_cont hG hNo' ((ihnext _ _ hValidN res).mp hN)
        · intro hEv; cases hEv with
          | ifJoin_true_ret hG hY' =>
            exact .ifJoin_true_ret hG ((ihy (guard :: facts) env (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp hG)) _).mpr hY')
          | ifJoin_false_ret hG hNo' =>
            exact .ifJoin_false_ret hG ((ihn (.not guard :: facts) env (valid.cons ((LawProp.evalBool_eq_false_iff _ _).mp hG)) _).mpr hNo')
          | ifJoin_true_cont hG hY' hN' =>
            have hY := (ihy (guard :: facts) env (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp hG)) _).mpr hY'
            have hAgree : ∀ i, i ∉ yes.assignedVars ++ no.assignedVars → _ = env i := fun i hi => by
              simp only [List.mem_append, not_or] at hi
              exact flow_evaluates_preserves_unassigned fnEnv yes env _ hY i hi.1
            have hValidN := filterAvoidsMany_evaluates (yes.assignedVars ++ no.assignedVars) facts env _ hAgree valid
            exact .ifJoin_true_cont hG hY ((ihnext _ _ hValidN res).mpr hN')
          | ifJoin_false_cont hG hNo' hN' =>
            have hNo := (ihn (.not guard :: facts) env (valid.cons ((LawProp.evalBool_eq_false_iff _ _).mp hG)) _).mpr hNo'
            have hAgree : ∀ i, i ∉ yes.assignedVars ++ no.assignedVars → _ = env i := fun i hi => by
              simp only [List.mem_append, not_or] at hi
              exact flow_evaluates_preserves_unassigned fnEnv no env _ hNo i hi.2
            have hValidN := filterAvoidsMany_evaluates (yes.assignedVars ++ no.assignedVars) facts env _ hAgree valid
            exact .ifJoin_false_cont hG hNo ((ihnext _ _ hValidN res).mpr hN')
  | whileLoop g m inv meas b upds next _ ihn =>
    dsimp [pruneDeadBranches]
    have hDir : ∀ (n1 n2 : Flow) (hN : ∀ e, FactsHold [.not g] e →
        Flow.Evaluates fnEnv n1 e res → Flow.Evaluates fnEnv n2 e res) {e},
        Flow.Evaluates fnEnv (.whileLoop g m inv meas b upds n1) e res →
        Flow.Evaluates fnEnv (.whileLoop g m inv meas b upds n2) e res := by
      intro n1 n2 hN e hEv
      suffices hW : ∀ {f e r}, Flow.Evaluates fnEnv f e r →
          f = Flow.whileLoop g m inv meas b upds n1 → r = res →
          Flow.Evaluates fnEnv (.whileLoop g m inv meas b upds n2) e res from hW hEv rfl rfl
      intro f e r hW
      refine @Flow.Evaluates.rec fnEnv
        (motive_1 := fun f e r _ => f = Flow.whileLoop g m inv meas b upds n1 → r = res →
          Flow.Evaluates fnEnv (.whileLoop g m inv meas b upds n2) e res)
        (motive_2 := fun _ _ _ _ _ _ _ => True)
        (whileLoop_false := fun hG hNext _ hEq hR => by
          cases hEq; subst hR
          have hV : FactsHold [.not g] _ := fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp
            exact (LawProp.evalBool_eq_false_iff _ _).mp hG
          exact .whileLoop_false hG (hN _ hV hNext))
        (whileLoop_step_ret := fun hG hB _ hEq hR => by
          cases hEq; subst hR; exact .whileLoop_step_ret hG hB)
        (whileLoop_step_cont := fun hG hB _ _ ihS hEq hR => by
          cases hEq; subst hR; exact .whileLoop_step_cont hG hB (ihS rfl rfl))
        (ret := fun hEq => by cases hEq) (cont := fun hEq => by cases hEq)
        (unreachable := fun hEq => by cases hEq) (bind := fun _ _ hEq => by cases hEq)
        (castWidth := fun _ _ hEq => by cases hEq) (floatBin := fun _ _ hEq => by cases hEq)
        (callBind := fun _ _ hEq => by cases hEq) (branch_true := fun _ _ _ hEq => by cases hEq)
        (branch_false := fun _ _ _ hEq => by cases hEq) (ifJoin_true_ret := fun _ _ _ hEq => by cases hEq)
        (ifJoin_false_ret := fun _ _ _ hEq => by cases hEq) (ifJoin_true_cont := fun _ _ _ _ _ hEq => by cases hEq)
        (ifJoin_false_cont := fun _ _ _ _ _ hEq => by cases hEq) (whileUnmeasured_false := fun _ _ _ hEq => by cases hEq)
        (whileUnmeasured_step_ret := fun _ _ _ hEq => by cases hEq) (whileUnmeasured_step_cont := fun _ _ _ _ _ hEq => by cases hEq)
        (forRange_ret := fun _ _ hEq => by cases hEq) (forRange_cont := fun _ _ _ _ hEq => by cases hEq)
        (obligations := fun _ _ hEq => by cases hEq) (assertion := fun _ _ hEq => by cases hEq)
        (application := fun _ _ hEq => by cases hEq)
        (zero := trivial) (step_ret := fun _ _ => trivial) (step_cont := fun _ _ _ _ => trivial)
        _ _ _ hW
    exact ⟨hDir next (pruneDeadBranches [.not g] next) (fun e hV h => (ihn [.not g] e hV res).mp h),
           hDir (pruneDeadBranches [.not g] next) next (fun e hV h => (ihn [.not g] e hV res).mpr h)⟩
  | whileUnmeasured g m inv b upds next _ ihn =>
    dsimp [pruneDeadBranches]
    have hDir : ∀ (n1 n2 : Flow) (hN : ∀ e, FactsHold [.not g] e →
        Flow.Evaluates fnEnv n1 e res → Flow.Evaluates fnEnv n2 e res) {e},
        Flow.Evaluates fnEnv (.whileUnmeasured g m inv b upds n1) e res →
        Flow.Evaluates fnEnv (.whileUnmeasured g m inv b upds n2) e res := by
      intro n1 n2 hN e hEv
      suffices hW : ∀ {f e r}, Flow.Evaluates fnEnv f e r →
          f = Flow.whileUnmeasured g m inv b upds n1 → r = res →
          Flow.Evaluates fnEnv (.whileUnmeasured g m inv b upds n2) e res from hW hEv rfl rfl
      intro f e r hW
      refine @Flow.Evaluates.rec fnEnv
        (motive_1 := fun f e r _ => f = Flow.whileUnmeasured g m inv b upds n1 → r = res →
          Flow.Evaluates fnEnv (.whileUnmeasured g m inv b upds n2) e res)
        (motive_2 := fun _ _ _ _ _ _ _ => True)
        (whileUnmeasured_false := fun hG hNext _ hEq hR => by
          cases hEq; subst hR
          have hV : FactsHold [.not g] _ := fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp
            exact (LawProp.evalBool_eq_false_iff _ _).mp hG
          exact .whileUnmeasured_false hG (hN _ hV hNext))
        (whileUnmeasured_step_ret := fun hG hB _ hEq hR => by
          cases hEq; subst hR; exact .whileUnmeasured_step_ret hG hB)
        (whileUnmeasured_step_cont := fun hG hB _ _ ihS hEq hR => by
          cases hEq; subst hR; exact .whileUnmeasured_step_cont hG hB (ihS rfl rfl))
        (ret := fun hEq => by cases hEq) (cont := fun hEq => by cases hEq)
        (unreachable := fun hEq => by cases hEq) (bind := fun _ _ hEq => by cases hEq)
        (castWidth := fun _ _ hEq => by cases hEq) (floatBin := fun _ _ hEq => by cases hEq)
        (callBind := fun _ _ hEq => by cases hEq) (branch_true := fun _ _ _ hEq => by cases hEq)
        (branch_false := fun _ _ _ hEq => by cases hEq) (ifJoin_true_ret := fun _ _ _ hEq => by cases hEq)
        (ifJoin_false_ret := fun _ _ _ hEq => by cases hEq) (ifJoin_true_cont := fun _ _ _ _ _ hEq => by cases hEq)
        (ifJoin_false_cont := fun _ _ _ _ _ hEq => by cases hEq) (whileLoop_false := fun _ _ _ hEq => by cases hEq)
        (whileLoop_step_ret := fun _ _ _ hEq => by cases hEq) (whileLoop_step_cont := fun _ _ _ _ _ hEq => by cases hEq)
        (forRange_ret := fun _ _ hEq => by cases hEq) (forRange_cont := fun _ _ _ _ hEq => by cases hEq)
        (obligations := fun _ _ hEq => by cases hEq) (assertion := fun _ _ hEq => by cases hEq)
        (application := fun _ _ hEq => by cases hEq)
        (zero := trivial) (step_ret := fun _ _ => trivial) (step_cont := fun _ _ _ _ => trivial)
        _ _ _ hW
    exact ⟨hDir next (pruneDeadBranches [.not g] next) (fun e hV h => (ihn [.not g] e hV res).mp h),
           hDir (pruneDeadBranches [.not g] next) next (fun e hV h => (ihn [.not g] e hV res).mpr h)⟩
  | forRange idx lo hi m inv b upds next _ ihn =>
    dsimp [pruneDeadBranches]
    constructor
    · intro hEv; cases hEv with
      | forRange_ret hF => exact .forRange_ret hF
      | forRange_cont hF hN => exact .forRange_cont hF ((ihn [] _ (fun _ h => by cases h) res).mp hN)
    · intro hEv; cases hEv with
      | forRange_ret hF => exact .forRange_ret hF
      | forRange_cont hF hN => exact .forRange_cont hF ((ihn [] _ (fun _ h => by cases h) res).mpr hN)
  | obligations gs next ih =>
    dsimp [pruneDeadBranches]
    constructor
    · intro hEv; cases hEv with | obligations hN => exact .obligations ((ih facts env valid res).mp hN)
    · intro hEv; cases hEv with | obligations hN => exact .obligations ((ih facts env valid res).mpr hN)
  | assertion ls cs next ih =>
    dsimp [pruneDeadBranches]
    constructor
    · intro hEv; cases hEv with | assertion hN => exact .assertion ((ih facts env valid res).mp hN)
    · intro hEv; cases hEv with | assertion hN => exact .assertion ((ih facts env valid res).mpr hN)
  | application c q n a next ih =>
    dsimp [pruneDeadBranches]
    constructor
    · intro hEv; cases hEv with | application hN => exact .application ((ih facts env valid res).mp hN)
    · intro hEv; cases hEv with | application hN => exact .application ((ih facts env valid res).mpr hN)

/-- Extract a proved equality `always result == rhs` where `rhs` is a pure, loop-free
    expression over only the function parameters (`< arity`). -/
def extractProvedEquality (arity : Nat) : List LawProp → Option LawExpr
  | [] => none
  | .eq (.var resSlot) rhs :: rest =>
    if resSlot == arity && exprVarsBelow arity rhs then some rhs
    else extractProvedEquality arity rest
  | .eq rhs (.var resSlot) :: rest =>
    if resSlot == arity && exprVarsBelow arity rhs then some rhs
    else extractProvedEquality arity rest
  | _ :: rest => extractProvedEquality arity rest

private theorem extractProvedEquality_sound (arity : Nat) (posts : List LawProp) (rhs : LawExpr)
    (hExt : extractProvedEquality arity posts = some rhs) :
    exprVarsBelow arity rhs = true ∧
      ((.eq (.var arity) rhs) ∈ posts ∨ (.eq rhs (.var arity)) ∈ posts) := by
  induction posts with
  | nil => simp [extractProvedEquality] at hExt
  | cons head tail ih =>
    cases head with
    | eq a b =>
      cases a with
      | var idA =>
        dsimp [extractProvedEquality] at hExt
        split at hExt
        · next hCond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          simp only [Option.some.injEq] at hExt
          subst hExt
          exact ⟨hCond.2, Or.inl (by simp [hCond.1])⟩
        · obtain ⟨hB, hMem⟩ := ih hExt
          exact ⟨hB, hMem.elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) (fun h => Or.inr (List.mem_cons_of_mem _ h))⟩
      | _ =>
        cases b with
        | var idB =>
          dsimp [extractProvedEquality] at hExt
          split at hExt
          · next hCond =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            simp only [Option.some.injEq] at hExt
            subst hExt
            exact ⟨hCond.2, Or.inr (by simp [hCond.1])⟩
          · obtain ⟨hB, hMem⟩ := ih hExt
            exact ⟨hB, hMem.elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) (fun h => Or.inr (List.mem_cons_of_mem _ h))⟩
        | _ =>
          obtain ⟨hB, hMem⟩ := ih hExt
          exact ⟨hB, hMem.elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) (fun h => Or.inr (List.mem_cons_of_mem _ h))⟩
    | _ =>
      obtain ⟨hB, hMem⟩ := ih hExt
      exact ⟨hB, hMem.elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) (fun h => Or.inr (List.mem_cons_of_mem _ h))⟩

/-- Fold any verified function whose postcondition proves `always result == rhs`
    (for a pure, loop-free `rhs` over parameters) to `return rhs`. -/
def foldProvedEquality (f : VerifiedFn) : Flow :=
  match extractProvedEquality f.params.length f.postconditions with
  | some rhs => .ret rhs
  | none => f.flow

/-- Post-admission verified optimization over `Flow`:
    1. `foldProvedEquality`: collapses any verified function with `always result == rhs` to `.ret rhs`.
    2. `pruneDeadBranches`: eliminates `branch`/`ifJoin` with proved-constant guards. -/
def optimizeByLaws (f : VerifiedFn) : Flow :=
  pruneDeadBranches f.preconditions (foldProvedEquality f)

theorem Flow.Evaluates.deterministic (fnEnv : FnEnv) (flow : Flow) (env : Env)
    {r1 r2 : ExecResult Env}
    (h1 : Flow.Evaluates fnEnv flow env r1)
    (h2 : Flow.Evaluates fnEnv flow env r2) : r1 = r2 := by
  suffices h : ∀ {f e r1}, Flow.Evaluates fnEnv f e r1 →
      ∀ (r2 : ExecResult Env), Flow.Evaluates fnEnv f e r2 → r1 = r2 from h h1 r2 h2
  intro f e r1 h1
  refine @Flow.Evaluates.rec fnEnv
    (motive_1 := fun f e r1 _ => ∀ r2, Flow.Evaluates fnEnv f e r2 → r1 = r2)
    (motive_2 := fun idx body upds steps e r1 _ =>
      ∀ r2, Flow.ForEvaluates fnEnv idx body upds steps e r2 → r1 = r2)
    (ret := fun _ h2 => by cases h2; rfl)
    (cont := fun _ h2 => by cases h2; rfl)
    (unreachable := fun _ h2 => by cases h2; rfl)
    (bind := fun _ ih _ h2 => by cases h2 with | bind h => exact ih _ h)
    (castWidth := fun _ ih _ h2 => by cases h2 with | castWidth h => exact ih _ h)
    (floatBin := fun _ ih _ h2 => by cases h2 with | floatBin h => exact ih _ h)
    (callBind := fun _ ih _ h2 => by cases h2 with | callBind h => exact ih _ h)
    (branch_true := fun hG _ ih _ h2 => by
      cases h2 with
      | branch_true _ h => exact ih _ h
      | branch_false hF _ => rw [hG] at hF; cases hF)
    (branch_false := fun hG _ ih _ h2 => by
      cases h2 with
      | branch_true hT _ => rw [hG] at hT; cases hT
      | branch_false _ h => exact ih _ h)
    (ifJoin_true_ret := fun hG _ ih _ h2 => by
      cases h2 with
      | ifJoin_true_ret _ h => exact ih _ h
      | ifJoin_false_ret hF _ => rw [hG] at hF; cases hF
      | ifJoin_true_cont _ h _ => cases ih _ h
      | ifJoin_false_cont hF _ _ => rw [hG] at hF; cases hF)
    (ifJoin_false_ret := fun hG _ ih _ h2 => by
      cases h2 with
      | ifJoin_true_ret hT _ => rw [hG] at hT; cases hT
      | ifJoin_false_ret _ h => exact ih _ h
      | ifJoin_true_cont hT _ _ => rw [hG] at hT; cases hT
      | ifJoin_false_cont _ h _ => cases ih _ h)
    (ifJoin_true_cont := fun hG _ _ ihy ihn _ h2 => by
      cases h2 with
      | ifJoin_true_ret _ h => cases ihy _ h
      | ifJoin_false_ret hF _ => rw [hG] at hF; cases hF
      | ifJoin_true_cont _ h1 h2 =>
        have hEq := ihy _ h1
        cases hEq
        exact ihn _ h2
      | ifJoin_false_cont hF _ _ => rw [hG] at hF; cases hF)
    (ifJoin_false_cont := fun hG _ _ ihn ihnext _ h2 => by
      cases h2 with
      | ifJoin_true_ret hT _ => rw [hG] at hT; cases hT
      | ifJoin_false_ret _ h => cases ihn _ h
      | ifJoin_true_cont hT _ _ => rw [hG] at hT; cases hT
      | ifJoin_false_cont _ h1 h2 =>
        have hEq := ihn _ h1
        cases hEq
        exact ihnext _ h2)
    (whileLoop_false := fun hG _ ih _ h2 => by
      cases h2 with
      | whileLoop_false _ h => exact ih _ h
      | whileLoop_step_ret hT _ => rw [hG] at hT; cases hT
      | whileLoop_step_cont hT _ _ => rw [hG] at hT; cases hT)
    (whileLoop_step_ret := fun hG _ ih _ h2 => by
      cases h2 with
      | whileLoop_false hF _ => rw [hG] at hF; cases hF
      | whileLoop_step_ret _ h => exact ih _ h
      | whileLoop_step_cont _ h _ => cases ih _ h)
    (whileLoop_step_cont := fun hG _ _ ihB ihL _ h2 => by
      cases h2 with
      | whileLoop_false hF _ => rw [hG] at hF; cases hF
      | whileLoop_step_ret _ h => cases ihB _ h
      | whileLoop_step_cont _ h1 h2 =>
        have hEq := ihB _ h1
        cases hEq
        exact ihL _ h2)
    (whileUnmeasured_false := fun hG _ ih _ h2 => by
      cases h2 with
      | whileUnmeasured_false _ h => exact ih _ h
      | whileUnmeasured_step_ret hT _ => rw [hG] at hT; cases hT
      | whileUnmeasured_step_cont hT _ _ => rw [hG] at hT; cases hT)
    (whileUnmeasured_step_ret := fun hG _ ih _ h2 => by
      cases h2 with
      | whileUnmeasured_false hF _ => rw [hG] at hF; cases hF
      | whileUnmeasured_step_ret _ h => exact ih _ h
      | whileUnmeasured_step_cont _ h _ => cases ih _ h)
    (whileUnmeasured_step_cont := fun hG _ _ ihB ihL _ h2 => by
      cases h2 with
      | whileUnmeasured_false hF _ => rw [hG] at hF; cases hF
      | whileUnmeasured_step_ret _ h => cases ihB _ h
      | whileUnmeasured_step_cont _ h1 h2 =>
        have hEq := ihB _ h1
        cases hEq
        exact ihL _ h2)
    (forRange_ret := fun _ ih _ h2 => by
      cases h2 with
      | forRange_ret h => exact ih _ h
      | forRange_cont h _ => cases ih _ h)
    (forRange_cont := fun _ _ ihF ihN _ h2 => by
      cases h2 with
      | forRange_ret h => cases ihF _ h
      | forRange_cont h1 h2 =>
        have hEq := ihF _ h1
        cases hEq
        exact ihN _ h2)
    (obligations := fun _ ih _ h2 => by cases h2 with | obligations h => exact ih _ h)
    (assertion := fun _ ih _ h2 => by cases h2 with | assertion h => exact ih _ h)
    (application := fun _ ih _ h2 => by cases h2 with | application h => exact ih _ h)
    (zero := fun _ h2 => by cases h2; rfl)
    (step_ret := fun _ ih _ h2 => by
      cases h2 with
      | step_ret h => exact ih _ h
      | step_cont h _ => cases ih _ h)
    (step_cont := fun _ _ ihB ihR _ h2 => by
      cases h2 with
      | step_ret h => cases ihB _ h
      | step_cont h1 h2 =>
        have hEq := ihB _ h1
        cases hEq
        exact ihR _ h2)
    _ _ _ h1

theorem optimizeByLaws_equiv (f : VerifiedFn) (fnEnv : FnEnv) (env : Env)
    (hPre : FactsHold f.preconditions env)
    (hTotal : ∃ v, Flow.Evaluates fnEnv f.flow env (.ret v) ∧
      ∀ q ∈ f.postconditions, q.Holds (fun i => if i < f.params.length then env i else v)) :
    ∀ res, Flow.Evaluates fnEnv (optimizeByLaws f) env res ↔ Flow.Evaluates fnEnv f.flow env res := by
  intro res
  unfold optimizeByLaws
  rw [← pruneDeadBranches_equiv fnEnv f.preconditions (foldProvedEquality f) env hPre res]
  unfold foldProvedEquality
  cases hExt : extractProvedEquality f.params.length f.postconditions with
  | none => rfl
  | some rhs =>
    obtain ⟨v, hEvalV, hPostV⟩ := hTotal
    obtain ⟨hBelow, hMem⟩ := extractProvedEquality_sound f.params.length f.postconditions rhs hExt
    have hEqV : v = rhs.eval env := by
      have hEvalRhs : rhs.eval (fun i => if i < f.params.length then env i else v) = rhs.eval env :=
        exprVarsBelow_eval f.params.length rhs hBelow _ env (fun i hi => by simp [hi])
      rcases hMem with hL | hR
      · have h := hPostV _ hL
        simp only [LawProp.Holds, LawExpr.eval, Nat.lt_irrefl, ↓reduceIte] at h
        exact h.trans hEvalRhs
      · have h := hPostV _ hR
        simp only [LawProp.Holds, LawExpr.eval, Nat.lt_irrefl, ↓reduceIte] at h
        exact h.symm.trans hEvalRhs
    constructor
    · intro hRet
      cases hRet
      rw [← hEqV]
      exact hEvalV
    · intro hOrig
      have hDet := Flow.Evaluates.deterministic fnEnv f.flow env hOrig hEvalV
      subst hDet
      rw [hEqV]
      exact .ret

private def sampleCollatzFn : VerifiedFn :=
  { name := "compute_collatz"
    params := [⟨"n", .u32⟩]
    resultWidth := .u64
    preconditions := [.lt (.const 0) (.var 0), .lt (.var 0) (.const (2 ^ 32))]
    postconditions := [.eq (.var 1) (.const 1)]
    measure := none
    flow := .castWidth 1 .u32 .u64 (.var 0) (.ret (.var 1)) }

example : foldProvedEquality sampleCollatzFn = .ret (.const 1) := rfl

private def sampleClosedFormFn : VerifiedFn :=
  { name := "sum_to"
    params := [⟨"n", .u32⟩]
    resultWidth := .u64
    preconditions := [.lt (.var 0) (.const (2 ^ 32))]
    postconditions := [.eq (.var 1) (.div (.mul (.var 0) (.add (.var 0) (.const 1))) (.const 2))]
    measure := none
    flow := .ret (.const 0) }

example : foldProvedEquality sampleClosedFormFn =
    .ret (.div (.mul (.var 0) (.add (.var 0) (.const 1))) (.const 2)) := rfl

private def sampleBranchFlow : Flow :=
  .branch (.lt (.var 0) (.const 10)) (.ret (.const 42)) (.ret (.const 99))

example : pruneDeadBranches [.lt (.var 0) (.const 5)] sampleBranchFlow = .ret (.const 42) := rfl

end Aethel.PointPackage

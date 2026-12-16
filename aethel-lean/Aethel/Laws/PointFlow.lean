import Aethel.Laws.PointDeclarations
import Aethel.Laws.ExecutionProofs

namespace Aethel.PointPackage

open LawAutoProver PointLaws

/-- An annotation retains both its source meaning and the fact context at
    its position. Only the executable scalar operations enter runtime code. -/
inductive Flow where
  | ret (value : LawExpr)
  | cont
  | unreachable (locals : List Parameter)
  | bind (id : Nat) (value : LawExpr) (next : Flow)
  | castWidth (id : Nat) (src dst : Width) (value : LawExpr) (next : Flow)
  | floatBin (id : Nat) (kind : Aethel.StrictFloat.Kind) (op : Aethel.StrictFloat.BinOp)
      (lhs rhs : LawExpr) (next : Flow)
  | callBind (id : Nat) (callee : String) (args : List LawExpr) (next : Flow)
  | branch (guard : LawProp) (yes no : Flow)
  | ifJoin (guard : LawProp) (yes no next : Flow)
  | whileLoop (guard : LawProp) (modified : List Nat)
      (invariants : List LawProp) (measure : LawExpr) (body : Flow) (updates : List (Nat × LawExpr)) (next : Flow)
  | whileUnmeasured (guard : LawProp) (modified : List Nat)
      (invariants : List LawProp) (body : Flow) (updates : List (Nat × LawExpr)) (next : Flow)
  | forRange (idx : Nat) (lo hi : LawExpr) (modified : List Nat)
      (invariants : List LawProp) (body : Flow) (updates : List (Nat × LawExpr)) (next : Flow)
  | obligations (goals : List LawProp) (next : Flow)
  | assertion (locals : List Parameter) (clauses : List String) (next : Flow)
  | application (caller : String) (qualifier : Option String) (name : String)
      (arguments : List Argument) (next : Flow)

def Flow.erase : Flow → Code
  | .ret value => .ret value
  | .cont => .cont
  | .unreachable _ => .unreachable
  | .bind id value next => .bind id value next.erase
  | .castWidth id _ dst value next => .bind id (.wrap dst.bits value) next.erase
  | .floatBin id kind op lhs rhs next => .floatBin id kind op lhs rhs next.erase
  | .callBind id callee args next => .callBind id callee args next.erase
  | .branch guard yes no => .branch guard yes.erase no.erase
  | .ifJoin guard yes no next => .ifJoin guard yes.erase no.erase next.erase
  | .whileLoop guard modified _ measure body updates next => .whileLoop guard modified measure body.erase updates next.erase
  | .whileUnmeasured _ _ _ _ _ _ => .unreachable
  | .forRange idx lo hi modified _ body updates next => .forRange idx lo hi modified body.erase updates next.erase
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next => next.erase

abbrev FnEnv := String → List Nat → Nat

/-- Execute scalar operations and pass through compile-time annotations. -/
def Flow.runAuxWith (fnEnv : FnEnv) (env : Env) : Flow → ExecResult Env
  | .ret value => .ret (value.eval env)
  | .cont => .cont env
  | .unreachable _ => .ret 0
  | .bind id value next => next.runAuxWith fnEnv (update env id (value.eval env))
  | .castWidth id _ dst value next => next.runAuxWith fnEnv (update env id ((value.eval env) % 2 ^ dst.bits))
  | .floatBin id kind op lhs rhs next =>
    next.runAuxWith fnEnv (update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env)))
  | .callBind id callee args next =>
    next.runAuxWith fnEnv (update env id (fnEnv callee (args.map (·.eval env))))
  | .branch guard yes no =>
    if guard.evalBool env then yes.runAuxWith fnEnv env else no.runAuxWith fnEnv env
  | .ifJoin guard yes no next =>
    match (if guard.evalBool env then yes.runAuxWith fnEnv env else no.runAuxWith fnEnv env) with
    | .cont env' => next.runAuxWith fnEnv env'
    | .ret v => .ret v
  | .whileLoop guard _ _ measure bodyFlow updates next =>
    match runWhileAux guard (fun e => bodyFlow.runAuxWith fnEnv e) updates (measure.eval env + 1) env with
    | .cont env' => next.runAuxWith fnEnv env'
    | .ret v => .ret v
  | .whileUnmeasured _ _ _ _ _ _ => .ret 0
  | .forRange idx lo hi _ _ bodyFlow updates next =>
    let loVal := lo.eval env
    let hiVal := hi.eval env
    match runForAux idx (fun e => bodyFlow.runAuxWith fnEnv e) updates (hiVal - loVal) (update env idx loVal) with
    | .cont env' => next.runAuxWith fnEnv env'
    | .ret v => .ret v
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next => next.runAuxWith fnEnv env

def Flow.runAux (env : Env) (flow : Flow) : ExecResult Env :=
  flow.runAuxWith (fun _ _ => 0) env

def Flow.run (env : Env) (flow : Flow) : Nat :=
  match flow.runAux env with
  | .ret value => value
  | .cont _ => 0

theorem Flow.erase_runAuxWith (fnEnv : FnEnv) (flow : Flow) (env : Env) :
    flow.erase.runAuxWith fnEnv env = flow.runAuxWith fnEnv env := by
  induction flow generalizing env with
  | ret | cont | unreachable => rfl
  | bind id value next ih => exact ih _
  | castWidth id src dst value next ih => exact ih _
  | floatBin id kind op lhs rhs next ih => exact ih _
  | callBind id callee args next ih => exact ih _
  | branch guard yes no ihYes ihNo =>
    simp [Flow.erase, Flow.runAuxWith, Code.runAuxWith, ihYes, ihNo]
  | ifJoin guard yes no next ihYes ihNo ihNext =>
    dsimp [Flow.erase, Flow.runAuxWith, Code.runAuxWith]
    rw [ihYes, ihNo]
    cases (if guard.evalBool env then yes.runAuxWith fnEnv env else no.runAuxWith fnEnv env) with
    | cont env' => exact ihNext env'
    | ret v => rfl
  | whileLoop guard modified invariants measure bodyFlow updates next ihBody ihNext =>
    dsimp [Flow.erase, Flow.runAuxWith, Code.runAuxWith]
    have hW : ∀ fuel e, runWhileAux guard (fun x => bodyFlow.erase.runAuxWith fnEnv x) updates fuel e =
        runWhileAux guard (fun x => bodyFlow.runAuxWith fnEnv x) updates fuel e := by
      intro fuel
      induction fuel with
      | zero => intro _; rfl
      | succ fuel ihF =>
        intro e
        dsimp [runWhileAux]
        split
        · rw [ihBody e]; cases bodyFlow.runAuxWith fnEnv e <;> simp [ihF]
        · rfl
    rw [hW]
    cases runWhileAux guard (fun e => bodyFlow.runAuxWith fnEnv e) updates (measure.eval env + 1) env with
    | cont env' => exact ihNext env'
    | ret v => rfl
  | whileUnmeasured _ _ _ _ _ _ _ _ => rfl
  | forRange idx lo hi modified invariants bodyFlow updates next ihBody ihNext =>
    dsimp [Flow.erase, Flow.runAuxWith, Code.runAuxWith]
    have hF : ∀ steps e, runForAux idx (fun x => bodyFlow.erase.runAuxWith fnEnv x) updates steps e =
        runForAux idx (fun x => bodyFlow.runAuxWith fnEnv x) updates steps e := by
      intro steps
      induction steps with
      | zero => intro _; rfl
      | succ steps ihS =>
        intro e
        dsimp [runForAux]
        rw [ihBody e]; cases bodyFlow.runAuxWith fnEnv e <;> simp [ihS]
    rw [hF]
    cases runForAux idx (fun e => bodyFlow.runAuxWith fnEnv e) updates (hi.eval env - lo.eval env) (update env idx (lo.eval env)) with
    | cont env' => exact ihNext env'
    | ret v => rfl
  | obligations goals next ih => exact ih _
  | assertion locals clauses next ih => exact ih _
  | application caller qualifier name arguments next ih => exact ih _

theorem Flow.erase_runAux (flow : Flow) (env : Env) :
    flow.erase.runAux env = flow.runAux env :=
  flow.erase_runAuxWith _ env

theorem Flow.erase_run (flow : Flow) (env : Env) :
    flow.erase.run env = flow.run env :=
  congrArg (fun r => match r with | .ret value => value | .cont _ => 0) (flow.erase_runAux env)

abbrev FactsHold (facts : List LawProp) (env : Env) := ∀ p ∈ facts, p.Holds env

structure CalleeSummary where
  name : String
  arity : Nat
  resultWidth : Width
  preconditions : List LawProp
  postconditions : List LawProp

def substituteCallPre (args : List LawExpr) (p : LawProp) : LawProp :=
  substituteProp (fun i => args[i]?.getD (.const 0)) p

def substituteCallPost (args : List LawExpr) (resSlot : Nat) (p : LawProp) : LawProp :=
  substituteProp (fun i => if i < args.length then args[i]?.getD (.const 0) else .var resSlot) p

def FnFits (fnEnv : FnEnv) (summaries : List CalleeSummary) : Prop :=
  ∀ s ∈ summaries, ∀ argVals : List Nat, argVals.length = s.arity →
    (∀ p ∈ s.preconditions, p.Holds (fun i => argVals[i]?.getD 0)) →
    let res := fnEnv s.name argVals
    res < 2 ^ s.resultWidth.bits ∧
      ∀ q ∈ s.postconditions, q.Holds (fun i => if i < argVals.length then argVals[i]?.getD 0 else res)

theorem substituteCallPre_holds (args : List LawExpr) (env : Env) (p : LawProp) :
    (substituteCallPre args p).Holds env ↔
      p.Holds (fun i => (args.map (·.eval env))[i]?.getD 0) := by
  unfold substituteCallPre
  rw [substituteProp_holds]
  have hEq : argumentsEnv (fun i => args[i]?.getD (.const 0)) env =
      fun i => (args.map (·.eval env))[i]?.getD 0 := by
    funext i
    dsimp [argumentsEnv]
    cases h : args[i]? with
    | none => simp [List.getElem?_eq_none_iff.mp h, LawExpr.eval]
    | some e =>
      have hLt : i < args.length := (List.getElem?_eq_some_iff.mp h).1
      simp [List.getElem?_map, h]
  rw [hEq]

theorem substituteCallPost_holds (args : List LawExpr) (resSlot res : Nat) (env : Env) (p : LawProp)
    (hFresh : args.all (LawExpr.avoids resSlot) = true) :
    (substituteCallPost args resSlot p).Holds (update env resSlot res) ↔
      p.Holds (fun i => if i < (args.map (·.eval env)).length then (args.map (·.eval env))[i]?.getD 0 else res) := by
  unfold substituteCallPost
  rw [substituteProp_holds]
  have hEq : argumentsEnv (fun i => if i < args.length then args[i]?.getD (.const 0) else .var resSlot)
      (update env resSlot res) =
      fun i => if i < (args.map (·.eval env)).length then (args.map (·.eval env))[i]?.getD 0 else res := by
    funext i
    dsimp [argumentsEnv]
    split
    · next hLt =>
      simp only [List.length_map, hLt, ↓reduceIte]
      have hSome : args[i]? = some args[i] := List.getElem?_eq_getElem hLt
      have hAvoids : LawExpr.avoids resSlot args[i] = true :=
        List.all_eq_true.mp hFresh args[i] (List.getElem_mem hLt)
      rw [hSome]
      simp only [Option.getD_some, List.getElem?_map, hSome, Option.map_some]
      exact LawExpr.eval_update_of_avoids args[i] env resSlot res hAvoids
    · next hGe =>
      simp only [List.length_map, hGe, ↓reduceIte, LawExpr.eval, update, ↓reduceIte]
  rw [hEq]

def Flow.assignedVars : Flow → List Nat
  | .ret _ | .cont | .unreachable _ => []
  | .bind id _ next | .castWidth id _ _ _ next | .floatBin id _ _ _ _ next
  | .callBind id _ _ next => id :: next.assignedVars
  | .branch _ yes no => yes.assignedVars ++ no.assignedVars
  | .ifJoin _ yes no next => yes.assignedVars ++ no.assignedVars ++ next.assignedVars
  | .whileLoop _ _ _ _ body updates next => body.assignedVars ++ updates.map Prod.fst ++ next.assignedVars
  | .whileUnmeasured _ _ _ body updates next => body.assignedVars ++ updates.map Prod.fst ++ next.assignedVars
  | .forRange idx _ _ _ _ body updates next => idx :: body.assignedVars ++ updates.map Prod.fst ++ next.assignedVars
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next => next.assignedVars

theorem Flow.runAuxWith_preserves_unassigned (flow : Flow) (fnEnv : FnEnv) (env env' : Env)
    (hCont : flow.runAuxWith fnEnv env = .cont env') :
    ∀ i, i ∉ flow.assignedVars → env' i = env i := by
  induction flow generalizing env env' with
  | ret _ | unreachable _ => cases hCont
  | cont => cases hCont; intro _ _; rfl
  | bind id value next ih =>
    intro i hi
    have hMem : i ∉ next.assignedVars ∧ i ≠ id := by
      simp only [Flow.assignedVars, List.mem_cons, not_or] at hi
      exact ⟨hi.2, hi.1⟩
    rw [ih _ _ hCont i hMem.1, update]
    simp [hMem.2]
  | castWidth id src dst value next ih =>
    intro i hi
    have hMem : i ∉ next.assignedVars ∧ i ≠ id := by
      simp only [Flow.assignedVars, List.mem_cons, not_or] at hi
      exact ⟨hi.2, hi.1⟩
    rw [ih _ _ hCont i hMem.1, update]
    simp [hMem.2]
  | floatBin id kind op lhs rhs next ih =>
    intro i hi
    have hMem : i ∉ next.assignedVars ∧ i ≠ id := by
      simp only [Flow.assignedVars, List.mem_cons, not_or] at hi
      exact ⟨hi.2, hi.1⟩
    rw [ih _ _ hCont i hMem.1, update]
    simp [hMem.2]
  | callBind id callee args next ih =>
    dsimp [Flow.runAuxWith] at hCont
    intro i hi
    have hMem : i ∉ next.assignedVars ∧ i ≠ id := by
      simp only [Flow.assignedVars, List.mem_cons, not_or] at hi
      exact ⟨hi.2, hi.1⟩
    rw [ih _ _ hCont i hMem.1, update]
    simp [hMem.2]
  | branch guard yes no ihYes ihNo =>
    dsimp [Flow.runAuxWith] at hCont
    intro i hi
    simp only [Flow.assignedVars, List.mem_append, not_or] at hi
    split at hCont
    · exact ihYes env env' hCont i hi.1
    · exact ihNo env env' hCont i hi.2
  | ifJoin guard yes no next ihYes ihNo ihNext =>
    dsimp [Flow.runAuxWith] at hCont
    intro i hi
    simp only [Flow.assignedVars, List.mem_append, not_or] at hi
    split at hCont
    · next envMid hArm =>
      split at hArm
      · rw [ihNext envMid env' hCont i hi.2, ihYes env envMid hArm i hi.1.1]
      · rw [ihNext envMid env' hCont i hi.2, ihNo env envMid hArm i hi.1.2]
    · cases hCont
  | whileLoop guard _ _ _ bodyFlow updates next ihBody ihNext =>
    dsimp [Flow.runAuxWith] at hCont
    intro i hi
    simp only [Flow.assignedVars, List.mem_append, not_or] at hi
    have hNotBody : i ∉ bodyFlow.assignedVars := hi.1.1
    have hNotUpd : i ∉ updates.map Prod.fst := hi.1.2
    have hNotNext : i ∉ next.assignedVars := hi.2
    split at hCont
    · next envMid hLoop =>
      rw [ihNext envMid env' hCont i hNotNext]
      have hWhile : ∀ (fuel : Nat) (e e' : Env),
          runWhileAux guard (bodyFlow.runAuxWith fnEnv) updates fuel e = .cont e' →
          e' i = e i := by
        intro fuel
        induction fuel with
        | zero => intro e e' h; cases h; rfl
        | succ f ihF =>
          intro e e' h
          simp only [runWhileAux] at h
          split at h
          · split at h
            · next e1 hB =>
              rw [ihF (applyUpdates updates e1) e' h, applyUpdates_eq_of_not_mem updates e1 i hNotUpd, ihBody e e1 hB i hNotBody]
            · cases h
          · cases h; rfl
      exact hWhile _ env envMid hLoop
    · cases hCont
  | whileUnmeasured _ _ _ _ _ _ _ _ => cases hCont
  | forRange idx lo hi _ _ bodyFlow updates next ihBody ihNext =>
    dsimp [Flow.runAuxWith] at hCont
    intro i hMem
    simp only [Flow.assignedVars, List.mem_cons, List.mem_append, not_or] at hMem
    have hNe : i ≠ idx := hMem.1.1.1
    have hNotBody : i ∉ bodyFlow.assignedVars := hMem.1.1.2
    have hNotUpd : i ∉ updates.map Prod.fst := hMem.1.2
    have hNotNext : i ∉ next.assignedVars := hMem.2
    split at hCont
    · next envMid hFor =>
      rw [ihNext envMid env' hCont i hNotNext]
      have hForAux : ∀ (steps : Nat) (e e' : Env),
          runForAux idx (bodyFlow.runAuxWith fnEnv) updates steps e = .cont e' →
          e' i = e i := by
        intro steps
        induction steps with
        | zero => intro e e' h; cases h; rfl
        | succ s ihS =>
          intro e e' h
          simp only [runForAux] at h
          split at h
          · next e1 hB =>
            have hNotUpd' : i ∉ ((idx, .add (.var idx) (.const 1)) :: updates).map Prod.fst := by
              simp [hNe, hNotUpd]
            rw [ihS _ e' h, applyUpdates_eq_of_not_mem _ e1 i hNotUpd', ihBody e e1 hB i hNotBody]
          · cases h
      rw [hForAux _ (update env idx (lo.eval env)) envMid hFor, update]
      simp [hNe]
    · cases hCont
  | obligations _ next ih | assertion _ _ next ih | application _ _ _ _ next ih =>
    exact ih env env' hCont

inductive Flow.WhileExec (fnEnv : FnEnv) (guard : LawProp) (body : Flow) :
    Env → ExecResult Env → Prop where
  | exit_false {env : Env} :
      guard.evalBool env = false → Flow.WhileExec fnEnv guard body env (.cont env)
  | step_ret {env : Env} {v : Nat} :
      guard.evalBool env = true → body.runAuxWith fnEnv env = .ret v →
      Flow.WhileExec fnEnv guard body env (.ret v)
  | step_cont {env env' : Env} {res : ExecResult Env} :
      guard.evalBool env = true → body.runAuxWith fnEnv env = .cont env' →
      Flow.WhileExec fnEnv guard body env' res →
      Flow.WhileExec fnEnv guard body env res

def castBindingFacts (id : Nat) (src dst : Width) (value : LawExpr) (facts : List LawProp) : List LawProp :=
  if !src.isFloat && !dst.isFloat then
    if provePoint facts (.lt value (.const (2 ^ dst.bits))) then
      bindingFacts id value
    else
      bindingFacts id (.wrap dst.bits value)
  else
    [.lt (.var id) (.const (2 ^ dst.bits))]

abbrev ScalarProofs := List { g : LawGoal // g.Valid }

def Entailed (facts : List LawProp) (goal : LawProp) : Prop :=
  ∀ env, FactsHold facts env → goal.Holds env

private theorem entailed_sound (facts : List LawProp) (goal : LawProp) (env : Env)
    (h : Entailed facts goal) : FactsHold facts env → goal.Holds env := h env

def proveWith (proofs : ScalarProofs) (facts : List LawProp) (goal : LawProp) : Bool :=
  provePoint facts goal || (LawGoal.discharge ⟨"", facts, goal⟩ proofs).isSome

theorem proveWith_sound {proofs : ScalarProofs} {facts : List LawProp} {goal : LawProp}
    (h : proveWith proofs facts goal = true) : Entailed facts goal := by
  rcases Bool.or_eq_true_iff.mp h with auto | manual
  · exact fun env => provePoint_sound facts goal env auto
  · obtain ⟨⟨valid⟩, _⟩ := Option.isSome_iff_exists.mp manual
    exact valid

/-- A proof tree indexed by the exact flow, entry facts, and fallthrough facts. -/
inductive AcceptedBlock (package : CheckedSnapshot) (summaries : List CalleeSummary)
    (retEnsures : LawExpr → List LawProp) :
    List LawProp → Flow → Option (List LawProp) → Type where
  | ret {value : LawExpr} :
      (∀ p ∈ retEnsures value, Entailed facts p) →
      AcceptedBlock package summaries retEnsures facts (.ret value) none
  | cont : AcceptedBlock package summaries retEnsures facts .cont (some facts)
  | unreachable :
      Entailed facts .ff →
      AcceptedBlock package summaries retEnsures facts (.unreachable locals) none
  | bind {id : Nat} :
      AcceptedBlock package summaries retEnsures (bindingFacts id value ++ facts.map (filterAvoids id)) next out →
      AcceptedBlock package summaries retEnsures facts (.bind id value next) out
  | castWidth {id : Nat} {src dst : Width} {value : LawExpr} :
      AcceptedBlock package summaries retEnsures
        (castBindingFacts id src dst value facts ++ facts.map (filterAvoids id)) next out →
      AcceptedBlock package summaries retEnsures facts (.castWidth id src dst value next) out
  | floatBin {id : Nat} {kind : Aethel.StrictFloat.Kind} {op : Aethel.StrictFloat.BinOp}
      {lhs rhs : LawExpr} :
      AcceptedBlock package summaries retEnsures
        (.lt (.var id) (.const (2 ^ (Width.float kind).bits)) :: facts.map (filterAvoids id)) next out →
      AcceptedBlock package summaries retEnsures facts (.floatBin id kind op lhs rhs next) out
  | callBind {id : Nat} (summary : CalleeSummary) :
      summary ∈ summaries →
      summary.name = callee →
      args.length = summary.arity →
      args.all (LawExpr.avoids id) = true →
      (∀ p ∈ summary.preconditions, Entailed facts (substituteCallPre args p)) →
      AcceptedBlock package summaries retEnsures
        (.lt (.var id) (.const (2 ^ summary.resultWidth.bits)) ::
          summary.postconditions.map (substituteCallPost args id) ++ facts.map (filterAvoids id))
        next out →
      AcceptedBlock package summaries retEnsures facts (.callBind id callee args next) out
  | branch {guard : LawProp} :
      AcceptedBlock package summaries retEnsures (guard :: facts) yes outYes →
      AcceptedBlock package summaries retEnsures (.not guard :: facts) no outNo →
      AcceptedBlock package summaries retEnsures facts (.branch guard yes no) (joinFacts outYes outNo)
  | ifJoin_none {guard : LawProp} :
      AcceptedBlock package summaries retEnsures (guard :: facts) yes outYes →
      AcceptedBlock package summaries retEnsures (.not guard :: facts) no outNo →
      joinFacts outYes outNo = none →
      AcceptedBlock package summaries retEnsures facts (.ifJoin guard yes no next) none
  | ifJoin_some {guard : LawProp} :
      AcceptedBlock package summaries retEnsures (guard :: facts) yes outYes →
      AcceptedBlock package summaries retEnsures (.not guard :: facts) no outNo →
      joinFacts outYes outNo = some joined →
      AcceptedBlock package summaries retEnsures joined next out →
      AcceptedBlock package summaries retEnsures facts (.ifJoin guard yes no next) out
  | obligations (site : CheckedSite facts) :
      site.conclusions = goals →
      AcceptedBlock package summaries retEnsures (site.conclusions ++ facts) next out →
      AcceptedBlock package summaries retEnsures facts (.obligations goals next) out
  | assertion (site : CheckedSite facts) :
      inlineGoals locals (clauses.length + 1) [] clauses = .ok (site.conclusions, true) →
      AcceptedBlock package summaries retEnsures (site.conclusions ++ facts) next out →
      AcceptedBlock package summaries retEnsures facts (.assertion locals clauses next) out
  | application (site : CheckedSite facts) :
      checkNamed package caller qualifier name arguments facts = .ok site →
      AcceptedBlock package summaries retEnsures (site.conclusions ++ facts) next out →
      AcceptedBlock package summaries retEnsures facts (.application caller qualifier name arguments next) out
  | whileLoop {guard : LawProp} {modified : List Nat}
      {invariants : List LawProp} {measure : LawExpr} {body : Flow} {updates : List (Nat × LawExpr)}
      {next : Flow} {outBody : Option (List LawProp)} :
      body.assignedVars.all (· ∈ modified) = true →
      (updates.map Prod.fst).all (· ∈ modified) = true →
      body.assignedVars.all (fun v => LawExpr.avoids v measure) = true →
      (∀ inv ∈ invariants, Entailed facts inv) →
      AcceptedBlock package summaries retEnsures
        (guard :: (invariants ++ facts.map (filterAvoidsMany modified)))
        body outBody →
      (∀ bodyOut, outBody = some bodyOut →
        (∀ inv ∈ invariants, Entailed bodyOut (substituteProp (updatesSubst updates) inv)) ∧
        Entailed bodyOut (.lt (substituteExpr (updatesSubst updates) measure) measure)) →
      AcceptedBlock package summaries retEnsures
        (.not guard :: (invariants ++ facts.map (filterAvoidsMany modified))) next out →
      AcceptedBlock package summaries retEnsures facts
        (.whileLoop guard modified invariants measure body updates next) out
  | whileUnmeasured {guard : LawProp} {modified : List Nat}
      {invariants : List LawProp} {body : Flow} {updates : List (Nat × LawExpr)}
      {next : Flow} {outBody : Option (List LawProp)} :
      body.assignedVars.all (· ∈ modified) = true →
      (updates.map Prod.fst).all (· ∈ modified) = true →
      (∀ inv ∈ invariants, Entailed facts inv) →
      AcceptedBlock package summaries retEnsures
        (guard :: (invariants ++ facts.map (filterAvoidsMany modified)))
        body outBody →
      (∀ bodyOut, outBody = some bodyOut →
        ∀ inv ∈ invariants, Entailed bodyOut (substituteProp (updatesSubst updates) inv)) →
      AcceptedBlock package summaries retEnsures
        (.not guard :: (invariants ++ facts.map (filterAvoidsMany modified))) next out →
      AcceptedBlock package summaries retEnsures facts
        (.whileUnmeasured guard modified invariants body updates next) out
  | forRange {idx : Nat} {lo hi : LawExpr} {modified : List Nat}
      {invariants : List LawProp} {body : Flow} {updates : List (Nat × LawExpr)}
      {next : Flow} {outBody : Option (List LawProp)} :
      idx ∉ modified →
      body.assignedVars.all (· ∈ modified) = true →
      (updates.map Prod.fst).all (· ∈ modified) = true →
      (idx :: modified).all (fun v => LawExpr.avoids v lo) = true →
      (idx :: modified).all (fun v => LawExpr.avoids v hi) = true →
      Entailed facts (.le lo hi) →
      (∀ inv ∈ invariants, Entailed facts (substituteProp (updatesSubst [(idx, lo)]) inv)) →
      AcceptedBlock package summaries retEnsures
        (.lt (.var idx) hi :: .le lo (.var idx) :: (invariants ++ facts.map (filterAvoidsMany (idx :: modified))))
        body outBody →
      (∀ bodyOut, outBody = some bodyOut →
        ∀ inv ∈ invariants, Entailed bodyOut (substituteProp (updatesSubst ((idx, .add (.var idx) (.const 1)) :: updates)) inv)) →
      AcceptedBlock package summaries retEnsures
        (.eq (.var idx) hi :: (invariants ++ facts.map (filterAvoidsMany (idx :: modified)))) next out →
      AcceptedBlock package summaries retEnsures facts
        (.forRange idx lo hi modified invariants body updates next) out

abbrev Accepted (package : CheckedSnapshot) (facts : List LawProp) (flow : Flow) :=
  AcceptedBlock package [] (fun _ => []) facts flow none

private def formatWitness (locals : List Parameter) (values : List Nat) : String :=
  let pairs := (locals.zip values).map fun (p, v) => s!"{p.name} = {v}"
  String.intercalate ", " pairs

private def formatCounterexample (params : List Parameter) (allWidths : List Nat)
    (facts : List LawProp) (failedGoal : LawProp) (retExpr : Option LawExpr := none) : String :=
  let widths := if allWidths.isEmpty then params.map (·.width.bits) else allWidths
  match findReachableWitness widths (.not failedGoal :: facts) with
  | some vals =>
    let base := formatWitness params vals
    let withRet := match retExpr with
      | some e => if base.isEmpty then s!"result = {e.eval (witnessEnv vals)}"
                  else s!"{base}, result = {e.eval (witnessEnv vals)}"
      | none => base
    if withRet.isEmpty then "" else s!" (counterexample: {withRet})"
  | none => ""

private def findSummary (name : String) :
    (summaries : List CalleeSummary) → Option { s : CalleeSummary // s ∈ summaries ∧ s.name = name }
  | [] => none
  | s :: rest =>
    if h : s.name = name then some ⟨s, List.mem_cons_self .., h⟩
    else (findSummary name rest).map fun ⟨s', hMem, hEq⟩ => ⟨s', List.mem_cons_of_mem _ hMem, hEq⟩

private def proveSite (proofs : List { g : LawGoal // g.Valid }) (facts : List LawProp) :
    (goals : List LawProp) → Option { s : CheckedSite facts // s.conclusions = goals }
  | [] => some ⟨⟨[], by simp⟩, rfl⟩
  | goal :: rest => do
    let ⟨site, same⟩ ← proveSite proofs facts rest
    let obligation : LawGoal := ⟨"", facts, goal⟩
    let ⟨valid⟩ ← if h : provePoint facts goal = true then
        some (PLift.up (show obligation.Valid from fun env ctx => provePoint_sound facts goal env h ctx))
      else obligation.discharge proofs
    return ⟨⟨goal :: rest, fun env ctx g member => by
      rcases List.mem_cons.mp member with rfl | mem
      · exact valid env ctx
      · exact site.sound env ctx g (same.symm ▸ mem)⟩, rfl⟩

def Flow.checkBlockWithEvidence (package : CheckedSnapshot) (proofs : List { g : LawGoal // g.Valid }) (summaries : List CalleeSummary)
    (retEnsures : LawExpr → List LawProp) (facts : List LawProp)
    (diagParams : List Parameter := []) (diagWidths : List Nat := []) :
    (flow : Flow) → Except String (Σ out, AcceptedBlock package summaries retEnsures facts flow out)
  | .ret value =>
    if hRet : (retEnsures value).all (fun p => proveWith proofs facts p) = true then
      .ok ⟨none, .ret (fun p hp => proveWith_sound (List.all_eq_true.mp hRet p hp))⟩
    else
      let ce := match (retEnsures value).find? (fun p => !proveWith proofs facts p) with
        | some p => formatCounterexample diagParams diagWidths facts p (some value)
        | none => ""
      .error s!"unproved function postcondition{ce}"
  | .cont => .ok ⟨some facts, .cont⟩
  | .unreachable locals =>
    if hPrv : proveWith proofs facts .ff = true then .ok ⟨none, .unreachable (proveWith_sound hPrv)⟩
    else
      match findReachableWitness (locals.map (·.width.bits)) facts with
      | some vals =>
        .error s!"unreachable branch is reachable (counterexample: {formatWitness locals vals})"
      | none => .error "unproved unreachable branch"
  | .bind id value next => do
    let ⟨out, evidence⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures
      (bindingFacts id value ++ facts.map (filterAvoids id)) diagParams diagWidths
    return ⟨out, .bind evidence⟩
  | .castWidth id src dst value next => do
    if src.isFloat || dst.isFloat || src.isSigned || dst.isSigned then
      throw "[UNSUPPORTED] scalar flow requires unsigned integer casts"
    if dst.bits < src.bits && !proveWith proofs facts (.lt value (.const (2 ^ dst.bits))) then
      throw s!"[UNPROVED] narrowing cast may exceed u{dst.bits}"
    let ⟨out, evidence⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures
      (castBindingFacts id src dst value facts ++ facts.map (filterAvoids id)) diagParams diagWidths
    return ⟨out, .castWidth evidence⟩
  | .floatBin id kind op lhs rhs next => do
    let ⟨out, evidence⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures
      (.lt (.var id) (.const (2 ^ (Width.float kind).bits)) :: facts.map (filterAvoids id)) diagParams diagWidths
    return ⟨out, .floatBin evidence⟩
  | .callBind id callee args next =>
    match findSummary callee summaries with
    | none => .error s!"unknown verified callee '{callee}'"
    | some ⟨summary, hMem, hName⟩ =>
      if hArity : args.length = summary.arity then
        if hFresh : args.all (LawExpr.avoids id) = true then
          if hPre : summary.preconditions.all (fun p => proveWith proofs facts (substituteCallPre args p)) = true then do
            let nextFacts := .lt (.var id) (.const (2 ^ summary.resultWidth.bits)) ::
              summary.postconditions.map (substituteCallPost args id) ++ facts.map (filterAvoids id)
            let ⟨out, evidence⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures nextFacts diagParams diagWidths
            return ⟨out, .callBind summary hMem hName hArity hFresh
              (fun p hp => proveWith_sound (List.all_eq_true.mp hPre p hp)) evidence⟩
          else
            let ce := match summary.preconditions.find? (fun p => !proveWith proofs facts (substituteCallPre args p)) with
              | some p => formatCounterexample diagParams diagWidths facts (substituteCallPre args p)
              | none => ""
            .error s!"unproved precondition for call to '{callee}'{ce}"
        else .error "call result slot is not fresh"
      else .error s!"argument count mismatch in call to '{callee}'"
  | .branch guard yes no => do
    let ⟨_, yesEv⟩ ← yes.checkBlockWithEvidence package proofs summaries retEnsures (guard :: facts) diagParams diagWidths
    let ⟨_, noEv⟩ ← no.checkBlockWithEvidence package proofs summaries retEnsures (.not guard :: facts) diagParams diagWidths
    return ⟨_, .branch yesEv noEv⟩
  | .ifJoin guard yes no next => do
    let ⟨outYes, yesEv⟩ ← yes.checkBlockWithEvidence package proofs summaries retEnsures (guard :: facts) diagParams diagWidths
    let ⟨outNo, noEv⟩ ← no.checkBlockWithEvidence package proofs summaries retEnsures (.not guard :: facts) diagParams diagWidths
    match hJoin : joinFacts outYes outNo with
    | none => return ⟨none, .ifJoin_none yesEv noEv hJoin⟩
    | some joined =>
      let ⟨out, nextEv⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures joined diagParams diagWidths
      return ⟨out, .ifJoin_some yesEv noEv hJoin nextEv⟩
  | .obligations goals next =>
    match proveSite proofs facts goals with
    | none =>
      let message := "unproved proof obligation"
      let ce := match goals.find? (fun g => !proveWith proofs facts g) with
        | some g => formatCounterexample diagParams diagWidths facts g
        | none => ""
      .error s!"{message}{ce}"
    | some ⟨site, evidence⟩ => do
      let ⟨out, nextEv⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures (site.conclusions ++ facts) diagParams diagWidths
      return ⟨out, .obligations site evidence nextEv⟩
  | .assertion locals clauses next =>
    match evidence : inlineGoals locals (clauses.length + 1) [] clauses with
    | .error message => .error message
    | .ok (_, false) => .error "expected an inline law conclusion"
    | .ok (goals, true) => do
      let some ⟨site, same⟩ := proveSite proofs facts goals | throw "unproved inline law"
      let ⟨out, nextEv⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures (site.conclusions ++ facts) diagParams diagWidths
      return ⟨out, .assertion site (same.symm ▸ evidence) nextEv⟩
  | .application caller qualifier name arguments next =>
    match evidence : checkNamed package caller qualifier name arguments facts with
    | .error message => .error message
    | .ok site => do
      let ⟨out, nextEv⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures (site.conclusions ++ facts) diagParams diagWidths
      return ⟨out, .application site evidence nextEv⟩
  | .whileLoop guard modified invariants measure body updates next =>
    if hSub : body.assignedVars.all (· ∈ modified) = true then
      if hUpd : (updates.map Prod.fst).all (· ∈ modified) = true then
        if hMeas : body.assignedVars.all (fun v => LawExpr.avoids v measure) = true then
          if hEntry : invariants.all (fun inv => proveWith proofs facts inv) = true then do
            let loopFacts := invariants ++ facts.map (filterAvoidsMany modified)
            let bodyFacts := guard :: loopFacts
            let ⟨outBody, bodyEv⟩ ← body.checkBlockWithEvidence package proofs summaries retEnsures bodyFacts diagParams diagWidths
            match hOut : outBody with
            | none =>
              let ⟨out, nextEv⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures (.not guard :: loopFacts) diagParams diagWidths
              return ⟨out, .whileLoop hSub hUpd hMeas (fun inv h => proveWith_sound (List.all_eq_true.mp hEntry inv h))
                (hOut ▸ bodyEv) (fun _ h => by cases h) nextEv⟩
            | some bodyOut =>
              if hInv : invariants.all (fun inv => proveWith proofs bodyOut (substituteProp (updatesSubst updates) inv)) = true then
                if hDec : proveWith proofs bodyOut (.lt (substituteExpr (updatesSubst updates) measure) measure) = true then do
                  let ⟨out, nextEv⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures (.not guard :: loopFacts) diagParams diagWidths
                  return ⟨out, .whileLoop hSub hUpd hMeas (fun inv h => proveWith_sound (List.all_eq_true.mp hEntry inv h))
                    (hOut ▸ bodyEv)
                    (fun b h => by cases h; exact ⟨fun inv hi => proveWith_sound (List.all_eq_true.mp hInv inv hi), proveWith_sound hDec⟩) nextEv⟩
                else .error ("unproved while loop measure decrease" ++ formatCounterexample diagParams diagWidths bodyOut (.lt (substituteExpr (updatesSubst updates) measure) measure))
              else
                let failed := invariants.find? (fun inv => !proveWith proofs bodyOut (substituteProp (updatesSubst updates) inv)) |>.getD .tt
                .error ("unproved while loop invariant preservation" ++ formatCounterexample diagParams diagWidths bodyOut (substituteProp (updatesSubst updates) failed))
          else
            let failed := invariants.find? (fun inv => !proveWith proofs facts inv) |>.getD .tt
            .error ("unproved while loop invariant at entry" ++ formatCounterexample diagParams diagWidths facts failed)
        else .error "while loop body assigns variable appearing in measure"
      else .error "while loop updates target outside modified set"
    else .error "while loop body assigns variable outside modified set"
  | .whileUnmeasured guard modified invariants body updates next =>
    if hSub : body.assignedVars.all (· ∈ modified) = true then
      if hUpd : (updates.map Prod.fst).all (· ∈ modified) = true then
        if hEntry : invariants.all (fun inv => proveWith proofs facts inv) = true then do
          let loopFacts := invariants ++ facts.map (filterAvoidsMany modified)
          let bodyFacts := guard :: loopFacts
          let ⟨outBody, bodyEv⟩ ← body.checkBlockWithEvidence package proofs summaries retEnsures bodyFacts diagParams diagWidths
          match hOut : outBody with
          | none =>
            let ⟨out, nextEv⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures (.not guard :: loopFacts) diagParams diagWidths
            return ⟨out, .whileUnmeasured hSub hUpd (fun inv h => proveWith_sound (List.all_eq_true.mp hEntry inv h))
              (hOut ▸ bodyEv) (fun _ h => by cases h) nextEv⟩
          | some bodyOut =>
            if hInv : invariants.all (fun inv => proveWith proofs bodyOut (substituteProp (updatesSubst updates) inv)) = true then do
              let ⟨out, nextEv⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures (.not guard :: loopFacts) diagParams diagWidths
              return ⟨out, .whileUnmeasured hSub hUpd (fun inv h => proveWith_sound (List.all_eq_true.mp hEntry inv h))
                (hOut ▸ bodyEv)
                (fun b h => by cases h; exact fun inv hi => proveWith_sound (List.all_eq_true.mp hInv inv hi)) nextEv⟩
            else
              let failed := invariants.find? (fun inv => !proveWith proofs bodyOut (substituteProp (updatesSubst updates) inv)) |>.getD .tt
              .error ("unproved while loop invariant preservation" ++ formatCounterexample diagParams diagWidths bodyOut (substituteProp (updatesSubst updates) failed))
        else
          let failed := invariants.find? (fun inv => !proveWith proofs facts inv) |>.getD .tt
          .error ("unproved while loop invariant at entry" ++ formatCounterexample diagParams diagWidths facts failed)
      else .error "while loop updates target outside modified set"
    else .error "while loop body assigns variable outside modified set"
  | .forRange idx lo hi modified invariants body updates next =>
    if hIdx : idx ∉ modified then
      if hSub : body.assignedVars.all (· ∈ modified) = true then
        if hUpd : (updates.map Prod.fst).all (· ∈ modified) = true then
          if hLo : (idx :: modified).all (fun v => LawExpr.avoids v lo) = true then
            if hHi : (idx :: modified).all (fun v => LawExpr.avoids v hi) = true then
              if hBound : proveWith proofs facts (.le lo hi) = true then
                if hEntry : invariants.all (fun inv => proveWith proofs facts (substituteProp (updatesSubst [(idx, lo)]) inv)) = true then do
                  let loopFacts := invariants ++ facts.map (filterAvoidsMany (idx :: modified))
                  let bodyFacts := .lt (.var idx) hi :: .le lo (.var idx) :: loopFacts
                  let ⟨outBody, bodyEv⟩ ← body.checkBlockWithEvidence package proofs summaries retEnsures bodyFacts diagParams diagWidths
                  match hOut : outBody with
                  | none =>
                    let ⟨out, nextEv⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures (.eq (.var idx) hi :: loopFacts) diagParams diagWidths
                    return ⟨out, .forRange hIdx hSub hUpd hLo hHi (proveWith_sound hBound) (fun inv h => proveWith_sound (List.all_eq_true.mp hEntry inv h))
                      (hOut ▸ bodyEv) (fun _ h => by cases h) nextEv⟩
                  | some bodyOut =>
                    let stepSubst := updatesSubst ((idx, .add (.var idx) (.const 1)) :: updates)
                    if hStep : invariants.all (fun inv => proveWith proofs bodyOut (substituteProp stepSubst inv)) = true then do
                      let ⟨out, nextEv⟩ ← next.checkBlockWithEvidence package proofs summaries retEnsures (.eq (.var idx) hi :: loopFacts) diagParams diagWidths
                      return ⟨out, .forRange hIdx hSub hUpd hLo hHi (proveWith_sound hBound) (fun inv h => proveWith_sound (List.all_eq_true.mp hEntry inv h))
                        (hOut ▸ bodyEv)
                        (fun b h => by cases h; exact fun inv hi => proveWith_sound (List.all_eq_true.mp hStep inv hi)) nextEv⟩
                    else
                      let failed := invariants.find? (fun inv => !proveWith proofs bodyOut (substituteProp stepSubst inv)) |>.getD .tt
                      .error ("unproved for loop invariant preservation" ++ formatCounterexample diagParams diagWidths bodyOut (substituteProp stepSubst failed))
                else
                  let failed := invariants.find? (fun inv => !proveWith proofs facts (substituteProp (updatesSubst [(idx, lo)]) inv)) |>.getD .tt
                  .error ("unproved for loop invariant at entry" ++ formatCounterexample diagParams diagWidths facts (substituteProp (updatesSubst [(idx, lo)]) failed))
              else .error ("unproved for loop range lower <= upper" ++ formatCounterexample diagParams diagWidths facts (.le lo hi))
            else .error "for loop upper bound depends on modified variable"
          else .error "for loop lower bound depends on modified variable"
        else .error "for loop updates target outside modified set"
      else .error "for loop body assigns variable outside modified set"
    else .error "for loop index cannot be in modified set"

def Flow.checkBlockWith (package : CheckedSnapshot) (summaries : List CalleeSummary)
    (retEnsures : LawExpr → List LawProp) (facts : List LawProp)
    (diagParams : List Parameter := []) (diagWidths : List Nat := []) (flow : Flow) :=
  flow.checkBlockWithEvidence package [] summaries retEnsures facts diagParams diagWidths

def Flow.checkBlock (package : CheckedSnapshot) (facts : List LawProp) (flow : Flow) :
    Except String (Σ out, AcceptedBlock package [] (fun _ => []) facts flow out) :=
  flow.checkBlockWith package [] (fun _ => []) facts

def Flow.check (package : CheckedSnapshot) (facts : List LawProp) (flow : Flow) :
    Except String (Accepted package facts flow) := do
  match ← flow.checkBlock package facts with
  | ⟨none, evidence⟩ => return evidence
  | ⟨some _, _⟩ => throw "control flow reaches end of function without returning a value"

theorem FactsHold.cons {facts : List LawProp} {env : Env} {p : LawProp}
    (valid : FactsHold facts env) (holds : p.Holds env) : FactsHold (p :: facts) env := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | member
  · exact holds
  · exact valid q member

theorem FactsHold.bind {facts : List LawProp} {env : Env} (valid : FactsHold facts env)
    (id : Nat) (value : LawExpr) :
    FactsHold (bindingFacts id value ++ facts.map (filterAvoids id))
      (update env id (value.eval env)) := by
  intro p hp
  rcases List.mem_append.mp hp with fresh | retained
  · exact bindingFacts_sound env id value p fresh
  · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp retained
    exact filterAvoids_sound id old env (value.eval env) (valid old hOld)

theorem FactsHold.castWidth {facts : List LawProp} {env : Env} (valid : FactsHold facts env)
    (id : Nat) (src dst : Width) (value : LawExpr) :
    FactsHold (castBindingFacts id src dst value facts ++ facts.map (filterAvoids id))
      (update env id ((value.eval env) % 2 ^ dst.bits)) := by
  intro p hp
  rcases List.mem_append.mp hp with fresh | retained
  · unfold castBindingFacts at fresh
    split at fresh
    · split at fresh
      · next hPrv =>
        have hLt : value.eval env < 2 ^ dst.bits := by
          simpa [LawProp.Holds, LawExpr.eval] using provePoint_sound facts _ env hPrv valid
        have hMod : (value.eval env) % 2 ^ dst.bits = value.eval env := Nat.mod_eq_of_lt hLt
        rw [hMod]
        exact bindingFacts_sound env id value p fresh
      · exact bindingFacts_sound env id (.wrap dst.bits value) p fresh
    · simp only [List.mem_singleton] at fresh
      subst fresh
      simp only [LawProp.Holds, LawExpr.eval, update, ↓reduceIte]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp retained
    exact filterAvoids_sound id old env _ (valid old hOld)

theorem FactsHold.floatBin {facts : List LawProp} {env : Env} (valid : FactsHold facts env)
    (id : Nat) (kind : Aethel.StrictFloat.Kind) (op : Aethel.StrictFloat.BinOp)
    (lhs rhs : LawExpr) :
    FactsHold (.lt (.var id) (.const (2 ^ (Width.float kind).bits)) :: facts.map (filterAvoids id))
      (update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env))) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | retained
  · simp only [LawProp.Holds, LawExpr.eval, update, ↓reduceIte]
    exact floatBinValue_lt kind op _ _
  · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp retained
    exact filterAvoids_sound id old env _ (valid old hOld)

theorem CheckedSite.extend {facts : List LawProp} (site : CheckedSite facts)
    (env : Env) (valid : FactsHold facts env) : FactsHold (site.conclusions ++ facts) env := by
  intro p hp
  rcases List.mem_append.mp hp with new | old
  · exact site.sound env valid p new
  · exact valid p old

/-- Interpret the annotation trace over the branch selected by execution.
    The proposition includes each site's conclusions when execution visits it,
    and `False` if an unreachable branch is ever entered. -/
def AcceptedBlock.TraceSafeWith {package : CheckedSnapshot} {summaries : List CalleeSummary}
    {retEnsures : LawExpr → List LawProp}
    {facts : List LawProp} {flow : Flow} {out : Option (List LawProp)}
    (fnEnv : FnEnv) (env : Env) :
    AcceptedBlock package summaries retEnsures facts flow out → Prop
  | .ret _ | .cont => True
  | .unreachable _ => False
  | .bind (id := id) (value := value) next =>
    next.TraceSafeWith fnEnv (update env id (value.eval env))
  | .castWidth (id := id) (dst := dst) (value := value) next =>
    next.TraceSafeWith fnEnv (update env id ((value.eval env) % 2 ^ dst.bits))
  | .floatBin (id := id) (kind := kind) (op := op) (lhs := lhs) (rhs := rhs) next =>
    next.TraceSafeWith fnEnv (update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env)))
  | .callBind (id := id) (callee := callee) (args := args) _ _ _ _ _ _ next =>
    next.TraceSafeWith fnEnv (update env id (fnEnv callee (args.map (·.eval env))))
  | .branch (guard := guard) yes no =>
    (guard.Holds env → yes.TraceSafeWith fnEnv env) ∧ (¬ guard.Holds env → no.TraceSafeWith fnEnv env)
  | .ifJoin_none (guard := guard) yes no _ =>
    (guard.Holds env → yes.TraceSafeWith fnEnv env) ∧ (¬ guard.Holds env → no.TraceSafeWith fnEnv env)
  | .ifJoin_some (guard := guard) (yes := yesFlow) (no := noFlow) yes no _ next =>
    (guard.Holds env → yes.TraceSafeWith fnEnv env ∧
      (∀ env', yesFlow.runAuxWith fnEnv env = .cont env' → next.TraceSafeWith fnEnv env')) ∧
    (¬ guard.Holds env → no.TraceSafeWith fnEnv env ∧
      (∀ env', noFlow.runAuxWith fnEnv env = .cont env' → next.TraceSafeWith fnEnv env'))
  | .obligations site _ next | .assertion site _ next | .application site _ next =>
    FactsHold site.conclusions env ∧ next.TraceSafeWith fnEnv env
  | .whileLoop (guard := guard) (measure := measure) (body := bodyFlow) (updates := updates) _ _ _ _ _ _ next =>
    ∀ env', runWhileAux guard (bodyFlow.runAuxWith fnEnv) updates (measure.eval env + 1) env = .cont env' →
      next.TraceSafeWith fnEnv env'
  | .whileUnmeasured _ _ _ _ _ _ => True
  | .forRange (idx := idx) (lo := lo) (hi := hi) (body := bodyFlow) (updates := updates) _ _ _ _ _ _ _ _ _ next =>
    ∀ env', runForAux idx (bodyFlow.runAuxWith fnEnv) updates (hi.eval env - lo.eval env) (update env idx (lo.eval env)) = .cont env' →
      next.TraceSafeWith fnEnv env'

abbrev AcceptedBlock.TraceSafe {package : CheckedSnapshot} {summaries : List CalleeSummary}
    {retEnsures : LawExpr → List LawProp}
    {facts : List LawProp} {flow : Flow} {out : Option (List LawProp)}
    (env : Env) (accepted : AcceptedBlock package summaries retEnsures facts flow out) : Prop :=
  accepted.TraceSafeWith (fun _ _ => 0) env

private theorem joinFacts_some_left {a b : Option (List LawProp)} {ys : List LawProp}
    (h : a = some ys) : ∃ j, joinFacts a b = some j := by
  subst h; cases b <;> simp [joinFacts]

private theorem joinFacts_some_right {a b : Option (List LawProp)} {ns : List LawProp}
    (h : b = some ns) : ∃ j, joinFacts a b = some j := by
  subst h; cases a <;> simp [joinFacts]

private theorem joinFacts_not_none_left {a b : Option (List LawProp)} {ys : List LawProp}
    (h : a = some ys) (hJ : joinFacts a b = none) : False := by
  subst h; cases b <;> simp [joinFacts] at hJ

private theorem joinFacts_not_none_right {a b : Option (List LawProp)} {ns : List LawProp}
    (h : b = some ns) (hJ : joinFacts a b = none) : False := by
  subst h; cases a <;> simp [joinFacts] at hJ

private theorem factsHold_filterAvoidsMany_entry {facts : List LawProp} {modified : List Nat}
    {env env' : Env} (hValid : FactsHold facts env)
    (hPres : ∀ i, i ∉ modified → env' i = env i) :
    FactsHold (facts.map (filterAvoidsMany modified)) env' := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  exact filterAvoidsMany_sound modified q env env' hPres (hValid q hq)

private theorem filterAvoids_avoids (id : Nat) (p : LawProp) :
    LawProp.avoids id (filterAvoids id p) = true := by
  induction p with
  | and a b iha ihb => simp [filterAvoids, LawProp.avoids, iha, ihb]
  | or a b iha ihb => simp [filterAvoids, LawProp.avoids, iha, ihb]
  | tt => rfl
  | ff | eq _ _ | ne _ _ | le _ _ | lt _ _ | not _ | imp _ _ =>
    dsimp [filterAvoids]; split <;> simp_all [LawProp.avoids]

private theorem filterAvoids_preserves_avoids (id j : Nat) (p : LawProp)
    (h : LawProp.avoids j p = true) : LawProp.avoids j (filterAvoids id p) = true := by
  induction p with
  | and a b iha ihb =>
    simp only [LawProp.avoids, Bool.and_eq_true] at h
    simp [filterAvoids, LawProp.avoids, iha h.1, ihb h.2]
  | or a b iha ihb =>
    simp only [LawProp.avoids, Bool.and_eq_true] at h
    simp [filterAvoids, LawProp.avoids, iha h.1, ihb h.2]
  | tt => rfl
  | ff | eq _ _ | ne _ _ | le _ _ | lt _ _ | not _ | imp _ _ =>
    dsimp [filterAvoids]; split <;> simp_all [LawProp.avoids]

private theorem filterAvoidsMany_avoids (ids : List Nat) (p : LawProp) :
    ∀ i ∈ ids, LawProp.avoids i (filterAvoidsMany ids p) = true := by
  induction ids with
  | nil => intro i hi; cases hi
  | cons id rest ih =>
    intro i hi
    dsimp [filterAvoidsMany]
    rcases List.mem_cons.mp hi with rfl | hMem
    · exact filterAvoids_avoids i _
    · exact filterAvoids_preserves_avoids id i _ (ih i hMem)

private theorem LawProp.holds_congr_of_avoids (p : LawProp) (env env' : Env)
    (h : ∀ v, LawProp.avoids v p = false → env' v = env v) : p.Holds env ↔ p.Holds env' := by
  induction p with
  | tt | ff => simp [LawProp.Holds]
  | eq a b | ne a b | le a b | lt a b =>
    simp only [LawProp.Holds]
    rw [LawExpr.eval_congr_of_avoids a env env' (fun v hv => h v (by simp [LawProp.avoids, hv])),
        LawExpr.eval_congr_of_avoids b env env' (fun v hv => h v (by simp [LawProp.avoids, hv]))]
  | not a iha =>
    simp only [LawProp.Holds]
    rw [iha (fun v hv => h v (by simp [LawProp.avoids, hv]))]
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    simp only [LawProp.Holds]
    rw [iha (fun v hv => h v (by simp [LawProp.avoids, hv])),
        ihb (fun v hv => h v (by simp [LawProp.avoids, hv]))]

private theorem filterAvoidsMany_preserves (ids : List Nat) (p : LawProp) (env env' : Env)
    (hPres : ∀ i, i ∉ ids → env' i = env i) :
    (filterAvoidsMany ids p).Holds env → (filterAvoidsMany ids p).Holds env' := by
  intro hH
  refine (LawProp.holds_congr_of_avoids (filterAvoidsMany ids p) env env' (fun v hv => ?_)).mp hH
  apply hPres v
  intro hMem
  have := filterAvoidsMany_avoids ids p v hMem
  rw [this] at hv; cases hv

private theorem factsHold_filterAvoidsMany {facts : List LawProp} {modified : List Nat}
    {env env' : Env} (hValid : FactsHold (facts.map (filterAvoidsMany modified)) env)
    (hPres : ∀ i, i ∉ modified → env' i = env i) :
    FactsHold (facts.map (filterAvoidsMany modified)) env' := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  exact filterAvoidsMany_preserves modified q env env' hPres (hValid _ (List.mem_map_of_mem hq))

private theorem whileLoop_cont_sound {fnEnv : FnEnv} {guard : LawProp} {modified : List Nat}
    {invariants : List LawProp} {measure : LawExpr} {body : Flow} {updates : List (Nat × LawExpr)}
    {facts : List LawProp} {outBody : Option (List LawProp)}
    (hSub : body.assignedVars.all (· ∈ modified) = true)
    (hUpd : (updates.map Prod.fst).all (· ∈ modified) = true)
    (hMeas : body.assignedVars.all (fun v => LawExpr.avoids v measure) = true)
    (hBody : ∀ env,
      FactsHold (guard :: (invariants ++ facts.map (filterAvoidsMany modified))) env →
      ∀ env', body.runAuxWith fnEnv env = .cont env' →
        ∃ outFacts, outBody = some outFacts ∧ FactsHold outFacts env')
    (hPres : ∀ bodyOut, outBody = some bodyOut →
      (∀ inv ∈ invariants, Entailed bodyOut (substituteProp (updatesSubst updates) inv)) ∧
      Entailed bodyOut (.lt (substituteExpr (updatesSubst updates) measure) measure))
    (fuel : Nat) (env : Env)
    (hFuel : measure.eval env + 1 ≤ fuel)
    (hInv : ∀ inv ∈ invariants, inv.Holds env)
    (hFrame : FactsHold (facts.map (filterAvoidsMany modified)) env) :
    ∀ env', runWhileAux guard (body.runAuxWith fnEnv) updates fuel env = .cont env' →
      FactsHold (.not guard :: (invariants ++ facts.map (filterAvoidsMany modified))) env' := by
  induction fuel generalizing env with
  | zero => omega
  | succ f ih =>
    intro env' hRun
    simp only [runWhileAux] at hRun
    by_cases hG : guard.evalBool env = true
    · simp only [hG, ↓reduceIte] at hRun
      have hGuard : guard.Holds env := (LawProp.evalBool_eq_true_iff env _).mp hG
      have hBodyValid : FactsHold (guard :: (invariants ++ facts.map (filterAvoidsMany modified))) env := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hTail
        · exact hGuard
        · rcases List.mem_append.mp hTail with hI | hF
          · exact hInv p hI
          · exact hFrame p hF
      cases hB : body.runAuxWith fnEnv env with
      | ret v => rw [hB] at hRun; cases hRun
      | cont env1 =>
        rw [hB] at hRun
        obtain ⟨bodyOut, hOut, hValid1⟩ := hBody env hBodyValid env1 hB
        obtain ⟨hInvPres, hDec⟩ := hPres bodyOut hOut
        have hInvNext : ∀ inv ∈ invariants, inv.Holds (applyUpdates updates env1) := by
          intro inv hMem
          exact (substituteProp_holds (updatesSubst updates) env1 inv).mp
            (entailed_sound bodyOut _ env1 (hInvPres inv hMem) hValid1)
        have hFrameNext : FactsHold (facts.map (filterAvoidsMany modified)) (applyUpdates updates env1) := by
          apply factsHold_filterAvoidsMany hFrame
          intro i hi
          have hNotUpd : i ∉ updates.map Prod.fst := fun hMem =>
            hi (of_decide_eq_true (List.all_eq_true.mp hUpd i hMem))
          have hNotBody : i ∉ body.assignedVars := fun hMem =>
            hi (of_decide_eq_true (List.all_eq_true.mp hSub i hMem))
          rw [applyUpdates_eq_of_not_mem updates env1 i hNotUpd]
          exact Flow.runAuxWith_preserves_unassigned body fnEnv env env1 hB i hNotBody
        have hMeasLt : measure.eval (applyUpdates updates env1) < measure.eval env1 := by
          have := entailed_sound bodyOut _ env1 hDec hValid1
          simpa [LawProp.Holds, LawExpr.eval, applyUpdates, substituteExpr_eval] using this
        have hMeasEq : measure.eval env1 = measure.eval env := by
          apply LawExpr.eval_congr_of_avoids
          intro v hv
          apply Flow.runAuxWith_preserves_unassigned body fnEnv env env1 hB v
          intro hMem
          have := List.all_eq_true.mp hMeas v hMem
          rw [this] at hv; cases hv
        have hFuelNext : measure.eval (applyUpdates updates env1) + 1 ≤ f := by omega
        exact ih (applyUpdates updates env1) hFuelNext hInvNext hFrameNext env' hRun
    · have hFalse : guard.evalBool env = false := Bool.eq_false_iff.mpr hG
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte] at hRun
      cases hRun
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hTail
      · exact (LawProp.evalBool_eq_false_iff env _).mp hFalse
      · rcases List.mem_append.mp hTail with hI | hF
        · exact hInv p hI
        · exact hFrame p hF

private theorem forRange_cont_sound {fnEnv : FnEnv} {idx : Nat} {lo hi : LawExpr} {modified : List Nat}
    {invariants : List LawProp} {body : Flow} {updates : List (Nat × LawExpr)}
    {facts : List LawProp} {outBody : Option (List LawProp)}
    (hIdx : idx ∉ modified)
    (hSub : body.assignedVars.all (· ∈ modified) = true)
    (hUpd : (updates.map Prod.fst).all (· ∈ modified) = true)
    (hLo : (idx :: modified).all (fun v => LawExpr.avoids v lo) = true)
    (hHi : (idx :: modified).all (fun v => LawExpr.avoids v hi) = true)
    (hBody : ∀ env,
      FactsHold (.lt (.var idx) hi :: .le lo (.var idx) :: (invariants ++ facts.map (filterAvoidsMany (idx :: modified)))) env →
      ∀ env', body.runAuxWith fnEnv env = .cont env' →
        ∃ outFacts, outBody = some outFacts ∧ FactsHold outFacts env')
    (hPres : ∀ bodyOut, outBody = some bodyOut →
      ∀ inv ∈ invariants, Entailed bodyOut (substituteProp (updatesSubst ((idx, .add (.var idx) (.const 1)) :: updates)) inv))
    (steps : Nat) (env : Env)
    (hEnd : env idx + steps = hi.eval env)
    (hGe : lo.eval env ≤ env idx)
    (hInv : ∀ inv ∈ invariants, inv.Holds env)
    (hFrame : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) env) :
    ∀ env', runForAux idx (body.runAuxWith fnEnv) updates steps env = .cont env' →
      FactsHold (.eq (.var idx) hi :: (invariants ++ facts.map (filterAvoidsMany (idx :: modified)))) env' := by
  induction steps generalizing env with
  | zero =>
    intro env' hRun
    cases hRun
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hTail
    · dsimp [LawProp.Holds, LawExpr.eval]; omega
    · rcases List.mem_append.mp hTail with hI | hF
      · exact hInv p hI
      · exact hFrame p hF
  | succ s ih =>
    intro env' hRun
    simp only [runForAux] at hRun
    have hBodyValid : FactsHold (.lt (.var idx) hi :: .le lo (.var idx) ::
        (invariants ++ facts.map (filterAvoidsMany (idx :: modified)))) env := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hTail
      · dsimp [LawProp.Holds, LawExpr.eval]; omega
      · rcases List.mem_cons.mp hTail with rfl | hTail2
        · exact hGe
        · rcases List.mem_append.mp hTail2 with hI | hF
          · exact hInv p hI
          · exact hFrame p hF
    cases hB : body.runAuxWith fnEnv env with
    | ret v => rw [hB] at hRun; cases hRun
    | cont env1 =>
      rw [hB] at hRun
      obtain ⟨bodyOut, hOut, hValid1⟩ := hBody env hBodyValid env1 hB
      let stepSubst := updatesSubst ((idx, .add (.var idx) (.const 1)) :: updates)
      let nextEnv := applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env1
      have hInvNext : ∀ inv ∈ invariants, inv.Holds nextEnv := by
        intro inv hMem
        exact (substituteProp_holds stepSubst env1 inv).mp
          (entailed_sound bodyOut _ env1 (hPres bodyOut hOut inv hMem) hValid1)
      have hNotBodyIdx : idx ∉ body.assignedVars := fun hMem =>
        hIdx (of_decide_eq_true (List.all_eq_true.mp hSub idx hMem))
      have hAgree : ∀ i, i ∉ (idx :: modified) → nextEnv i = env i := by
        intro i hiMem
        simp only [List.mem_cons, not_or] at hiMem
        have hNotUpd : i ∉ ((idx, .add (.var idx) (.const 1)) :: updates).map Prod.fst := by
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨hiMem.1, fun hMem => hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hUpd i hMem))⟩
        have hNotBody : i ∉ body.assignedVars := fun hMem =>
          hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hSub i hMem))
        dsimp [nextEnv]
        rw [applyUpdates_eq_of_not_mem _ env1 i hNotUpd]
        exact Flow.runAuxWith_preserves_unassigned body fnEnv env env1 hB i hNotBody
      have hFrameNext : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) nextEnv :=
        factsHold_filterAvoidsMany hFrame hAgree
      have hIdxNext : nextEnv idx = env idx + 1 := by
        have hEnv1Idx : env1 idx = env idx := Flow.runAuxWith_preserves_unassigned body fnEnv env env1 hB idx hNotBodyIdx
        dsimp [nextEnv, applyUpdates, argumentsEnv, updatesSubst]
        simp [LawExpr.eval, hEnv1Idx]
      have hLoEq : lo.eval nextEnv = lo.eval env := by
        apply LawExpr.eval_congr_of_avoids
        intro v hv
        apply hAgree v
        intro hMem
        have := List.all_eq_true.mp hLo v hMem
        rw [this] at hv; cases hv
      have hHiEq : hi.eval nextEnv = hi.eval env := by
        apply LawExpr.eval_congr_of_avoids
        intro v hv
        apply hAgree v
        intro hMem
        have := List.all_eq_true.mp hHi v hMem
        rw [this] at hv; cases hv
      exact ih nextEnv (by omega) (by omega) hInvNext hFrameNext env' hRun

theorem AcceptedBlock.traceSafe_and_cont_with {package : CheckedSnapshot}
    {summaries : List CalleeSummary} {retEnsures : LawExpr → List LawProp}
    {fnEnv : FnEnv} (hFits : FnFits fnEnv summaries)
    {facts : List LawProp} {flow : Flow} {out : Option (List LawProp)}
    (accepted : AcceptedBlock package summaries retEnsures facts flow out) (env : Env)
    (valid : FactsHold facts env) :
    accepted.TraceSafeWith fnEnv env ∧
      (∀ env', flow.runAuxWith fnEnv env = .cont env' →
        ∃ outFacts, out = some outFacts ∧ FactsHold outFacts env') := by
  induction accepted generalizing env with
  | ret _ => exact ⟨trivial, fun _ h => by cases h⟩
  | cont => exact ⟨trivial, fun _ h => by cases h; exact ⟨_, rfl, valid⟩⟩
  | unreachable hPrv => exact False.elim (entailed_sound _ .ff env hPrv valid)
  | bind next ih => exact ih _ (valid.bind _ _)
  | castWidth next ih => exact ih _ (valid.castWidth _ _ _ _)
  | floatBin next ih => exact ih _ (valid.floatBin _ _ _ _ _)
  | @callBind _ facts args _ _ id summary hMem hName hArity hFresh hPre next ih =>
    have hArgLen : (args.map (·.eval env)).length = summary.arity := by simp [hArity]
    have hPreHolds : ∀ p ∈ summary.preconditions,
        p.Holds (fun i => (args.map (·.eval env))[i]?.getD 0) := fun p hp =>
      (substituteCallPre_holds args env p).mp (entailed_sound _ _ env (hPre p hp) valid)
    obtain ⟨hResLt, hPost⟩ := hFits summary hMem (args.map (·.eval env)) hArgLen hPreHolds
    have hNextValid : FactsHold
        (.lt (.var id) (.const (2 ^ summary.resultWidth.bits)) ::
          summary.postconditions.map (substituteCallPost args id) ++ facts.map (filterAvoids id))
        (update env id (fnEnv summary.name (args.map (·.eval env)))) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hTail
      · dsimp [LawProp.Holds, LawExpr.eval, update]; simpa using hResLt
      · rcases List.mem_append.mp hTail with hPosts | hRetained
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hPosts
          exact (substituteCallPost_holds args id _ env q hFresh).mpr (hPost q hq)
        · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hRetained
          exact filterAvoids_sound id old env _ (valid old hOld)
    simpa [AcceptedBlock.TraceSafeWith, Flow.runAuxWith, hName] using ih _ hNextValid
  | branch yes no ihYes ihNo =>
    have hY := fun h => ihYes env (valid.cons h)
    have hN := fun h => ihNo env (valid.cons h)
    refine ⟨⟨fun h => (hY h).1, fun h => (hN h).1⟩, fun env' hRun => ?_⟩
    dsimp [Flow.runAuxWith] at hRun
    split at hRun
    · next hBool =>
      have hG := (LawProp.evalBool_eq_true_iff env _).mp hBool
      obtain ⟨ys, hOutY, hValidY⟩ := (hY hG).2 env' hRun
      obtain ⟨joined, hJ⟩ := joinFacts_some_left hOutY
      exact ⟨joined, hJ, joinFacts_sound _ _ joined hJ env' (Or.inl ⟨ys, hOutY, hValidY⟩)⟩
    · next hBool =>
      have hNg := (LawProp.evalBool_eq_false_iff env _).mp (Bool.eq_false_iff.mpr hBool)
      obtain ⟨ns, hOutN, hValidN⟩ := (hN hNg).2 env' hRun
      obtain ⟨joined, hJ⟩ := joinFacts_some_right hOutN
      exact ⟨joined, hJ, joinFacts_sound _ _ joined hJ env' (Or.inr ⟨ns, hOutN, hValidN⟩)⟩
  | ifJoin_none yes no hJoin ihYes ihNo =>
    have hY := fun h => ihYes env (valid.cons h)
    have hN := fun h => ihNo env (valid.cons h)
    refine ⟨⟨fun h => (hY h).1, fun h => (hN h).1⟩, fun env' hRun => ?_⟩
    dsimp [Flow.runAuxWith] at hRun
    split at hRun
    · next envMid hArm =>
      split at hArm
      · next hBool =>
        have hG := (LawProp.evalBool_eq_true_iff env _).mp hBool
        obtain ⟨ys, hOutY, _⟩ := (hY hG).2 envMid hArm
        exact False.elim (joinFacts_not_none_left hOutY hJoin)
      · next hBool =>
        have hNg := (LawProp.evalBool_eq_false_iff env _).mp (Bool.eq_false_iff.mpr hBool)
        obtain ⟨ns, hOutN, _⟩ := (hN hNg).2 envMid hArm
        exact False.elim (joinFacts_not_none_right hOutN hJoin)
    · cases hRun
  | ifJoin_some yes no hJoin next ihYes ihNo ihNext =>
    have hY := fun h => ihYes env (valid.cons h)
    have hN := fun h => ihNo env (valid.cons h)
    refine ⟨⟨fun h => ⟨(hY h).1, fun env' hCont => ?_⟩, fun h => ⟨(hN h).1, fun env' hCont => ?_⟩⟩,
      fun env' hRun => ?_⟩
    · obtain ⟨ys, hOutY, hValidY⟩ := (hY h).2 env' hCont
      exact (ihNext env' (joinFacts_sound _ _ _ hJoin env' (Or.inl ⟨ys, hOutY, hValidY⟩))).1
    · obtain ⟨ns, hOutN, hValidN⟩ := (hN h).2 env' hCont
      exact (ihNext env' (joinFacts_sound _ _ _ hJoin env' (Or.inr ⟨ns, hOutN, hValidN⟩))).1
    · dsimp [Flow.runAuxWith] at hRun
      split at hRun
      · next envMid hArm =>
        split at hArm
        · next hBool =>
          have hG := (LawProp.evalBool_eq_true_iff env _).mp hBool
          obtain ⟨ys, hOutY, hValidY⟩ := (hY hG).2 envMid hArm
          exact (ihNext envMid (joinFacts_sound _ _ _ hJoin envMid (Or.inl ⟨ys, hOutY, hValidY⟩))).2 env' hRun
        · next hBool =>
          have hNg := (LawProp.evalBool_eq_false_iff env _).mp (Bool.eq_false_iff.mpr hBool)
          obtain ⟨ns, hOutN, hValidN⟩ := (hN hNg).2 envMid hArm
          exact (ihNext envMid (joinFacts_sound _ _ _ hJoin envMid (Or.inr ⟨ns, hOutN, hValidN⟩))).2 env' hRun
      · cases hRun
  | obligations site _ next ih | assertion site _ next ih | application site _ next ih =>
    have hNext := ih env (site.extend env valid)
    exact ⟨⟨site.sound env valid, hNext.1⟩, hNext.2⟩
  | @whileLoop facts _ guard modified invariants measure bodyFlow updates nextFlow outBody hSub hUpd hMeas hEntry body hPres next ihBody ihNext =>
    have hFrame : FactsHold (facts.map (filterAvoidsMany modified)) env :=
      factsHold_filterAvoidsMany_entry valid (fun _ _ => rfl)
    have hInv : ∀ inv ∈ invariants, inv.Holds env := fun inv hi => entailed_sound _ inv env (hEntry inv hi) valid
    have hLoopCont : ∀ env', runWhileAux guard (bodyFlow.runAuxWith fnEnv) updates (measure.eval env + 1) env = .cont env' →
        FactsHold (.not guard :: (invariants ++ facts.map (filterAvoidsMany modified))) env' :=
      whileLoop_cont_sound hSub hUpd hMeas
        (fun e he env1 hB => (ihBody e he).2 env1 hB) hPres (measure.eval env + 1) env (Nat.le_refl _) hInv hFrame
    refine ⟨fun env' hCont => (ihNext env' (hLoopCont env' hCont)).1, fun env' hRun => ?_⟩
    dsimp [Flow.runAuxWith] at hRun
    split at hRun
    · next envMid hLoop => exact (ihNext envMid (hLoopCont envMid hLoop)).2 env' hRun
    · cases hRun
  | whileUnmeasured _ _ _ _ _ _ => exact ⟨trivial, fun _ h => by cases h⟩
  | @forRange facts _ idx lo hi modified invariants bodyFlow updates nextFlow outBody hIdx hSub hUpd hLo hHi hBound hEntry body hPres next ihBody ihNext =>
    let env0 := update env idx (lo.eval env)
    have hAgree0 : ∀ i, i ∉ (idx :: modified) → env0 i = env i := by
      intro i hi
      simp only [List.mem_cons, not_or] at hi
      simp [env0, update, hi.1]
    have hFrame0 : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) env0 :=
      factsHold_filterAvoidsMany_entry valid hAgree0
    have hInv0 : ∀ inv ∈ invariants, inv.Holds env0 := by
      intro inv hi
      have hSub0 := entailed_sound _ _ env (hEntry inv hi) valid
      rw [substituteProp_holds] at hSub0
      change inv.Holds (applyUpdates [(idx, lo)] env) at hSub0
      rw [applyUpdates_singleton] at hSub0
      exact hSub0
    have hLoEq : LawExpr.eval env0 lo = LawExpr.eval env lo := by
      apply LawExpr.eval_congr_of_avoids
      intro v hv
      apply hAgree0 v
      intro hMem
      have := List.all_eq_true.mp hLo v hMem
      rw [this] at hv; cases hv
    have hHiEq : LawExpr.eval env0 hi = LawExpr.eval env hi := by
      apply LawExpr.eval_congr_of_avoids
      intro v hv
      apply hAgree0 v
      intro hMem
      have := List.all_eq_true.mp hHi v hMem
      rw [this] at hv; cases hv
    have hBound0 : LawExpr.eval env lo ≤ LawExpr.eval env hi :=
      entailed_sound _ _ env hBound valid
    have hIdx0 : env0 idx = LawExpr.eval env lo := by simp [env0, update]
    have hLoopCont : ∀ env', runForAux idx (bodyFlow.runAuxWith fnEnv) updates (hi.eval env - lo.eval env) env0 = .cont env' →
        FactsHold (.eq (.var idx) hi :: (invariants ++ facts.map (filterAvoidsMany (idx :: modified)))) env' :=
      forRange_cont_sound hIdx hSub hUpd hLo hHi
        (fun e he env1 hB => (ihBody e he).2 env1 hB) hPres (hi.eval env - lo.eval env) env0
        (by omega) (by omega) hInv0 hFrame0
    refine ⟨fun env' hCont => (ihNext env' (hLoopCont env' hCont)).1, fun env' hRun => ?_⟩
    dsimp [Flow.runAuxWith] at hRun
    split at hRun
    · next envMid hFor => exact (ihNext envMid (hLoopCont envMid hFor)).2 env' hRun
    · cases hRun

theorem AcceptedBlock.traceSafe_and_cont {package : CheckedSnapshot}
    {retEnsures : LawExpr → List LawProp} {facts : List LawProp}
    {flow : Flow} {out : Option (List LawProp)}
    (accepted : AcceptedBlock package [] retEnsures facts flow out) (env : Env) (valid : FactsHold facts env) :
    accepted.TraceSafe env ∧
      (∀ env', flow.runAux env = .cont env' →
        ∃ outFacts, out = some outFacts ∧ FactsHold outFacts env') :=
  accepted.traceSafe_and_cont_with (fun _ h => by cases h) env valid

theorem Accepted.traceSafe {package : CheckedSnapshot} {facts : List LawProp} {flow : Flow}
    (accepted : Accepted package facts flow) (env : Env) (valid : FactsHold facts env) :
    accepted.TraceSafe env :=
  (accepted.traceSafe_and_cont env valid).1

private def whileVisitsUnreachable (guard : LawProp) (runBody : Env → ExecResult Env)
    (visitsBody : Env → Bool) (updates : List (Nat × LawExpr)) : Nat → Env → Bool
  | 0, _ => false
  | fuel + 1, env =>
    if guard.evalBool env then
      if visitsBody env then true
      else match runBody env with
        | .cont env' => whileVisitsUnreachable guard runBody visitsBody updates fuel (applyUpdates updates env')
        | .ret _ => false
    else false

private def forVisitsUnreachable (idx : Nat) (runBody : Env → ExecResult Env)
    (visitsBody : Env → Bool) (updates : List (Nat × LawExpr)) : Nat → Env → Bool
  | 0, _ => false
  | steps + 1, env =>
    if visitsBody env then true
    else match runBody env with
      | .cont env' => forVisitsUnreachable idx runBody visitsBody updates steps (applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env')
      | .ret _ => false

/-- Independent runtime check of whether execution ever enters an `unreachable` node. -/
def Flow.visitsUnreachableWith (fnEnv : FnEnv) (env : Env) : Flow → Bool
  | .ret _ | .cont => false
  | .unreachable _ => true
  | .bind id value next => next.visitsUnreachableWith fnEnv (update env id (value.eval env))
  | .castWidth id _ dst value next => next.visitsUnreachableWith fnEnv (update env id ((value.eval env) % 2 ^ dst.bits))
  | .floatBin id kind op lhs rhs next => next.visitsUnreachableWith fnEnv (update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env)))
  | .callBind id callee args next =>
    next.visitsUnreachableWith fnEnv (update env id (fnEnv callee (args.map (·.eval env))))
  | .branch guard yes no =>
    if guard.evalBool env then yes.visitsUnreachableWith fnEnv env else no.visitsUnreachableWith fnEnv env
  | .ifJoin guard yes no next =>
    if guard.evalBool env then
      if yes.visitsUnreachableWith fnEnv env then true
      else match yes.runAuxWith fnEnv env with
        | .cont env' => next.visitsUnreachableWith fnEnv env'
        | .ret _ => false
    else
      if no.visitsUnreachableWith fnEnv env then true
      else match no.runAuxWith fnEnv env with
        | .cont env' => next.visitsUnreachableWith fnEnv env'
        | .ret _ => false
  | .whileLoop guard _ _ measure bodyFlow updates next =>
    let fuel := measure.eval env + 1
    if whileVisitsUnreachable guard (bodyFlow.runAuxWith fnEnv) (bodyFlow.visitsUnreachableWith fnEnv) updates fuel env then true
    else match runWhileAux guard (bodyFlow.runAuxWith fnEnv) updates fuel env with
      | .cont env' => next.visitsUnreachableWith fnEnv env'
      | .ret _ => false
  | .whileUnmeasured _ _ _ _ _ _ => false
  | .forRange idx lo hi _ _ bodyFlow updates next =>
    let loVal := lo.eval env
    let hiVal := hi.eval env
    let steps := hiVal - loVal
    if forVisitsUnreachable idx (bodyFlow.runAuxWith fnEnv) (bodyFlow.visitsUnreachableWith fnEnv) updates steps (update env idx loVal) then true
    else match runForAux idx (bodyFlow.runAuxWith fnEnv) updates steps (update env idx loVal) with
      | .cont env' => next.visitsUnreachableWith fnEnv env'
      | .ret _ => false
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next =>
    next.visitsUnreachableWith fnEnv env

abbrev Flow.visitsUnreachable (env : Env) (flow : Flow) : Bool :=
  flow.visitsUnreachableWith (fun _ _ => 0) env

theorem AcceptedBlock.unreachable_never_reached_with {package : CheckedSnapshot}
    {summaries : List CalleeSummary} {retEnsures : LawExpr → List LawProp}
    {fnEnv : FnEnv} (hFits : FnFits fnEnv summaries)
    {facts : List LawProp} {flow : Flow} {out : Option (List LawProp)}
    (accepted : AcceptedBlock package summaries retEnsures facts flow out) (env : Env) (valid : FactsHold facts env) :
    flow.visitsUnreachableWith fnEnv env = false := by
  induction accepted generalizing env with
  | ret _ | cont => rfl
  | unreachable hPrv => exact False.elim (entailed_sound _ .ff env hPrv valid)
  | bind next ih => exact ih _ (valid.bind _ _)
  | castWidth next ih => exact ih _ (valid.castWidth _ _ _ _)
  | floatBin next ih => exact ih _ (valid.floatBin _ _ _ _ _)
  | @callBind _ facts args _ _ id summary hMem hName hArity hFresh hPre next ih =>
    have hArgLen : (args.map (·.eval env)).length = summary.arity := by simp [hArity]
    have hPreHolds : ∀ p ∈ summary.preconditions,
        p.Holds (fun i => (args.map (·.eval env))[i]?.getD 0) := fun p hp =>
      (substituteCallPre_holds args env p).mp (entailed_sound _ _ env (hPre p hp) valid)
    obtain ⟨hResLt, hPost⟩ := hFits summary hMem (args.map (·.eval env)) hArgLen hPreHolds
    have hNextValid : FactsHold
        (.lt (.var id) (.const (2 ^ summary.resultWidth.bits)) ::
          summary.postconditions.map (substituteCallPost args id) ++ facts.map (filterAvoids id))
        (update env id (fnEnv summary.name (args.map (·.eval env)))) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hTail
      · dsimp [LawProp.Holds, LawExpr.eval, update]; simpa using hResLt
      · rcases List.mem_append.mp hTail with hPosts | hRetained
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hPosts
          exact (substituteCallPost_holds args id _ env q hFresh).mpr (hPost q hq)
        · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hRetained
          exact filterAvoids_sound id old env _ (valid old hOld)
    simpa [Flow.visitsUnreachableWith, hName] using ih _ hNextValid
  | branch yes no ihYes ihNo =>
    dsimp [Flow.visitsUnreachableWith]
    split
    · next h => exact ihYes env (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp h))
    · next h => exact ihNo env (valid.cons (fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)))
  | ifJoin_none yes no hJoin ihYes ihNo =>
    dsimp [Flow.visitsUnreachableWith]
    split
    · next h =>
      rw [ihYes env (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp h))]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · next env' hCont =>
        obtain ⟨ys, hOutY, _⟩ := (yes.traceSafe_and_cont_with hFits env (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp h))).2 env' hCont
        exact False.elim (joinFacts_not_none_left hOutY hJoin)
      · rfl
    · next h =>
      rw [ihNo env (valid.cons (fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)))]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · next env' hCont =>
        obtain ⟨ns, hOutN, _⟩ := (no.traceSafe_and_cont_with hFits env (valid.cons (fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)))).2 env' hCont
        exact False.elim (joinFacts_not_none_right hOutN hJoin)
      · rfl
  | ifJoin_some yes no hJoin next ihYes ihNo ihNext =>
    dsimp [Flow.visitsUnreachableWith]
    split
    · next h =>
      rw [ihYes env (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp h))]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · next env' hCont =>
        obtain ⟨ys, hOutY, hValidY⟩ := (yes.traceSafe_and_cont_with hFits env (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp h))).2 env' hCont
        exact ihNext env' (joinFacts_sound _ _ _ hJoin env' (Or.inl ⟨ys, hOutY, hValidY⟩))
      · rfl
    · next h =>
      rw [ihNo env (valid.cons (fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)))]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · next env' hCont =>
        obtain ⟨ns, hOutN, hValidN⟩ := (no.traceSafe_and_cont_with hFits env (valid.cons (fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)))).2 env' hCont
        exact ihNext env' (joinFacts_sound _ _ _ hJoin env' (Or.inr ⟨ns, hOutN, hValidN⟩))
      · rfl
  | obligations site _ next ih | assertion site _ next ih | application site _ next ih =>
    exact ih env (site.extend env valid)
  | @whileLoop facts _ guard modified invariants measure bodyFlow updates nextFlow outBody hSub hUpd hMeas hEntry body hPres next ihBody ihNext =>
    dsimp [Flow.visitsUnreachableWith]
    have hFrame : FactsHold (facts.map (filterAvoidsMany modified)) env :=
      factsHold_filterAvoidsMany_entry valid (fun _ _ => rfl)
    have hInv : ∀ inv ∈ invariants, inv.Holds env := fun inv hi => entailed_sound _ inv env (hEntry inv hi) valid
    have hW : ∀ fuel e, LawExpr.eval e measure + 1 ≤ fuel →
        (∀ inv ∈ invariants, inv.Holds e) → FactsHold (facts.map (filterAvoidsMany modified)) e →
        whileVisitsUnreachable guard (bodyFlow.runAuxWith fnEnv) (bodyFlow.visitsUnreachableWith fnEnv) updates fuel e = false := by
      intro fuel
      induction fuel with
      | zero => intro _ hF; omega
      | succ f ihF =>
        intro e hF hI hFr
        simp only [whileVisitsUnreachable]
        by_cases hG : LawProp.evalBool e guard = true
        · simp only [hG, ↓reduceIte]
          have hBV : FactsHold (guard :: (invariants ++ facts.map (filterAvoidsMany modified))) e := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hT
            · exact (LawProp.evalBool_eq_true_iff e _).mp hG
            · rcases List.mem_append.mp hT with h1 | h2
              · exact hI p h1
              · exact hFr p h2
          rw [ihBody e hBV]; simp only [Bool.false_eq_true, ↓reduceIte]
          cases hB : bodyFlow.runAuxWith fnEnv e with
          | ret _ => rfl
          | cont env1 =>
            obtain ⟨bodyOut, hOut, hV1⟩ := (body.traceSafe_and_cont_with hFits e hBV).2 env1 hB
            obtain ⟨hIP, hDec⟩ := hPres bodyOut hOut
            have hIN : ∀ inv ∈ invariants, inv.Holds (applyUpdates updates env1) := fun inv hm =>
              (substituteProp_holds (updatesSubst _) env1 inv).mp (entailed_sound bodyOut _ env1 (hIP inv hm) hV1)
            have hFN : FactsHold (facts.map (filterAvoidsMany modified)) (applyUpdates updates env1) := by
              apply factsHold_filterAvoidsMany hFr
              intro i hi
              rw [applyUpdates_eq_of_not_mem _ env1 i (fun hm => hi (of_decide_eq_true (List.all_eq_true.mp hUpd i hm)))]
              exact Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB i (fun hm => hi (of_decide_eq_true (List.all_eq_true.mp hSub i hm)))
            have hML : LawExpr.eval (applyUpdates updates env1) measure < LawExpr.eval env1 measure := by
              have := entailed_sound bodyOut _ env1 hDec hV1
              simpa [LawProp.Holds, LawExpr.eval, applyUpdates, substituteExpr_eval] using this
            have hME : LawExpr.eval env1 measure = LawExpr.eval e measure := by
              apply LawExpr.eval_congr_of_avoids
              intro v hv
              apply Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB v
              intro hm; have := List.all_eq_true.mp hMeas v hm; rw [this] at hv; cases hv
            exact ihF _ (by omega) hIN hFN
        · simp [Bool.eq_false_iff.mpr hG]
    rw [hW _ env (Nat.le_refl _) hInv hFrame]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · next env' hCont =>
      have hLC := whileLoop_cont_sound hSub hUpd hMeas (fun e he env1 hB => (body.traceSafe_and_cont_with hFits e he).2 env1 hB) hPres (measure.eval env + 1) env (Nat.le_refl _) hInv hFrame env' hCont
      exact ihNext env' hLC
    · rfl
  | whileUnmeasured _ _ _ _ _ _ => rfl
  | @forRange facts _ idx lo hi modified invariants bodyFlow updates nextFlow outBody hIdx hSub hUpd hLo hHi hBound hEntry body hPres next ihBody ihNext =>
    dsimp [Flow.visitsUnreachableWith]
    let env0 := update env idx (lo.eval env)
    have hAgree0 : ∀ i, i ∉ (idx :: modified) → env0 i = env i := by
      intro i hi; simp only [List.mem_cons, not_or] at hi; simp [env0, update, hi.1]
    have hFrame0 : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) env0 := factsHold_filterAvoidsMany_entry valid hAgree0
    have hInv0 : ∀ inv ∈ invariants, inv.Holds env0 := fun inv hi => by
      have hSub0 := entailed_sound _ _ env (hEntry inv hi) valid
      rw [substituteProp_holds] at hSub0
      change inv.Holds (applyUpdates [(idx, lo)] env) at hSub0
      rw [applyUpdates_singleton] at hSub0
      exact hSub0
    have hLoEq : LawExpr.eval env0 lo = LawExpr.eval env lo := by
      apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree0 v; intro hm
      have := List.all_eq_true.mp hLo v hm; rw [this] at hv; cases hv
    have hHiEq : LawExpr.eval env0 hi = LawExpr.eval env hi := by
      apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree0 v; intro hm
      have := List.all_eq_true.mp hHi v hm; rw [this] at hv; cases hv
    have hBound0 : LawExpr.eval env lo ≤ LawExpr.eval env hi := entailed_sound _ _ env hBound valid
    have hIdx0 : env0 idx = LawExpr.eval env lo := by simp [env0, update]
    have hF : ∀ steps e, e idx + steps = LawExpr.eval e hi → LawExpr.eval e lo ≤ e idx →
        (∀ inv ∈ invariants, inv.Holds e) → FactsHold (facts.map (filterAvoidsMany (idx :: modified))) e →
        forVisitsUnreachable idx (bodyFlow.runAuxWith fnEnv) (bodyFlow.visitsUnreachableWith fnEnv) updates steps e = false := by
      intro steps
      induction steps with
      | zero => intro _ _ _ _ _; rfl
      | succ s ihS =>
        intro e hEnd hGe hI hFr
        simp only [forVisitsUnreachable]
        have hBV : FactsHold (.lt (.var idx) hi :: .le lo (.var idx) :: (invariants ++ facts.map (filterAvoidsMany (idx :: modified)))) e := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hT1
          · dsimp [LawProp.Holds, LawExpr.eval]; omega
          · rcases List.mem_cons.mp hT1 with rfl | hT2
            · exact hGe
            · rcases List.mem_append.mp hT2 with h1 | h2
              · exact hI p h1
              · exact hFr p h2
        rw [ihBody e hBV]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hB : Flow.runAuxWith fnEnv e _ with
        | ret _ => rfl
        | cont env1 =>
          obtain ⟨bodyOut, hOut, hV1⟩ := (body.traceSafe_and_cont_with hFits e hBV).2 env1 hB
          let nextEnv := applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env1
          have hIN : ∀ inv ∈ invariants, inv.Holds nextEnv := fun inv hm =>
            (substituteProp_holds (updatesSubst _) env1 inv).mp (entailed_sound bodyOut _ env1 (hPres bodyOut hOut inv hm) hV1)
          have hAgree : ∀ i, i ∉ (idx :: modified) → nextEnv i = e i := by
            intro i hiMem; simp only [List.mem_cons, not_or] at hiMem
            dsimp [nextEnv]; rw [applyUpdates_eq_of_not_mem ((idx, .add (.var idx) (.const 1)) :: updates) env1 i (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hiMem.1, fun hm => hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hUpd i hm))⟩)]
            exact Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB i (fun hm => hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hSub i hm)))
          have hFN : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) nextEnv := factsHold_filterAvoidsMany hFr hAgree
          have hE1Idx : env1 idx = e idx := Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB _ (fun hm => hIdx (of_decide_eq_true (List.all_eq_true.mp hSub _ hm)))
          have hIdxN : nextEnv idx = e idx + 1 := by dsimp [nextEnv, applyUpdates, argumentsEnv, updatesSubst]; simp [LawExpr.eval, hE1Idx]
          have hLoN : LawExpr.eval nextEnv lo = LawExpr.eval e lo := by
            apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree v; intro hm
            have := List.all_eq_true.mp hLo v hm; rw [this] at hv; cases hv
          have hHiN : LawExpr.eval nextEnv hi = LawExpr.eval e hi := by
            apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree v; intro hm
            have := List.all_eq_true.mp hHi v hm; rw [this] at hv; cases hv
          exact ihS nextEnv (by omega) (by omega) hIN hFN
    rw [hF _ env0 (by omega) (by omega) hInv0 hFrame0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · next env' hCont =>
      have hLC := forRange_cont_sound hIdx hSub hUpd hLo hHi (fun e he env1 hB => (body.traceSafe_and_cont_with hFits e he).2 env1 hB) hPres _ env0 (by omega) (by omega) hInv0 hFrame0 env' hCont
      exact ihNext env' hLC
    · rfl

theorem AcceptedBlock.unreachable_never_reached {package : CheckedSnapshot}
    {retEnsures : LawExpr → List LawProp} {facts : List LawProp} {flow : Flow} {out : Option (List LawProp)}
    (accepted : AcceptedBlock package [] retEnsures facts flow out) (env : Env) (valid : FactsHold facts env) :
    flow.visitsUnreachable env = false :=
  accepted.unreachable_never_reached_with (fun _ h => by cases h) env valid

theorem Accepted.unreachable_never_reached {package : CheckedSnapshot} {facts : List LawProp}
    {flow : Flow} (accepted : Accepted package facts flow) (env : Env) (valid : FactsHold facts env) :
    flow.visitsUnreachable env = false :=
  AcceptedBlock.unreachable_never_reached accepted env valid

private def whileVisits (guard : LawProp) (runBody : Env → ExecResult Env)
    (visitsBody : Env → List Nat → List (List Nat × Env)) (updates : List (Nat × LawExpr)) :
    Nat → Env → List Nat → List (List Nat × Env)
  | 0, _, _ => []
  | fuel + 1, env, path =>
    if guard.evalBool env then
      visitsBody env (0 :: path) ++ match runBody env with
        | .cont env' => whileVisits guard runBody visitsBody updates fuel (applyUpdates updates env') path
        | .ret _ => []
    else []

private def forVisits (idx : Nat) (runBody : Env → ExecResult Env)
    (visitsBody : Env → List Nat → List (List Nat × Env)) (updates : List (Nat × LawExpr)) :
    Nat → Env → List Nat → List (List Nat × Env)
  | 0, _, _ => []
  | steps + 1, env, path =>
    visitsBody env (0 :: path) ++ match runBody env with
      | .cont env' => forVisits idx runBody visitsBody updates steps (applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env') path
      | .ret _ => []

/-- The runtime visits proof sites without consulting proof evidence. The
    path records descent through the flow, with 1 marking the false edge. -/
def Flow.visitsWith (fnEnv : FnEnv) (env : Env) (path : List Nat) : Flow → List (List Nat × Env)
  | .ret _ | .cont | .unreachable _ => []
  | .bind id value next => next.visitsWith fnEnv (update env id (value.eval env)) (0 :: path)
  | .castWidth id _ dst value next => next.visitsWith fnEnv (update env id ((value.eval env) % 2 ^ dst.bits)) (0 :: path)
  | .floatBin id kind op lhs rhs next => next.visitsWith fnEnv (update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env))) (0 :: path)
  | .callBind id callee args next =>
    next.visitsWith fnEnv (update env id (fnEnv callee (args.map (·.eval env)))) (0 :: path)
  | .branch guard yes no =>
    if guard.evalBool env then yes.visitsWith fnEnv env (0 :: path) else no.visitsWith fnEnv env (1 :: path)
  | .ifJoin guard yes no next =>
    if guard.evalBool env then
      yes.visitsWith fnEnv env (0 :: path) ++ match yes.runAuxWith fnEnv env with
        | .cont env' => next.visitsWith fnEnv env' (2 :: path)
        | .ret _ => []
    else
      no.visitsWith fnEnv env (1 :: path) ++ match no.runAuxWith fnEnv env with
        | .cont env' => next.visitsWith fnEnv env' (2 :: path)
        | .ret _ => []
  | .whileLoop guard _ _ measure bodyFlow updates next =>
    let fuel := measure.eval env + 1
    whileVisits guard (bodyFlow.runAuxWith fnEnv) (bodyFlow.visitsWith fnEnv) updates fuel env path ++
      match runWhileAux guard (bodyFlow.runAuxWith fnEnv) updates fuel env with
      | .cont env' => next.visitsWith fnEnv env' (1 :: path)
      | .ret _ => []
  | .whileUnmeasured _ _ _ _ _ _ => []
  | .forRange idx lo hi _ _ bodyFlow updates next =>
    let loVal := lo.eval env
    let hiVal := hi.eval env
    let steps := hiVal - loVal
    forVisits idx (bodyFlow.runAuxWith fnEnv) (bodyFlow.visitsWith fnEnv) updates steps (update env idx loVal) path ++
      match runForAux idx (bodyFlow.runAuxWith fnEnv) updates steps (update env idx loVal) with
      | .cont env' => next.visitsWith fnEnv env' (1 :: path)
      | .ret _ => []
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next =>
    (path, env) :: next.visitsWith fnEnv env (0 :: path)

abbrev Flow.visits (env : Env) (path : List Nat) (flow : Flow) : List (List Nat × Env) :=
  flow.visitsWith (fun _ _ => 0) env path

private def whileGoalsAtVisits (guard : LawProp) (runBody : Env → ExecResult Env)
    (goalsBody : Env → List Nat → List ((List Nat × Env) × List LawProp)) (updates : List (Nat × LawExpr)) :
    Nat → Env → List Nat → List ((List Nat × Env) × List LawProp)
  | 0, _, _ => []
  | fuel + 1, env, path =>
    if guard.evalBool env then
      goalsBody env (0 :: path) ++ match runBody env with
        | .cont env' => whileGoalsAtVisits guard runBody goalsBody updates fuel (applyUpdates updates env') path
        | .ret _ => []
    else []

private def forGoalsAtVisits (idx : Nat) (runBody : Env → ExecResult Env)
    (goalsBody : Env → List Nat → List ((List Nat × Env) × List LawProp)) (updates : List (Nat × LawExpr)) :
    Nat → Env → List Nat → List ((List Nat × Env) × List LawProp)
  | 0, _, _ => []
  | steps + 1, env, path =>
    goalsBody env (0 :: path) ++ match runBody env with
      | .cont env' => forGoalsAtVisits idx runBody goalsBody updates steps (applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env') path
      | .ret _ => []

/-- The evidence tree supplies the exact propositions associated with each
    occurrence, in the order selected by the independent runtime traversal. -/
def AcceptedBlock.goalsAtVisitsWith {package : CheckedSnapshot} {summaries : List CalleeSummary}
    {retEnsures : LawExpr → List LawProp}
    {facts : List LawProp} {flow : Flow} {out : Option (List LawProp)}
    (fnEnv : FnEnv) (env : Env) (path : List Nat) :
    AcceptedBlock package summaries retEnsures facts flow out → List ((List Nat × Env) × List LawProp)
  | .ret _ | .cont | .unreachable _ => []
  | .bind (id := id) (value := value) next =>
    next.goalsAtVisitsWith fnEnv (update env id (value.eval env)) (0 :: path)
  | .castWidth (id := id) (dst := dst) (value := value) next =>
    next.goalsAtVisitsWith fnEnv (update env id ((value.eval env) % 2 ^ dst.bits)) (0 :: path)
  | .floatBin (id := id) (kind := kind) (op := op) (lhs := lhs) (rhs := rhs) next =>
    next.goalsAtVisitsWith fnEnv (update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env))) (0 :: path)
  | .callBind (id := id) (callee := callee) (args := args) _ _ _ _ _ _ next =>
    next.goalsAtVisitsWith fnEnv (update env id (fnEnv callee (args.map (·.eval env)))) (0 :: path)
  | .branch (guard := guard) yes no =>
    if guard.evalBool env then yes.goalsAtVisitsWith fnEnv env (0 :: path)
    else no.goalsAtVisitsWith fnEnv env (1 :: path)
  | .ifJoin_none (guard := guard) yes no _ =>
    if guard.evalBool env then yes.goalsAtVisitsWith fnEnv env (0 :: path)
    else no.goalsAtVisitsWith fnEnv env (1 :: path)
  | .ifJoin_some (guard := guard) (yes := yesFlow) (no := noFlow) yes no _ next =>
    if guard.evalBool env then
      yes.goalsAtVisitsWith fnEnv env (0 :: path) ++ match yesFlow.runAuxWith fnEnv env with
        | .cont env' => next.goalsAtVisitsWith fnEnv env' (2 :: path)
        | .ret _ => []
    else
      no.goalsAtVisitsWith fnEnv env (1 :: path) ++ match noFlow.runAuxWith fnEnv env with
        | .cont env' => next.goalsAtVisitsWith fnEnv env' (2 :: path)
        | .ret _ => []
  | .whileLoop (guard := guard) (measure := measure) (body := bodyFlow) (updates := updates) _ _ _ _ body _ next =>
    let fuel := measure.eval env + 1
    whileGoalsAtVisits guard (bodyFlow.runAuxWith fnEnv) (body.goalsAtVisitsWith fnEnv) updates fuel env path ++
      match runWhileAux guard (bodyFlow.runAuxWith fnEnv) updates fuel env with
      | .cont env' => next.goalsAtVisitsWith fnEnv env' (1 :: path)
      | .ret _ => []
  | .whileUnmeasured _ _ _ _ _ _ => []
  | .forRange (idx := idx) (lo := lo) (hi := hi) (body := bodyFlow) (updates := updates) _ _ _ _ _ _ _ body _ next =>
    let loVal := lo.eval env
    let hiVal := hi.eval env
    let steps := hiVal - loVal
    forGoalsAtVisits idx (bodyFlow.runAuxWith fnEnv) (body.goalsAtVisitsWith fnEnv) updates steps (update env idx loVal) path ++
      match runForAux idx (bodyFlow.runAuxWith fnEnv) updates steps (update env idx loVal) with
      | .cont env' => next.goalsAtVisitsWith fnEnv env' (1 :: path)
      | .ret _ => []
  | .obligations site _ next | .assertion site _ next | .application site _ next =>
    ((path, env), site.conclusions) :: next.goalsAtVisitsWith fnEnv env (0 :: path)

abbrev AcceptedBlock.goalsAtVisits {package : CheckedSnapshot} {summaries : List CalleeSummary}
    {retEnsures : LawExpr → List LawProp}
    {facts : List LawProp} {flow : Flow} {out : Option (List LawProp)}
    (env : Env) (path : List Nat) (accepted : AcceptedBlock package summaries retEnsures facts flow out) :
    List ((List Nat × Env) × List LawProp) :=
  accepted.goalsAtVisitsWith (fun _ _ => 0) env path

theorem AcceptedBlock.goals_cover_visits_with {package : CheckedSnapshot}
    {summaries : List CalleeSummary} {retEnsures : LawExpr → List LawProp}
    {fnEnv : FnEnv} (hFits : FnFits fnEnv summaries)
    {facts : List LawProp} {flow : Flow} {out : Option (List LawProp)}
    (accepted : AcceptedBlock package summaries retEnsures facts flow out) (env : Env) (path : List Nat)
    (valid : FactsHold facts env) :
    (accepted.goalsAtVisitsWith fnEnv env path).map Prod.fst = flow.visitsWith fnEnv env path := by
  induction accepted generalizing env path with
  | ret _ | cont | unreachable _ => rfl
  | bind next ih => exact ih _ _ (valid.bind _ _)
  | castWidth next ih => exact ih _ _ (valid.castWidth _ _ _ _)
  | floatBin next ih => exact ih _ _ (valid.floatBin _ _ _ _ _)
  | @callBind _ facts args _ _ id summary hMem hName hArity hFresh hPre next ih =>
    have hArgLen : (args.map (·.eval env)).length = summary.arity := by simp [hArity]
    have hPreHolds : ∀ p ∈ summary.preconditions,
        p.Holds (fun i => (args.map (·.eval env))[i]?.getD 0) := fun p hp =>
      (substituteCallPre_holds args env p).mp (entailed_sound _ _ env (hPre p hp) valid)
    obtain ⟨hResLt, hPost⟩ := hFits summary hMem (args.map (·.eval env)) hArgLen hPreHolds
    have hNextValid : FactsHold
        (.lt (.var id) (.const (2 ^ summary.resultWidth.bits)) ::
          summary.postconditions.map (substituteCallPost args id) ++ facts.map (filterAvoids id))
        (update env id (fnEnv summary.name (args.map (·.eval env)))) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hTail
      · dsimp [LawProp.Holds, LawExpr.eval, update]; simpa using hResLt
      · rcases List.mem_append.mp hTail with hPosts | hRetained
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hPosts
          exact (substituteCallPost_holds args id _ env q hFresh).mpr (hPost q hq)
        · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hRetained
          exact filterAvoids_sound id old env _ (valid old hOld)
    simpa [AcceptedBlock.goalsAtVisitsWith, Flow.visitsWith, hName] using ih _ _ hNextValid
  | branch yes no ihYes ihNo =>
    simp only [AcceptedBlock.goalsAtVisitsWith]
    dsimp [Flow.visitsWith]
    split
    · next h => exact ihYes _ _ (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp h))
    · next h => exact ihNo _ _ (valid.cons (fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)))
  | ifJoin_none yes no hJoin ihYes ihNo =>
    simp only [AcceptedBlock.goalsAtVisitsWith]
    dsimp [Flow.visitsWith]
    split
    · next h =>
      have hG := (LawProp.evalBool_eq_true_iff _ _).mp h
      rw [ihYes _ _ (valid.cons hG)]
      split
      · next env' hCont =>
        obtain ⟨ys, hOutY, _⟩ := (yes.traceSafe_and_cont_with hFits env (valid.cons hG)).2 env' hCont
        exact False.elim (joinFacts_not_none_left hOutY hJoin)
      · simp
    · next h =>
      have hNg : ∀ p, _ := fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)
      rw [ihNo _ _ (valid.cons hNg)]
      split
      · next env' hCont =>
        obtain ⟨ns, hOutN, _⟩ := (no.traceSafe_and_cont_with hFits env (valid.cons hNg)).2 env' hCont
        exact False.elim (joinFacts_not_none_right hOutN hJoin)
      · simp
  | ifJoin_some yes no hJoin next ihYes ihNo ihNext =>
    simp only [AcceptedBlock.goalsAtVisitsWith]
    dsimp [Flow.visitsWith]
    split
    · next h =>
      have hG := (LawProp.evalBool_eq_true_iff _ _).mp h
      rw [List.map_append, ihYes _ _ (valid.cons hG)]
      split
      · next env' hCont =>
        obtain ⟨ys, hOutY, hValidY⟩ := (yes.traceSafe_and_cont_with hFits env (valid.cons hG)).2 env' hCont
        rw [ihNext _ _ (joinFacts_sound _ _ _ hJoin env' (Or.inl ⟨ys, hOutY, hValidY⟩))]
      · rfl
    · next h =>
      have hNg : ∀ p, _ := fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)
      rw [List.map_append, ihNo _ _ (valid.cons hNg)]
      split
      · next env' hCont =>
        obtain ⟨ns, hOutN, hValidN⟩ := (no.traceSafe_and_cont_with hFits env (valid.cons hNg)).2 env' hCont
        rw [ihNext _ _ (joinFacts_sound _ _ _ hJoin env' (Or.inr ⟨ns, hOutN, hValidN⟩))]
      · rfl
  | obligations site proof next ih | assertion site proof next ih | application site proof next ih =>
    simp only [AcceptedBlock.goalsAtVisitsWith, Flow.visitsWith, List.map_cons, ih _ _ (site.extend env valid)]
  | @whileLoop facts _ guard modified invariants measure bodyFlow updates nextFlow outBody hSub hUpd hMeas hEntry body hPres next ihBody ihNext =>
    dsimp [AcceptedBlock.goalsAtVisitsWith, Flow.visitsWith]
    have hFrame : FactsHold (facts.map (filterAvoidsMany modified)) env := factsHold_filterAvoidsMany_entry valid (fun _ _ => rfl)
    have hInv : ∀ inv ∈ invariants, inv.Holds env := fun inv hi => entailed_sound _ inv env (hEntry inv hi) valid
    have hW : ∀ fuel e, LawExpr.eval e measure + 1 ≤ fuel →
        (∀ inv ∈ invariants, inv.Holds e) → FactsHold (facts.map (filterAvoidsMany modified)) e →
        (whileGoalsAtVisits guard (bodyFlow.runAuxWith fnEnv) (body.goalsAtVisitsWith fnEnv) updates fuel e path).map Prod.fst =
          whileVisits guard (bodyFlow.runAuxWith fnEnv) (bodyFlow.visitsWith fnEnv) updates fuel e path := by
      intro fuel
      induction fuel with
      | zero => intro _ hF; omega
      | succ f ihF =>
        intro e hF hI hFr
        simp only [whileGoalsAtVisits, whileVisits]
        by_cases hG : LawProp.evalBool e guard = true
        · simp only [hG, ↓reduceIte, List.map_append]
          have hBV : FactsHold (guard :: (invariants ++ facts.map (filterAvoidsMany modified))) e := by
            intro p hp; rcases List.mem_cons.mp hp with rfl | hT
            · exact (LawProp.evalBool_eq_true_iff e _).mp hG
            · rcases List.mem_append.mp hT with h1 | h2
              · exact hI p h1
              · exact hFr p h2
          rw [ihBody e (0 :: path) hBV]
          cases hB : bodyFlow.runAuxWith fnEnv e with
          | ret _ => rfl
          | cont env1 =>
            obtain ⟨bodyOut, hOut, hV1⟩ := (body.traceSafe_and_cont_with hFits e hBV).2 env1 hB
            obtain ⟨hIP, hDec⟩ := hPres bodyOut hOut
            have hIN : ∀ inv ∈ invariants, inv.Holds (applyUpdates updates env1) := fun inv hm =>
              (substituteProp_holds (updatesSubst _) env1 inv).mp (entailed_sound bodyOut _ env1 (hIP inv hm) hV1)
            have hFN : FactsHold (facts.map (filterAvoidsMany modified)) (applyUpdates updates env1) := by
              apply factsHold_filterAvoidsMany hFr; intro i hi
              rw [applyUpdates_eq_of_not_mem _ env1 i (fun hm => hi (of_decide_eq_true (List.all_eq_true.mp hUpd i hm)))]
              exact Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB i (fun hm => hi (of_decide_eq_true (List.all_eq_true.mp hSub i hm)))
            have hML : LawExpr.eval (applyUpdates updates env1) measure < LawExpr.eval env1 measure := by
              have := entailed_sound bodyOut _ env1 hDec hV1
              simpa [LawProp.Holds, LawExpr.eval, applyUpdates, substituteExpr_eval] using this
            have hME : LawExpr.eval env1 measure = LawExpr.eval e measure := by
              apply LawExpr.eval_congr_of_avoids; intro v hv
              apply Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB v
              intro hm; have := List.all_eq_true.mp hMeas v hm; rw [this] at hv; cases hv
            rw [ihF _ (by omega) hIN hFN]
        · simp [Bool.eq_false_iff.mpr hG]
    rw [List.map_append, hW _ env (Nat.le_refl _) hInv hFrame]
    congr 1
    split
    · next env' hCont =>
      have hLC := whileLoop_cont_sound hSub hUpd hMeas (fun e he env1 hB => (body.traceSafe_and_cont_with hFits e he).2 env1 hB) hPres (measure.eval env + 1) env (Nat.le_refl _) hInv hFrame env' hCont
      exact ihNext env' (1 :: path) hLC
    · rfl
  | whileUnmeasured _ _ _ _ _ _ => rfl
  | @forRange facts _ idx lo hi modified invariants bodyFlow updates nextFlow outBody hIdx hSub hUpd hLo hHi hBound hEntry body hPres next ihBody ihNext =>
    dsimp [AcceptedBlock.goalsAtVisitsWith, Flow.visitsWith]
    let env0 := update env idx (lo.eval env)
    have hAgree0 : ∀ i, i ∉ (idx :: modified) → env0 i = env i := by
      intro i hi; simp only [List.mem_cons, not_or] at hi; simp [env0, update, hi.1]
    have hFrame0 : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) env0 := factsHold_filterAvoidsMany_entry valid hAgree0
    have hInv0 : ∀ inv ∈ invariants, inv.Holds env0 := fun inv hi => by
      have hSub0 := entailed_sound _ _ env (hEntry inv hi) valid
      rw [substituteProp_holds] at hSub0
      change inv.Holds (applyUpdates [(idx, lo)] env) at hSub0
      rw [applyUpdates_singleton] at hSub0
      exact hSub0
    have hLoEq : LawExpr.eval env0 lo = LawExpr.eval env lo := by
      apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree0 v; intro hm
      have := List.all_eq_true.mp hLo v hm; rw [this] at hv; cases hv
    have hHiEq : LawExpr.eval env0 hi = LawExpr.eval env hi := by
      apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree0 v; intro hm
      have := List.all_eq_true.mp hHi v hm; rw [this] at hv; cases hv
    have hBound0 : LawExpr.eval env lo ≤ LawExpr.eval env hi := entailed_sound _ _ env hBound valid
    have hIdx0 : env0 idx = LawExpr.eval env lo := by simp [env0, update]
    have hF : ∀ steps e, e idx + steps = LawExpr.eval e hi → LawExpr.eval e lo ≤ e idx →
        (∀ inv ∈ invariants, inv.Holds e) → FactsHold (facts.map (filterAvoidsMany (idx :: modified))) e →
        (forGoalsAtVisits idx (bodyFlow.runAuxWith fnEnv) (body.goalsAtVisitsWith fnEnv) updates steps e path).map Prod.fst =
          forVisits idx (bodyFlow.runAuxWith fnEnv) (bodyFlow.visitsWith fnEnv) updates steps e path := by
      intro steps
      induction steps with
      | zero => intro _ _ _ _ _; rfl
      | succ s ihS =>
        intro e hEnd hGe hI hFr
        simp only [forGoalsAtVisits, forVisits, List.map_append]
        have hBV : FactsHold (.lt (.var idx) hi :: .le lo (.var idx) :: (invariants ++ facts.map (filterAvoidsMany (idx :: modified)))) e := by
          intro p hp; rcases List.mem_cons.mp hp with rfl | hT1
          · dsimp [LawProp.Holds, LawExpr.eval]; omega
          · rcases List.mem_cons.mp hT1 with rfl | hT2
            · exact hGe
            · rcases List.mem_append.mp hT2 with h1 | h2
              · exact hI p h1
              · exact hFr p h2
        rw [ihBody e (0 :: path) hBV]
        cases hB : Flow.runAuxWith fnEnv e _ with
        | ret _ => rfl
        | cont env1 =>
          obtain ⟨bodyOut, hOut, hV1⟩ := (body.traceSafe_and_cont_with hFits e hBV).2 env1 hB
          let nextEnv := applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env1
          have hIN : ∀ inv ∈ invariants, inv.Holds nextEnv := fun inv hm =>
            (substituteProp_holds (updatesSubst _) env1 inv).mp (entailed_sound bodyOut _ env1 (hPres bodyOut hOut inv hm) hV1)
          have hAgree : ∀ i, i ∉ (idx :: modified) → nextEnv i = e i := by
            intro i hiMem; simp only [List.mem_cons, not_or] at hiMem
            dsimp [nextEnv]; rw [applyUpdates_eq_of_not_mem ((idx, .add (.var idx) (.const 1)) :: updates) env1 i (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hiMem.1, fun hm => hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hUpd i hm))⟩)]
            exact Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB i (fun hm => hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hSub i hm)))
          have hFN : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) nextEnv := factsHold_filterAvoidsMany hFr hAgree
          have hE1Idx : env1 idx = e idx := Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB _ (fun hm => hIdx (of_decide_eq_true (List.all_eq_true.mp hSub _ hm)))
          have hIdxN : nextEnv idx = e idx + 1 := by dsimp [nextEnv, applyUpdates, argumentsEnv, updatesSubst]; simp [LawExpr.eval, hE1Idx]
          have hLoN : LawExpr.eval nextEnv lo = LawExpr.eval e lo := by
            apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree v; intro hm
            have := List.all_eq_true.mp hLo v hm; rw [this] at hv; cases hv
          have hHiN : LawExpr.eval nextEnv hi = LawExpr.eval e hi := by
            apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree v; intro hm
            have := List.all_eq_true.mp hHi v hm; rw [this] at hv; cases hv
          rw [ihS nextEnv (by omega) (by omega) hIN hFN]
    rw [List.map_append, hF _ env0 (by omega) (by omega) hInv0 hFrame0]
    congr 1
    split
    · next env' hCont =>
      have hLC := forRange_cont_sound hIdx hSub hUpd hLo hHi (fun e he env1 hB => (body.traceSafe_and_cont_with hFits e he).2 env1 hB) hPres _ env0 (by omega) (by omega) hInv0 hFrame0 env' hCont
      exact ihNext env' (1 :: path) hLC
    · rfl

theorem AcceptedBlock.goals_cover_visits {package : CheckedSnapshot}
    {retEnsures : LawExpr → List LawProp} {facts : List LawProp}
    {flow : Flow} {out : Option (List LawProp)}
    (accepted : AcceptedBlock package [] retEnsures facts flow out) (env : Env) (path : List Nat)
    (valid : FactsHold facts env) :
    (accepted.goalsAtVisits env path).map Prod.fst = flow.visits env path :=
  accepted.goals_cover_visits_with (fun _ h => by cases h) env path valid

theorem AcceptedBlock.visit_goals_hold_with {package : CheckedSnapshot}
    {summaries : List CalleeSummary} {retEnsures : LawExpr → List LawProp}
    {fnEnv : FnEnv} (hFits : FnFits fnEnv summaries)
    {facts : List LawProp} {flow : Flow} {out : Option (List LawProp)}
    (accepted : AcceptedBlock package summaries retEnsures facts flow out) (env : Env) (path : List Nat)
    (valid : FactsHold facts env) :
    ∀ event ∈ accepted.goalsAtVisitsWith fnEnv env path, FactsHold event.2 event.1.2 := by
  induction accepted generalizing env path with
  | ret _ | cont | unreachable => simp [AcceptedBlock.goalsAtVisitsWith]
  | bind next ih => exact ih _ _ (valid.bind _ _)
  | castWidth next ih => exact ih _ _ (valid.castWidth _ _ _ _)
  | floatBin next ih => exact ih _ _ (valid.floatBin _ _ _ _ _)
  | @callBind _ facts args _ _ id summary hMem hName hArity hFresh hPre next ih =>
    have hArgLen : (args.map (·.eval env)).length = summary.arity := by simp [hArity]
    have hPreHolds : ∀ p ∈ summary.preconditions,
        p.Holds (fun i => (args.map (·.eval env))[i]?.getD 0) := fun p hp =>
      (substituteCallPre_holds args env p).mp (entailed_sound _ _ env (hPre p hp) valid)
    obtain ⟨hResLt, hPost⟩ := hFits summary hMem (args.map (·.eval env)) hArgLen hPreHolds
    have hNextValid : FactsHold
        (.lt (.var id) (.const (2 ^ summary.resultWidth.bits)) ::
          summary.postconditions.map (substituteCallPost args id) ++ facts.map (filterAvoids id))
        (update env id (fnEnv summary.name (args.map (·.eval env)))) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hTail
      · dsimp [LawProp.Holds, LawExpr.eval, update]; simpa using hResLt
      · rcases List.mem_append.mp hTail with hPosts | hRetained
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hPosts
          exact (substituteCallPost_holds args id _ env q hFresh).mpr (hPost q hq)
        · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hRetained
          exact filterAvoids_sound id old env _ (valid old hOld)
    simpa [AcceptedBlock.goalsAtVisitsWith, hName] using ih _ _ hNextValid
  | branch yes no ihYes ihNo =>
    simp only [AcceptedBlock.goalsAtVisitsWith]
    split
    · rename_i h
      exact ihYes _ _ (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp h))
    · rename_i h
      exact ihNo _ _ (valid.cons (fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)))
  | ifJoin_none yes no _ ihYes ihNo =>
    simp only [AcceptedBlock.goalsAtVisitsWith]
    split
    · rename_i h
      exact ihYes _ _ (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp h))
    · rename_i h
      exact ihNo _ _ (valid.cons (fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)))
  | ifJoin_some yes no hJoin next ihYes ihNo ihNext =>
    intro event member
    simp only [AcceptedBlock.goalsAtVisitsWith] at member
    split at member
    · next h =>
      have hG := (LawProp.evalBool_eq_true_iff _ _).mp h
      rcases List.mem_append.mp member with hArm | hRest
      · exact ihYes _ _ (valid.cons hG) event hArm
      · split at hRest
        · next env' hCont =>
          obtain ⟨ys, hOutY, hValidY⟩ := (yes.traceSafe_and_cont_with hFits env (valid.cons hG)).2 env' hCont
          exact ihNext _ _ (joinFacts_sound _ _ _ hJoin env' (Or.inl ⟨ys, hOutY, hValidY⟩)) event hRest
        · cases hRest
    · next h =>
      have hNg : ∀ p, _ := fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)
      rcases List.mem_append.mp member with hArm | hRest
      · exact ihNo _ _ (valid.cons hNg) event hArm
      · split at hRest
        · next env' hCont =>
          obtain ⟨ns, hOutN, hValidN⟩ := (no.traceSafe_and_cont_with hFits env (valid.cons hNg)).2 env' hCont
          exact ihNext _ _ (joinFacts_sound _ _ _ hJoin env' (Or.inr ⟨ns, hOutN, hValidN⟩)) event hRest
        · cases hRest
  | obligations site proof next ih | assertion site proof next ih | application site proof next ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · exact site.sound env valid
    · exact ih _ _ (site.extend env valid) event later
  | @whileLoop facts _ guard modified invariants measure bodyFlow updates nextFlow outBody hSub hUpd hMeas hEntry body hPres next ihBody ihNext =>
    intro event member
    dsimp [AcceptedBlock.goalsAtVisitsWith] at member
    have hFrame : FactsHold (facts.map (filterAvoidsMany modified)) env := factsHold_filterAvoidsMany_entry valid (fun _ _ => rfl)
    have hInv : ∀ inv ∈ invariants, inv.Holds env := fun inv hi => entailed_sound _ inv env (hEntry inv hi) valid
    rcases List.mem_append.mp member with hLoopMem | hNextMem
    · have hW : ∀ fuel e, LawExpr.eval e measure + 1 ≤ fuel →
          (∀ inv ∈ invariants, inv.Holds e) → FactsHold (facts.map (filterAvoidsMany modified)) e →
          ∀ ev ∈ whileGoalsAtVisits guard (bodyFlow.runAuxWith fnEnv) (body.goalsAtVisitsWith fnEnv) updates fuel e path, FactsHold ev.2 ev.1.2 := by
        intro fuel
        induction fuel with
        | zero => intro _ hF; omega
        | succ f ihF =>
          intro e hF hI hFr ev hEv
          simp only [whileGoalsAtVisits] at hEv
          by_cases hG : LawProp.evalBool e guard = true
          · simp only [hG, ↓reduceIte] at hEv
            have hBV : FactsHold (guard :: (invariants ++ facts.map (filterAvoidsMany modified))) e := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hT
              · exact (LawProp.evalBool_eq_true_iff e _).mp hG
              · rcases List.mem_append.mp hT with h1 | h2
                · exact hI p h1
                · exact hFr p h2
            rcases List.mem_append.mp hEv with hBM | hRM
            · exact ihBody e (0 :: path) hBV ev hBM
            · cases hB : Flow.runAuxWith fnEnv e _ with
              | ret _ => rw [hB] at hRM; cases hRM
              | cont env1 =>
                rw [hB] at hRM
                obtain ⟨bodyOut, hOut, hV1⟩ := (body.traceSafe_and_cont_with hFits e hBV).2 env1 hB
                obtain ⟨hIP, hDec⟩ := hPres bodyOut hOut
                have hIN : ∀ inv ∈ invariants, inv.Holds (applyUpdates updates env1) := fun inv hm =>
                  (substituteProp_holds (updatesSubst _) env1 inv).mp (entailed_sound bodyOut _ env1 (hIP inv hm) hV1)
                have hFN : FactsHold (facts.map (filterAvoidsMany modified)) (applyUpdates updates env1) := by
                  apply factsHold_filterAvoidsMany hFr; intro i hi
                  rw [applyUpdates_eq_of_not_mem _ env1 i (fun hm => hi (of_decide_eq_true (List.all_eq_true.mp hUpd i hm)))]
                  exact Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB i (fun hm => hi (of_decide_eq_true (List.all_eq_true.mp hSub i hm)))
                have hML : LawExpr.eval (applyUpdates updates env1) measure < LawExpr.eval env1 measure := by
                  have := entailed_sound bodyOut _ env1 hDec hV1
                  simpa [LawProp.Holds, LawExpr.eval, applyUpdates, substituteExpr_eval] using this
                have hME : LawExpr.eval env1 measure = LawExpr.eval e measure := by
                  apply LawExpr.eval_congr_of_avoids; intro v hv
                  apply Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB v
                  intro hm; have := List.all_eq_true.mp hMeas v hm; rw [this] at hv; cases hv
                exact ihF _ (by omega) hIN hFN ev hRM
          · simp [Bool.eq_false_iff.mpr hG] at hEv
      exact hW _ env (Nat.le_refl _) hInv hFrame event hLoopMem
    · split at hNextMem
      · next env' hCont =>
        have hLC := whileLoop_cont_sound hSub hUpd hMeas (fun e he env1 hB => (body.traceSafe_and_cont_with hFits e he).2 env1 hB) hPres (measure.eval env + 1) env (Nat.le_refl _) hInv hFrame env' hCont
        exact ihNext env' (1 :: path) hLC event hNextMem
      · cases hNextMem
  | whileUnmeasured _ _ _ _ _ _ => intro _ h; cases h
  | @forRange facts _ idx lo hi modified invariants bodyFlow updates nextFlow outBody hIdx hSub hUpd hLo hHi hBound hEntry body hPres next ihBody ihNext =>
    intro event member
    dsimp [AcceptedBlock.goalsAtVisitsWith] at member
    let env0 := update env idx (lo.eval env)
    have hAgree0 : ∀ i, i ∉ (idx :: modified) → env0 i = env i := by
      intro i hi; simp only [List.mem_cons, not_or] at hi; simp [env0, update, hi.1]
    have hFrame0 : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) env0 := factsHold_filterAvoidsMany_entry valid hAgree0
    have hInv0 : ∀ inv ∈ invariants, inv.Holds env0 := fun inv hi => by
      have hSub0 := entailed_sound _ _ env (hEntry inv hi) valid
      rw [substituteProp_holds] at hSub0
      change inv.Holds (applyUpdates [(idx, lo)] env) at hSub0
      rw [applyUpdates_singleton] at hSub0
      exact hSub0
    have hLoEq : LawExpr.eval env0 lo = LawExpr.eval env lo := by
      apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree0 v; intro hm
      have := List.all_eq_true.mp hLo v hm; rw [this] at hv; cases hv
    have hHiEq : LawExpr.eval env0 hi = LawExpr.eval env hi := by
      apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree0 v; intro hm
      have := List.all_eq_true.mp hHi v hm; rw [this] at hv; cases hv
    have hBound0 : LawExpr.eval env lo ≤ LawExpr.eval env hi := entailed_sound _ _ env hBound valid
    have hIdx0 : env0 idx = LawExpr.eval env lo := by simp [env0, update]
    rcases List.mem_append.mp member with hLoopMem | hNextMem
    · have hF : ∀ steps e, e idx + steps = LawExpr.eval e hi → LawExpr.eval e lo ≤ e idx →
          (∀ inv ∈ invariants, inv.Holds e) → FactsHold (facts.map (filterAvoidsMany (idx :: modified))) e →
          ∀ ev ∈ forGoalsAtVisits idx (bodyFlow.runAuxWith fnEnv) (body.goalsAtVisitsWith fnEnv) updates steps e path, FactsHold ev.2 ev.1.2 := by
        intro steps
        induction steps with
        | zero => intro _ _ _ _ _ _ hEv; cases hEv
        | succ s ihS =>
          intro e hEnd hGe hI hFr ev hEv
          simp only [forGoalsAtVisits] at hEv
          have hBV : FactsHold (.lt (.var idx) hi :: .le lo (.var idx) :: (invariants ++ facts.map (filterAvoidsMany (idx :: modified)))) e := by
            intro p hp; rcases List.mem_cons.mp hp with rfl | hT1
            · dsimp [LawProp.Holds, LawExpr.eval]; omega
            · rcases List.mem_cons.mp hT1 with rfl | hT2
              · exact hGe
              · rcases List.mem_append.mp hT2 with h1 | h2
                · exact hI p h1
                · exact hFr p h2
          rcases List.mem_append.mp hEv with hBM | hRM
          · exact ihBody e (0 :: path) hBV ev hBM
          · cases hB : Flow.runAuxWith fnEnv e _ with
            | ret _ => rw [hB] at hRM; cases hRM
            | cont env1 =>
              rw [hB] at hRM
              obtain ⟨bodyOut, hOut, hV1⟩ := (body.traceSafe_and_cont_with hFits e hBV).2 env1 hB
              let nextEnv := applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env1
              have hIN : ∀ inv ∈ invariants, inv.Holds nextEnv := fun inv hm =>
                (substituteProp_holds (updatesSubst _) env1 inv).mp (entailed_sound bodyOut _ env1 (hPres bodyOut hOut inv hm) hV1)
              have hAgree : ∀ i, i ∉ (idx :: modified) → nextEnv i = e i := by
                intro i hiMem; simp only [List.mem_cons, not_or] at hiMem
                dsimp [nextEnv]; rw [applyUpdates_eq_of_not_mem ((idx, .add (.var idx) (.const 1)) :: updates) env1 i (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hiMem.1, fun hm => hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hUpd i hm))⟩)]
                exact Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB i (fun hm => hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hSub i hm)))
              have hFN : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) nextEnv := factsHold_filterAvoidsMany hFr hAgree
              have hE1Idx : env1 idx = e idx := Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB _ (fun hm => hIdx (of_decide_eq_true (List.all_eq_true.mp hSub _ hm)))
              have hIdxN : nextEnv idx = e idx + 1 := by dsimp [nextEnv, applyUpdates, argumentsEnv, updatesSubst]; simp [LawExpr.eval, hE1Idx]
              have hLoN : LawExpr.eval nextEnv lo = LawExpr.eval e lo := by
                apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree v; intro hm
                have := List.all_eq_true.mp hLo v hm; rw [this] at hv; cases hv
              have hHiN : LawExpr.eval nextEnv hi = LawExpr.eval e hi := by
                apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree v; intro hm
                have := List.all_eq_true.mp hHi v hm; rw [this] at hv; cases hv
              exact ihS nextEnv (by omega) (by omega) hIN hFN ev hRM
      exact hF _ env0 (by omega) (by omega) hInv0 hFrame0 event hLoopMem
    · split at hNextMem
      · next env' hCont =>
        have hLC := forRange_cont_sound hIdx hSub hUpd hLo hHi (fun e he env1 hB => (body.traceSafe_and_cont_with hFits e he).2 env1 hB) hPres _ env0 (by omega) (by omega) hInv0 hFrame0 env' hCont
        exact ihNext env' (1 :: path) hLC event hNextMem
      · cases hNextMem

theorem AcceptedBlock.visit_goals_hold {package : CheckedSnapshot}
    {retEnsures : LawExpr → List LawProp} {facts : List LawProp}
    {flow : Flow} {out : Option (List LawProp)}
    (accepted : AcceptedBlock package [] retEnsures facts flow out) (env : Env) (path : List Nat)
    (valid : FactsHold facts env) :
    ∀ event ∈ accepted.goalsAtVisits env path, FactsHold event.2 event.1.2 :=
  accepted.visit_goals_hold_with (fun _ h => by cases h) env path valid

theorem Accepted.every_visit_checked {package : CheckedSnapshot} {facts : List LawProp}
    {flow : Flow} (accepted : Accepted package facts flow) (env : Env)
    (valid : FactsHold facts env) :
    ∀ event ∈ flow.visits env [], ∃ observation ∈ accepted.goalsAtVisits env [],
      observation.1 = event ∧ FactsHold observation.2 event.2 := by
  intro event member
  obtain ⟨witness, found, agrees, holds⟩ :=
    ExecutionProofs.cover_visits Prod.fst (fun observation => FactsHold observation.2 observation.1.2)
      (accepted.goals_cover_visits env [] valid) (accepted.visit_goals_hold env [] valid) event member
  exact ⟨witness, found, agrees, agrees ▸ holds⟩

def Flow.preservesBelow (n : Nat) : Flow → Bool
  | .ret _ | .cont | .unreachable _ => true
  | .bind id _ next | .castWidth id _ _ _ next | .floatBin id _ _ _ _ next => decide (n ≤ id) && next.preservesBelow n
  | .callBind id _ _ next => decide (n ≤ id) && next.preservesBelow n
  | .branch _ yes no => yes.preservesBelow n && no.preservesBelow n
  | .ifJoin _ yes no next => yes.preservesBelow n && no.preservesBelow n && next.preservesBelow n
  | .whileLoop _ _ _ _ body updates next =>
    body.preservesBelow n && updates.all (fun p => decide (n ≤ p.1)) && next.preservesBelow n
  | .whileUnmeasured _ _ _ body updates next =>
    body.preservesBelow n && updates.all (fun p => decide (n ≤ p.1)) && next.preservesBelow n
  | .forRange idx _ _ _ _ body updates next =>
    decide (n ≤ idx) && body.preservesBelow n && updates.all (fun p => decide (n ≤ p.1)) && next.preservesBelow n
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next => next.preservesBelow n

theorem Flow.runAuxWith_preservesBelow (n : Nat) (flow : Flow) (fnEnv : FnEnv) (env env' : Env)
    (hPres : flow.preservesBelow n = true) (hCont : flow.runAuxWith fnEnv env = .cont env') :
    ∀ i < n, env' i = env i := by
  induction flow generalizing env env' with
  | ret _ => cases hCont
  | cont => cases hCont; intro i _; rfl
  | unreachable _ => cases hCont
  | bind id value next ih =>
    simp only [Flow.preservesBelow, Bool.and_eq_true, decide_eq_true_eq] at hPres
    intro i hi
    have hNext := ih (update env id (value.eval env)) env' hPres.2 hCont i hi
    rw [hNext, update]
    simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1)]
  | castWidth id src dst value next ih =>
    simp only [Flow.preservesBelow, Bool.and_eq_true, decide_eq_true_eq] at hPres
    intro i hi
    have hNext := ih (update env id ((value.eval env) % 2 ^ dst.bits)) env' hPres.2 hCont i hi
    rw [hNext, update]
    simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1)]
  | floatBin id kind op lhs rhs next ih =>
    simp only [Flow.preservesBelow, Bool.and_eq_true, decide_eq_true_eq] at hPres
    intro i hi
    have hNext := ih (update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env))) env' hPres.2 hCont i hi
    rw [hNext, update]
    simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1)]
  | callBind id callee args next ih =>
    simp only [Flow.preservesBelow, Bool.and_eq_true, decide_eq_true_eq] at hPres
    dsimp [Flow.runAuxWith] at hCont
    intro i hi
    have hNext := ih (update env id (fnEnv callee (args.map (·.eval env)))) env' hPres.2 hCont i hi
    rw [hNext, update]
    simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1)]
  | branch guard yes no ihYes ihNo =>
    simp only [Flow.preservesBelow, Bool.and_eq_true] at hPres
    dsimp [Flow.runAuxWith] at hCont
    split at hCont
    · exact ihYes env env' hPres.1 hCont
    · exact ihNo env env' hPres.2 hCont
  | ifJoin guard yes no next ihYes ihNo ihNext =>
    simp only [Flow.preservesBelow, Bool.and_eq_true] at hPres
    dsimp [Flow.runAuxWith] at hCont
    split at hCont
    · next envMid hArm =>
      split at hArm
      · intro i hi
        rw [ihNext envMid env' hPres.2 hCont i hi, ihYes env envMid hPres.1.1 hArm i hi]
      · intro i hi
        rw [ihNext envMid env' hPres.2 hCont i hi, ihNo env envMid hPres.1.2 hArm i hi]
    · cases hCont
  | obligations _ next ih | assertion _ _ next ih | application _ _ _ _ next ih =>
    exact ih env env' hPres hCont
  | whileLoop guard _ _ _ bodyFlow updates next ihBody ihNext =>
    simp only [Flow.preservesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hPres
    dsimp [Flow.runAuxWith] at hCont
    intro i hi
    split at hCont
    · next envMid hLoop =>
      rw [ihNext envMid env' hPres.2 hCont i hi]
      have hW : ∀ fuel e e', runWhileAux guard (bodyFlow.runAuxWith fnEnv) updates fuel e = .cont e' → e' i = e i := by
        intro fuel
        induction fuel with
        | zero => intro e e' h; cases h; rfl
        | succ f ihF =>
          intro e e' h
          simp only [runWhileAux] at h
          split at h
          · split at h
            · next e1 hB =>
              have hNotUpd : i ∉ updates.map Prod.fst := by
                intro hMem
                rcases List.mem_map.mp hMem with ⟨p, hp, rfl⟩
                have := hPres.1.2 p hp
                omega
              rw [ihF _ e' h, applyUpdates_eq_of_not_mem updates e1 i hNotUpd, ihBody e e1 hPres.1.1 hB i hi]
            · cases h
          · cases h; rfl
      exact hW _ env envMid hLoop
    · cases hCont
  | whileUnmeasured _ _ _ _ _ _ _ _ => cases hCont
  | forRange idx lo hi _ _ bodyFlow updates next ihBody ihNext =>
    simp only [Flow.preservesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hPres
    dsimp [Flow.runAuxWith] at hCont
    intro i hi
    split at hCont
    · next envMid hFor =>
      rw [ihNext envMid env' hPres.2 hCont i hi]
      have hF : ∀ steps e e', runForAux idx (bodyFlow.runAuxWith fnEnv) updates steps e = .cont e' → e' i = e i := by
        intro steps
        induction steps with
        | zero => intro e e' h; cases h; rfl
        | succ s ihS =>
          intro e e' h
          simp only [runForAux] at h
          split at h
          · next e1 hB =>
            have hNotUpd : i ∉ ((idx, .add (.var idx) (.const 1)) :: updates).map Prod.fst := by
              simp only [List.map_cons, List.mem_cons, not_or]
              refine ⟨by omega, fun hMem => ?_⟩
              rcases List.mem_map.mp hMem with ⟨p, hp, rfl⟩
              have := hPres.1.2 p hp
              omega
            rw [ihS _ e' h, applyUpdates_eq_of_not_mem _ e1 i hNotUpd, ihBody e e1 hPres.1.1.2 hB i hi]
          · cases h
      rw [hF _ (update env idx (lo.eval env)) envMid hFor, update]
      simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1.1.1)]
    · cases hCont

def fnRetEnsures (arity : Nat) (resultWidth : Width) (postconditions : List LawProp)
    (val : LawExpr) : List LawProp :=
  .lt val (.const (2 ^ resultWidth.bits)) ::
    postconditions.map (substituteProp (fun i => if i < arity then .var i else val))

def Flow.hasNoUnmeasured : Flow → Bool
  | .ret _ | .cont | .unreachable _ => true
  | .bind _ _ next | .castWidth _ _ _ _ next | .floatBin _ _ _ _ _ next
  | .callBind _ _ _ next | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next =>
    next.hasNoUnmeasured
  | .branch _ yes no => yes.hasNoUnmeasured && no.hasNoUnmeasured
  | .ifJoin _ yes no next => yes.hasNoUnmeasured && no.hasNoUnmeasured && next.hasNoUnmeasured
  | .whileLoop _ _ _ _ body _ next | .forRange _ _ _ _ _ body _ next =>
    body.hasNoUnmeasured && next.hasNoUnmeasured
  | .whileUnmeasured _ _ _ _ _ _ => false

theorem AcceptedBlock.ret_holds_with {package : CheckedSnapshot}
    {summaries : List CalleeSummary} {arity : Nat} {resultWidth : Width}
    {postconditions : List LawProp} {fnEnv : FnEnv} (hFits : FnFits fnEnv summaries)
    {facts : List LawProp} {flow : Flow} {out : Option (List LawProp)}
    (accepted : AcceptedBlock package summaries (fnRetEnsures arity resultWidth postconditions) facts flow out)
    (env : Env) (hPres : flow.preservesBelow arity = true)
    (hNoUnm : flow.hasNoUnmeasured = true) (valid : FactsHold facts env)
    {v : Nat} (hRet : flow.runAuxWith fnEnv env = .ret v) :
    v < 2 ^ resultWidth.bits ∧
      ∀ q ∈ postconditions, q.Holds (fun i => if i < arity then env i else v) := by
  induction accepted generalizing env with
  | @ret _ value hEns =>
    dsimp [Flow.runAuxWith] at hRet
    cases hRet
    constructor
    · have hLt := entailed_sound _ _ env (hEns _ (List.mem_cons_self ..)) valid
      simpa [LawProp.Holds, LawExpr.eval] using hLt
    · intro q hq
      have hQ := entailed_sound _ _ env
        (hEns _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))) valid
      rw [substituteProp_holds] at hQ
      have hEnv : argumentsEnv (fun i => if i < arity then LawExpr.var i else value) env =
          fun i => if i < arity then env i else LawExpr.eval env value := by
        funext i
        dsimp [argumentsEnv]
        split <;> rfl
      simpa [hEnv] using hQ
  | cont => cases hRet
  | unreachable hPrv => exact False.elim (entailed_sound _ .ff env hPrv valid)
  | bind next ih =>
    rename_i value nextFlow outBind facts id
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true, decide_eq_true_eq] at hPres hNoUnm
    have hRes := ih (update env id (value.eval env)) hPres.2 hNoUnm (valid.bind _ _) hRet
    refine ⟨hRes.1, fun q hq => ?_⟩
    have hEq : (fun i => if i < arity then update env id (value.eval env) i else v) =
        (fun i => if i < arity then env i else v) := by
      funext i
      split
      · next hi => simp [update, Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1)]
      · rfl
    simpa [hEq] using hRes.2 q hq
  | @castWidth facts nextFlow outBind id src dst value next ih =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true, decide_eq_true_eq] at hPres hNoUnm
    have hRes := ih (update env id ((value.eval env) % 2 ^ dst.bits)) hPres.2 hNoUnm (valid.castWidth _ _ _ _) hRet
    refine ⟨hRes.1, fun q hq => ?_⟩
    have hEq : (fun i => if i < arity then update env id ((value.eval env) % 2 ^ dst.bits) i else v) =
        (fun i => if i < arity then env i else v) := by
      funext i
      split
      · next hi => simp [update, Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1)]
      · rfl
    simpa [hEq] using hRes.2 q hq
  | @floatBin facts nextFlow outBind id kind op lhs rhs next ih =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true, decide_eq_true_eq] at hPres hNoUnm
    have hRes := ih (update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env))) hPres.2 hNoUnm (valid.floatBin _ _ _ _ _) hRet
    refine ⟨hRes.1, fun q hq => ?_⟩
    have hEq : (fun i => if i < arity then update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env)) i else v) =
        (fun i => if i < arity then env i else v) := by
      funext i
      split
      · next hi => simp [update, Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1)]
      · rfl
    simpa [hEq] using hRes.2 q hq
  | @callBind _ facts args _ _ id summary hMem hName hArity hFresh hPre next ih =>
    simp only [Flow.preservesBelow, Bool.and_eq_true, decide_eq_true_eq] at hPres
    have hArgLen : (args.map (·.eval env)).length = summary.arity := by simp [hArity]
    have hPreHolds : ∀ p ∈ summary.preconditions,
        p.Holds (fun i => (args.map (·.eval env))[i]?.getD 0) := fun p hp =>
      (substituteCallPre_holds args env p).mp (entailed_sound _ _ env (hPre p hp) valid)
    obtain ⟨hResLt, hPost⟩ := hFits summary hMem (args.map (·.eval env)) hArgLen hPreHolds
    have hNextValid : FactsHold
        (.lt (.var id) (.const (2 ^ summary.resultWidth.bits)) ::
          summary.postconditions.map (substituteCallPost args id) ++ facts.map (filterAvoids id))
        (update env id (fnEnv summary.name (args.map (·.eval env)))) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hTail
      · dsimp [LawProp.Holds, LawExpr.eval, update]; simpa using hResLt
      · rcases List.mem_append.mp hTail with hPosts | hRetained
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hPosts
          exact (substituteCallPost_holds args id _ env q hFresh).mpr (hPost q hq)
        · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hRetained
          exact filterAvoids_sound id old env _ (valid old hOld)
    dsimp [Flow.runAuxWith] at hRet
    rw [← hName] at hRet
    simp only [Flow.hasNoUnmeasured] at hNoUnm
    have hRes := ih _ hPres.2 hNoUnm hNextValid hRet
    refine ⟨hRes.1, fun q hq => ?_⟩
    have hEq : (fun i => if i < arity then update env id (fnEnv summary.name (args.map (·.eval env))) i else v) =
        (fun i => if i < arity then env i else v) := by
      funext i
      split
      · next hi => simp [update, Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1)]
      · rfl
    simpa [hEq] using hRes.2 q hq
  | branch yes no ihYes ihNo =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true] at hPres hNoUnm
    dsimp [Flow.runAuxWith] at hRet
    split at hRet
    · next hBool =>
      exact ihYes env hPres.1 hNoUnm.1 (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp hBool)) hRet
    · next hBool =>
      exact ihNo env hPres.2 hNoUnm.2 (valid.cons (fun hp => hBool ((LawProp.evalBool_eq_true_iff _ _).mpr hp))) hRet
  | ifJoin_none yes no hJoin ihYes ihNo =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true] at hPres hNoUnm
    dsimp [Flow.runAuxWith] at hRet
    split at hRet
    · next envMid hArm =>
      split at hArm
      · next hG =>
        have hG' := (LawProp.evalBool_eq_true_iff _ _).mp hG
        obtain ⟨ys, hOutY, _⟩ := (yes.traceSafe_and_cont_with hFits env (valid.cons hG')).2 envMid hArm
        exact False.elim (joinFacts_not_none_left hOutY hJoin)
      · next hG =>
        have hNg : ∀ p, _ := fun hp => hG ((LawProp.evalBool_eq_true_iff _ _).mpr hp)
        obtain ⟨ns, hOutN, _⟩ := (no.traceSafe_and_cont_with hFits env (valid.cons hNg)).2 envMid hArm
        exact False.elim (joinFacts_not_none_right hOutN hJoin)
    · next vRet hArm =>
      cases hRet
      split at hArm
      · next hG =>
        exact ihYes env hPres.1.1 hNoUnm.1.1 (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp hG)) hArm
      · next hG =>
        exact ihNo env hPres.1.2 hNoUnm.1.2 (valid.cons (fun hp => hG ((LawProp.evalBool_eq_true_iff _ _).mpr hp))) hArm
  | ifJoin_some yes no hJoin next ihYes ihNo ihNext =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true] at hPres hNoUnm
    dsimp [Flow.runAuxWith] at hRet
    split at hRet
    · next envMid hArm =>
      split at hArm
      · next hG =>
        have hG' := (LawProp.evalBool_eq_true_iff _ _).mp hG
        obtain ⟨ys, hOutY, hValidY⟩ := (yes.traceSafe_and_cont_with hFits env (valid.cons hG')).2 envMid hArm
        have hRes := ihNext envMid hPres.2 hNoUnm.2 (joinFacts_sound _ _ _ hJoin envMid (Or.inl ⟨ys, hOutY, hValidY⟩)) hRet
        refine ⟨hRes.1, fun q hq => ?_⟩
        have hEq : (fun i => if i < arity then envMid i else v) = (fun i => if i < arity then env i else v) := by
          funext i
          split
          · next hi => exact Flow.runAuxWith_preservesBelow arity _ fnEnv env envMid hPres.1.1 hArm i hi
          · rfl
        simpa [hEq] using hRes.2 q hq
      · next hG =>
        have hNg : ∀ p, _ := fun hp => hG ((LawProp.evalBool_eq_true_iff _ _).mpr hp)
        obtain ⟨ns, hOutN, hValidN⟩ := (no.traceSafe_and_cont_with hFits env (valid.cons hNg)).2 envMid hArm
        have hRes := ihNext envMid hPres.2 hNoUnm.2 (joinFacts_sound _ _ _ hJoin envMid (Or.inr ⟨ns, hOutN, hValidN⟩)) hRet
        refine ⟨hRes.1, fun q hq => ?_⟩
        have hEq : (fun i => if i < arity then envMid i else v) = (fun i => if i < arity then env i else v) := by
          funext i
          split
          · next hi => exact Flow.runAuxWith_preservesBelow arity _ fnEnv env envMid hPres.1.2 hArm i hi
          · rfl
        simpa [hEq] using hRes.2 q hq
    · next vRet hArm =>
      cases hRet
      split at hArm
      · next hG => exact ihYes env hPres.1.1 hNoUnm.1.1 (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp hG)) hArm
      · next hG => exact ihNo env hPres.1.2 hNoUnm.1.2 (valid.cons (fun hp => hG ((LawProp.evalBool_eq_true_iff _ _).mpr hp))) hArm
  | obligations site _ next ih | assertion site _ next ih | application site _ next ih =>
    exact ih env hPres hNoUnm (site.extend env valid) hRet
  | @whileLoop facts _ guard modified invariants measure bodyFlow updates nextFlow outBody hSub hUpd hMeas hEntry body hPresBody next ihBody ihNext =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hPres hNoUnm
    dsimp [Flow.runAuxWith] at hRet
    have hFrame : FactsHold (facts.map (filterAvoidsMany modified)) env := factsHold_filterAvoidsMany_entry valid (fun _ _ => rfl)
    have hInv : ∀ inv ∈ invariants, inv.Holds env := fun inv hi => entailed_sound _ inv env (hEntry inv hi) valid
    split at hRet
    · next envMid hLoop =>
      have hLC := whileLoop_cont_sound hSub hUpd hMeas (fun e he env1 hB => (body.traceSafe_and_cont_with hFits e he).2 env1 hB) hPresBody (measure.eval env + 1) env (Nat.le_refl _) hInv hFrame envMid hLoop
      have hRes := ihNext envMid hPres.2 hNoUnm.2 hLC hRet
      refine ⟨hRes.1, fun q hq => ?_⟩
      have hEq : (fun i => if i < arity then envMid i else v) = (fun i => if i < arity then env i else v) := by
        funext i; split
        · next hi =>
          have hW : ∀ fuel e e', runWhileAux guard (bodyFlow.runAuxWith fnEnv) updates fuel e = .cont e' → e' i = e i := by
            intro fuel; induction fuel with
            | zero => intro e e' h; cases h; rfl
            | succ f ihF =>
              intro e e' h; simp only [runWhileAux] at h; split at h
              · split at h
                · next e1 hB =>
                  rw [ihF _ e' h, applyUpdates_eq_of_not_mem _ e1 i (fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩; have := hPres.1.2 p hp; omega), Flow.runAuxWith_preservesBelow _ _ fnEnv e e1 hPres.1.1 hB i hi]
                · cases h
              · cases h; rfl
          exact hW _ env envMid hLoop
        · rfl
      simpa [hEq] using hRes.2 q hq
    · next vRet hLoop =>
      cases hRet
      have hW : ∀ fuel e, LawExpr.eval e measure + 1 ≤ fuel →
          (∀ inv ∈ invariants, inv.Holds e) → FactsHold (facts.map (filterAvoidsMany modified)) e →
          (∀ i < arity, e i = env i) →
          runWhileAux guard (bodyFlow.runAuxWith fnEnv) updates fuel e = .ret v →
          v < 2 ^ resultWidth.bits ∧ ∀ q ∈ postconditions, q.Holds (fun i => if i < arity then env i else v) := by
        intro fuel; induction fuel with
        | zero => intro _ hF; omega
        | succ f ihF =>
          intro e hF hI hFr hAgree hR
          simp only [runWhileAux] at hR
          by_cases hG : LawProp.evalBool e guard = true
          · simp only [hG, ↓reduceIte] at hR
            have hBV : FactsHold (guard :: (invariants ++ facts.map (filterAvoidsMany modified))) e := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hT
              · exact (LawProp.evalBool_eq_true_iff e _).mp hG
              · rcases List.mem_append.mp hT with h1 | h2
                · exact hI p h1
                · exact hFr p h2
            cases hB : bodyFlow.runAuxWith fnEnv e with
            | ret v1 =>
              rw [hB] at hR; cases hR
              have hRes := ihBody e hPres.1.1 hNoUnm.1 hBV hB
              have hEq : (fun i => if i < arity then e i else v) = (fun i => if i < arity then env i else v) := by
                funext i; split
                · next hi => exact hAgree i hi
                · rfl
              simpa [hEq] using hRes
            | cont env1 =>
              rw [hB] at hR
              obtain ⟨bodyOut, hOut, hV1⟩ := (body.traceSafe_and_cont_with hFits e hBV).2 env1 hB
              obtain ⟨hIP, hDec⟩ := hPresBody bodyOut hOut
              have hIN : ∀ inv ∈ invariants, inv.Holds (applyUpdates updates env1) := fun inv hm =>
                (substituteProp_holds (updatesSubst _) env1 inv).mp (entailed_sound bodyOut _ env1 (hIP inv hm) hV1)
              have hFN : FactsHold (facts.map (filterAvoidsMany modified)) (applyUpdates updates env1) := by
                apply factsHold_filterAvoidsMany hFr; intro i hi
                rw [applyUpdates_eq_of_not_mem _ env1 i (fun hm => hi (of_decide_eq_true (List.all_eq_true.mp hUpd i hm)))]
                exact Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB i (fun hm => hi (of_decide_eq_true (List.all_eq_true.mp hSub i hm)))
              have hML : LawExpr.eval (applyUpdates updates env1) measure < LawExpr.eval env1 measure := by
                have := entailed_sound bodyOut _ env1 hDec hV1
                simpa [LawProp.Holds, LawExpr.eval, applyUpdates, substituteExpr_eval] using this
              have hME : LawExpr.eval env1 measure = LawExpr.eval e measure := by
                apply LawExpr.eval_congr_of_avoids; intro v hv
                apply Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB v
                intro hm; have := List.all_eq_true.mp hMeas v hm; rw [this] at hv; cases hv
              have hAgreeN : ∀ i < arity, applyUpdates updates env1 i = env i := by
                intro i hi
                rw [applyUpdates_eq_of_not_mem _ env1 i (fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩; have := hPres.1.2 p hp; omega)]
                rw [Flow.runAuxWith_preservesBelow _ _ fnEnv e env1 hPres.1.1 hB i hi, hAgree i hi]
              exact ihF _ (by omega) hIN hFN hAgreeN hR
          · simp [Bool.eq_false_iff.mpr hG] at hR
      exact hW _ env (Nat.le_refl _) hInv hFrame (fun _ _ => rfl) hLoop
  | whileUnmeasured _ _ _ _ _ _ => cases hNoUnm
  | @forRange facts _ idx lo hi modified invariants bodyFlow updates nextFlow outBody hIdx hSub hUpd hLo hHi hBound hEntry body hPresBody next ihBody ihNext =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hPres hNoUnm
    dsimp [Flow.runAuxWith] at hRet
    let env0 := update env idx (lo.eval env)
    have hAgree0 : ∀ i, i ∉ (idx :: modified) → env0 i = env i := by
      intro i hi; simp only [List.mem_cons, not_or] at hi; simp [env0, update, hi.1]
    have hFrame0 : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) env0 := factsHold_filterAvoidsMany_entry valid hAgree0
    have hInv0 : ∀ inv ∈ invariants, inv.Holds env0 := fun inv hi => by
      have hSub0 := entailed_sound _ _ env (hEntry inv hi) valid
      rw [substituteProp_holds] at hSub0
      change inv.Holds (applyUpdates [(idx, lo)] env) at hSub0
      rw [applyUpdates_singleton] at hSub0
      exact hSub0
    have hLoEq : LawExpr.eval env0 lo = LawExpr.eval env lo := by
      apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree0 v; intro hm
      have := List.all_eq_true.mp hLo v hm; rw [this] at hv; cases hv
    have hHiEq : LawExpr.eval env0 hi = LawExpr.eval env hi := by
      apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree0 v; intro hm
      have := List.all_eq_true.mp hHi v hm; rw [this] at hv; cases hv
    have hBound0 : LawExpr.eval env lo ≤ LawExpr.eval env hi := entailed_sound _ _ env hBound valid
    have hIdx0 : env0 idx = LawExpr.eval env lo := by simp [env0, update]
    split at hRet
    · next envMid hFor =>
      have hLC := forRange_cont_sound hIdx hSub hUpd hLo hHi (fun e he env1 hB => (body.traceSafe_and_cont_with hFits e he).2 env1 hB) hPresBody _ env0 (by omega) (by omega) hInv0 hFrame0 envMid hFor
      have hRes := ihNext envMid hPres.2 hNoUnm.2 hLC hRet
      refine ⟨hRes.1, fun q hq => ?_⟩
      have hEq : (fun i => if i < arity then envMid i else v) = (fun i => if i < arity then env i else v) := by
        funext i; split
        · next hi =>
          have hF : ∀ steps e e', runForAux idx (bodyFlow.runAuxWith fnEnv) updates steps e = .cont e' → e' i = e i := by
            intro steps; induction steps with
            | zero => intro e e' h; cases h; rfl
            | succ s ihS =>
              intro e e' h; simp only [runForAux] at h; split at h
              · next e1 hB =>
                have hNotUpd : i ∉ ((idx, LawExpr.add (.var idx) (.const 1)) :: updates).map Prod.fst := by
                  simp only [List.map_cons, List.mem_cons, not_or]
                  refine ⟨by omega, fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩; have := hPres.1.2 p hp; omega⟩
                rw [ihS _ e' h, applyUpdates_eq_of_not_mem _ e1 i hNotUpd, Flow.runAuxWith_preservesBelow _ _ fnEnv e e1 hPres.1.1.2 hB i hi]
              · cases h
          rw [hF _ env0 envMid hFor]; simp [env0, update, Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1.1.1)]
        · rfl
      simpa [hEq] using hRes.2 q hq
    · next vRet hFor =>
      cases hRet
      have hF : ∀ steps e, e idx + steps = LawExpr.eval e hi → LawExpr.eval e lo ≤ e idx →
          (∀ inv ∈ invariants, inv.Holds e) → FactsHold (facts.map (filterAvoidsMany (idx :: modified))) e →
          (∀ i < arity, e i = env i) →
          runForAux idx (bodyFlow.runAuxWith fnEnv) updates steps e = .ret v →
          v < 2 ^ resultWidth.bits ∧ ∀ q ∈ postconditions, q.Holds (fun i => if i < arity then env i else v) := by
        intro steps; induction steps with
        | zero => intro _ _ _ _ _ _ hR; cases hR
        | succ s ihS =>
          intro e hEnd hGe hI hFr hAgree hR
          simp only [runForAux] at hR
          have hBV : FactsHold (.lt (.var idx) hi :: .le lo (.var idx) :: (invariants ++ facts.map (filterAvoidsMany (idx :: modified)))) e := by
            intro p hp; rcases List.mem_cons.mp hp with rfl | hT1
            · dsimp [LawProp.Holds, LawExpr.eval]; omega
            · rcases List.mem_cons.mp hT1 with rfl | hT2
              · exact hGe
              · rcases List.mem_append.mp hT2 with h1 | h2
                · exact hI p h1
                · exact hFr p h2
          cases hB : bodyFlow.runAuxWith fnEnv e with
          | ret v1 =>
            rw [hB] at hR; cases hR
            have hRes := ihBody e hPres.1.1.2 hNoUnm.1 hBV hB
            have hEq : (fun i => if i < arity then e i else v) = (fun i => if i < arity then env i else v) := by
              funext i; split
              · next hi => exact hAgree i hi
              · rfl
            simpa [hEq] using hRes
          | cont env1 =>
            rw [hB] at hR
            obtain ⟨bodyOut, hOut, hV1⟩ := (body.traceSafe_and_cont_with hFits e hBV).2 env1 hB
            let nextEnv := applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env1
            have hIN : ∀ inv ∈ invariants, inv.Holds nextEnv := fun inv hm =>
              (substituteProp_holds (updatesSubst _) env1 inv).mp (entailed_sound bodyOut _ env1 (hPresBody bodyOut hOut inv hm) hV1)
            have hAgreeE : ∀ i, i ∉ (idx :: modified) → nextEnv i = e i := by
              intro i hiMem; simp only [List.mem_cons, not_or] at hiMem
              dsimp [nextEnv]; rw [applyUpdates_eq_of_not_mem ((idx, .add (.var idx) (.const 1)) :: updates) env1 i (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hiMem.1, fun hm => hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hUpd i hm))⟩)]
              exact Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB i (fun hm => hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hSub i hm)))
            have hFN : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) nextEnv := factsHold_filterAvoidsMany hFr hAgreeE
            have hE1Idx : env1 idx = e idx := Flow.runAuxWith_preserves_unassigned _ fnEnv e env1 hB _ (fun hm => hIdx (of_decide_eq_true (List.all_eq_true.mp hSub _ hm)))
            have hIdxN : nextEnv idx = e idx + 1 := by dsimp [nextEnv, applyUpdates, argumentsEnv, updatesSubst]; simp [LawExpr.eval, hE1Idx]
            have hLoN : LawExpr.eval nextEnv lo = LawExpr.eval e lo := by
              apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgreeE v; intro hm
              have := List.all_eq_true.mp hLo v hm; rw [this] at hv; cases hv
            have hHiN : LawExpr.eval nextEnv hi = LawExpr.eval e hi := by
              apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgreeE v; intro hm
              have := List.all_eq_true.mp hHi v hm; rw [this] at hv; cases hv
            have hAgreeN : ∀ i < arity, nextEnv i = env i := by
              intro i hi
              have hNotUpd : i ∉ ((idx, LawExpr.add (.var idx) (.const 1)) :: updates).map Prod.fst := by
                simp only [List.map_cons, List.mem_cons, not_or]
                refine ⟨by omega, fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩; have := hPres.1.2 p hp; omega⟩
              dsimp [nextEnv]
              rw [applyUpdates_eq_of_not_mem _ env1 i hNotUpd, Flow.runAuxWith_preservesBelow _ _ fnEnv e env1 hPres.1.1.2 hB i hi, hAgree i hi]
            exact ihS nextEnv (by omega) (by omega) hIN hFN hAgreeN hR
      exact hF _ env0 (by omega) (by omega) hInv0 hFrame0 (fun i hi => by simp [env0, update, Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1.1.1)]) hFor

structure VerifiedFn where
  name : String
  params : List Parameter
  resultWidth : Width
  preconditions : List LawProp
  postconditions : List LawProp
  measure : Option LawExpr
  flow : Flow

def VerifiedFn.summary (f : VerifiedFn) : CalleeSummary :=
  { name := f.name
    arity := f.params.length
    resultWidth := f.resultWidth
    preconditions := f.preconditions
    postconditions := f.postconditions }

def substituteCallExpr (args : List LawExpr) (e : LawExpr) : LawExpr :=
  substituteExpr (fun i => args[i]?.getD (.const 0)) e

theorem substituteCallExpr_eval (args : List LawExpr) (env : Env) (e : LawExpr) :
    (substituteCallExpr args e).eval env =
      e.eval (fun i => (args.map (·.eval env))[i]?.getD 0) := by
  unfold substituteCallExpr
  rw [substituteExpr_eval]
  have hEq : argumentsEnv (fun i => args[i]?.getD (.const 0)) env =
      fun i => (args.map (·.eval env))[i]?.getD 0 := by
    funext i
    dsimp [argumentsEnv]
    cases h : args[i]? with
    | none => simp [List.getElem?_eq_none_iff.mp h, LawExpr.eval]
    | some ex => simp [List.getElem?_map, h]
  rw [hEq]

def Flow.selfCallsGuardedAux (fName : String) (m0Slot : Nat) (measure : LawExpr)
    (armed : List LawProp) : Flow → Bool
  | .ret _ | .cont | .unreachable _ => true
  | .bind _ _ next | .castWidth _ _ _ _ next | .floatBin _ _ _ _ _ next =>
    next.selfCallsGuardedAux fName m0Slot measure []
  | .callBind _ callee args next =>
    (callee != fName || armed.contains (LawProp.lt (substituteCallExpr args measure) (LawExpr.var m0Slot))) &&
      next.selfCallsGuardedAux fName m0Slot measure []
  | .branch _ yes no =>
    yes.selfCallsGuardedAux fName m0Slot measure [] && no.selfCallsGuardedAux fName m0Slot measure []
  | .ifJoin _ yes no next =>
    yes.selfCallsGuardedAux fName m0Slot measure [] &&
      no.selfCallsGuardedAux fName m0Slot measure [] &&
      next.selfCallsGuardedAux fName m0Slot measure []
  | .whileLoop _ _ _ _ body _ next | .whileUnmeasured _ _ _ body _ next
  | .forRange _ _ _ _ _ body _ next =>
    body.selfCallsGuardedAux fName m0Slot measure [] &&
      next.selfCallsGuardedAux fName m0Slot measure []
  | .obligations goals next => next.selfCallsGuardedAux fName m0Slot measure goals
  | .assertion _ _ next | .application _ _ _ _ next =>
    next.selfCallsGuardedAux fName m0Slot measure []

abbrev Flow.selfCallsGuarded (fName : String) (m0Slot : Nat) (measure : LawExpr) (flow : Flow) : Bool :=
  flow.selfCallsGuardedAux fName m0Slot measure []

def evalRecFn (baseFnEnv : FnEnv) (fName : String) (fBody : Flow) : Nat → List Nat → Nat
  | 0, _ => 0
  | fuel + 1, argVals =>
    let recEnv : FnEnv := fun name args =>
      if name = fName then evalRecFn baseFnEnv fName fBody fuel args else baseFnEnv name args
    match fBody.runAuxWith recEnv (fun i => argVals[i]?.getD 0) with
    | .ret v => v
    | .cont _ => 0

def VerifiedFn.semantics (baseFnEnv : FnEnv) (f : VerifiedFn) (argVals : List Nat) : Nat :=
  match f.measure with
  | none =>
    match f.flow.runAuxWith baseFnEnv (fun i => argVals[i]?.getD 0) with
    | .ret v => v
    | .cont _ => 0
  | some m =>
    evalRecFn baseFnEnv f.name f.flow (m.eval (fun i => argVals[i]?.getD 0) + 1) argVals

def extendFnEnv (baseFnEnv : FnEnv) (f : VerifiedFn) : FnEnv :=
  fun name argVals => if name = f.name then f.semantics baseFnEnv argVals else baseFnEnv name argVals

theorem VerifiedFn.nonrec_fits {package : CheckedSnapshot} {prior : List CalleeSummary}
    {baseFnEnv : FnEnv} (hPrior : FnFits baseFnEnv prior) (f : VerifiedFn)
    (hNoRec : f.measure = none)
    (hFreshName : f.name ∉ prior.map (·.name))
    (hPres : f.flow.preservesBelow f.params.length = true)
    (hNoUnm : f.flow.hasNoUnmeasured = true)
    (accepted : AcceptedBlock package prior (fnRetEnsures f.params.length f.resultWidth f.postconditions)
      f.preconditions f.flow none) :
    FnFits (extendFnEnv baseFnEnv f) (f.summary :: prior) := by
  intro s hs argVals hLen hPre
  rcases List.mem_cons.mp hs with rfl | hOld
  · have hEntryValid : FactsHold f.preconditions (fun i => argVals[i]?.getD 0) := hPre
    have hNotCont : ∀ env', f.flow.runAuxWith baseFnEnv (fun i => argVals[i]?.getD 0) = .cont env' → False := by
      intro env' hCont
      obtain ⟨_, hSome, _⟩ := (accepted.traceSafe_and_cont_with hPrior _ hEntryValid).2 env' hCont
      cases hSome
    dsimp [extendFnEnv, VerifiedFn.semantics, VerifiedFn.summary]
    rw [hNoRec]
    simp only [↓reduceIte]
    cases hRun : f.flow.runAuxWith baseFnEnv (fun i => argVals[i]?.getD 0) with
    | cont env' => exact False.elim (hNotCont env' hRun)
    | ret v =>
      dsimp [VerifiedFn.summary] at hLen ⊢
      have hRes := accepted.ret_holds_with hPrior _ hPres hNoUnm hEntryValid hRun
      exact ⟨hRes.1, fun q hq => by
        simpa [hLen] using hRes.2 q hq⟩
  · have hNe : s.name ≠ f.name := fun hEq => hFreshName (hEq ▸ List.mem_map_of_mem hOld)
    simpa [extendFnEnv, hNe] using hPrior s hOld argVals hLen hPre

theorem AcceptedBlock.ret_holds_rec {package : CheckedSnapshot}
    {prior : List CalleeSummary} {f : VerifiedFn} {m : LawExpr} {m0Val : Nat}
    {baseFnEnv recEnv1 recEnv2 : FnEnv}
    (hFreshName : f.name ∉ prior.map (·.name))
    (hPrior : FnFits baseFnEnv prior)
    (hAgreePrior : ∀ name args, name ≠ f.name → recEnv1 name args = baseFnEnv name args ∧ recEnv2 name args = baseFnEnv name args)
    (hSelfFits : ∀ argVals, argVals.length = f.params.length →
      (∀ p ∈ f.preconditions, p.Holds (fun i => argVals[i]?.getD 0)) →
      m.eval (fun i => argVals[i]?.getD 0) < m0Val →
      recEnv1 f.name argVals = recEnv2 f.name argVals ∧
      recEnv1 f.name argVals < 2 ^ f.resultWidth.bits ∧
      ∀ q ∈ f.postconditions, q.Holds (fun i => if i < argVals.length then argVals[i]?.getD 0 else recEnv1 f.name argVals))
    {facts : List LawProp} {flow : Flow} {out : Option (List LawProp)}
    (accepted : AcceptedBlock package (f.summary :: prior)
      (fnRetEnsures f.params.length f.resultWidth f.postconditions) facts flow out)
    (env : Env) (armed : List LawProp)
    (hPres : flow.preservesBelow f.params.length = true)
    (hM0 : env (f.params.length + 1) = m0Val)
    (hPresM0 : flow.preservesBelow (f.params.length + 2) = true)
    (hNoUnm : flow.hasNoUnmeasured = true)
    (hSelf : flow.selfCallsGuardedAux f.name (f.params.length + 1) m armed = true)
    (hArmed : ∀ g ∈ armed, g.Holds env)
    (valid : FactsHold facts env) :
    (∀ env', flow.runAuxWith recEnv1 env = .cont env' →
      flow.runAuxWith recEnv2 env = .cont env' ∧ ∃ outFacts, out = some outFacts ∧ FactsHold outFacts env') ∧
    (∀ v, flow.runAuxWith recEnv1 env = .ret v →
      flow.runAuxWith recEnv2 env = .ret v ∧
      v < 2 ^ f.resultWidth.bits ∧
      ∀ q ∈ f.postconditions, q.Holds (fun i => if i < f.params.length then env i else v)) := by
  induction accepted generalizing env armed with
  | @ret _ value hEns =>
    refine ⟨fun _ h => by simp [Flow.runAuxWith] at h, fun v hRet => ?_⟩
    dsimp [Flow.runAuxWith] at hRet ⊢
    cases hRet
    refine ⟨rfl, ?_, ?_⟩
    · have hLt := entailed_sound _ _ env (hEns _ (List.mem_cons_self ..)) valid
      simpa [LawProp.Holds, LawExpr.eval] using hLt
    · intro q hq
      have hQ := entailed_sound _ _ env
        (hEns _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))) valid
      rw [substituteProp_holds] at hQ
      have hEnv : argumentsEnv (fun i => if i < f.params.length then LawExpr.var i else value) env =
          fun i => if i < f.params.length then env i else LawExpr.eval env value := by
        funext i; dsimp [argumentsEnv]; split <;> rfl
      simpa [hEnv] using hQ
  | cont =>
    exact ⟨fun _ h => by simp [Flow.runAuxWith] at h; subst h; exact ⟨rfl, _, rfl, valid⟩,
      fun _ h => by simp [Flow.runAuxWith] at h⟩
  | unreachable hPrv =>
    exact False.elim (entailed_sound _ .ff env hPrv valid)
  | bind next ih =>
    rename_i value nextFlow outBind facts id
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true, decide_eq_true_eq] at hPres hPresM0 hNoUnm
    have hM0Next : update env id (value.eval env) (f.params.length + 1) = m0Val := by
      rw [update]; simp [show f.params.length + 1 ≠ id by omega, hM0]
    have hNext := ih (update env id (value.eval env)) [] hPres.2 hM0Next hPresM0.2 hNoUnm hSelf (fun _ h => by cases h) (valid.bind _ _)
    refine ⟨hNext.1, fun v hRet => ?_⟩
    obtain ⟨hEq, hLt, hPost⟩ := hNext.2 v hRet
    refine ⟨hEq, hLt, fun q hq => ?_⟩
    have hEnvEq : (fun i => if i < f.params.length then update env id (value.eval env) i else v) =
        (fun i => if i < f.params.length then env i else v) := by
      funext i; split
      · next hi => simp [update]; omega
      · rfl
    simpa [hEnvEq] using hPost q hq
  | @castWidth facts nextFlow outBind id src dst value next ih =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true, decide_eq_true_eq] at hPres hPresM0 hNoUnm
    have hM0Next : update env id ((value.eval env) % 2 ^ dst.bits) (f.params.length + 1) = m0Val := by
      rw [update]; simp [show f.params.length + 1 ≠ id by omega, hM0]
    have hNext := ih (update env id ((value.eval env) % 2 ^ dst.bits)) [] hPres.2 hM0Next hPresM0.2 hNoUnm hSelf (fun _ h => by cases h) (valid.castWidth _ _ _ _)
    refine ⟨hNext.1, fun v hRet => ?_⟩
    obtain ⟨hEq, hLt, hPost⟩ := hNext.2 v hRet
    refine ⟨hEq, hLt, fun q hq => ?_⟩
    have hEnvEq : (fun i => if i < f.params.length then update env id ((value.eval env) % 2 ^ dst.bits) i else v) =
        (fun i => if i < f.params.length then env i else v) := by
      funext i; split
      · next hi => simp [update]; omega
      · rfl
    simpa [hEnvEq] using hPost q hq
  | @floatBin facts nextFlow outBind id kind op lhs rhs next ih =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true, decide_eq_true_eq] at hPres hPresM0 hNoUnm
    have hM0Next : update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env)) (f.params.length + 1) = m0Val := by
      rw [update]; simp [show f.params.length + 1 ≠ id by omega, hM0]
    have hNext := ih (update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env))) [] hPres.2 hM0Next hPresM0.2 hNoUnm hSelf (fun _ h => by cases h) (valid.floatBin _ _ _ _ _)
    refine ⟨hNext.1, fun v hRet => ?_⟩
    obtain ⟨hEq, hLt, hPost⟩ := hNext.2 v hRet
    refine ⟨hEq, hLt, fun q hq => ?_⟩
    have hEnvEq : (fun i => if i < f.params.length then update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env)) i else v) =
        (fun i => if i < f.params.length then env i else v) := by
      funext i; split
      · next hi => simp [update]; omega
      · rfl
    simpa [hEnvEq] using hPost q hq
  | @callBind callee facts args _ _ id summary hMem hName hArity hFresh hPre next ih =>
    simp only [Flow.selfCallsGuardedAux, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      List.contains_iff_mem] at hSelf
    simp only [Flow.preservesBelow, Bool.and_eq_true, decide_eq_true_eq] at hPres hPresM0
    by_cases hIsSelf : summary.name = f.name
    · have hSumEq : summary = f.summary := by
        rcases List.mem_cons.mp hMem with rfl | hOld
        · rfl
        · exfalso; exact hFreshName (hIsSelf ▸ List.mem_map_of_mem hOld)
      subst hSumEq
      have hCalleeEq : callee = f.name := hName.symm.trans hIsSelf
      have hDecMem : LawProp.lt (substituteCallExpr args m) (.var (f.params.length + 1)) ∈ armed := by
        rcases hSelf.1 with hNe | hMemArm
        · exact False.elim (hNe hCalleeEq)
        · exact hMemArm
      have hDecHolds := hArmed _ hDecMem
      dsimp [LawProp.Holds, LawExpr.eval] at hDecHolds
      rw [substituteCallExpr_eval, hM0] at hDecHolds
      have hArgLen : (args.map (·.eval env)).length = f.params.length := by
        simpa [VerifiedFn.summary] using hArity
      have hPreHolds : ∀ p ∈ f.preconditions,
          p.Holds (fun i => (args.map (·.eval env))[i]?.getD 0) := fun p hp =>
        (substituteCallPre_holds args env p).mp (entailed_sound _ _ env (hPre p hp) valid)
      obtain ⟨hCallEq, hResLt, hPost⟩ := hSelfFits (args.map (·.eval env)) hArgLen hPreHolds hDecHolds
      have hNextValid : FactsHold
          (.lt (.var id) (.const (2 ^ f.summary.resultWidth.bits)) ::
            f.summary.postconditions.map (substituteCallPost args id) ++ facts.map (filterAvoids id))
          (update env id (recEnv1 f.name (args.map (·.eval env)))) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hTail
        · dsimp [LawProp.Holds, LawExpr.eval, update]; simpa [VerifiedFn.summary] using hResLt
        · rcases List.mem_append.mp hTail with hPosts | hRetained
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hPosts
            exact (substituteCallPost_holds args id _ env q hFresh).mpr (by simpa [hArgLen] using hPost q hq)
          · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hRetained
            exact filterAvoids_sound id old env _ (valid old hOld)
      have hM0Next : update env id (recEnv1 f.name (args.map (·.eval env))) (f.params.length + 1) = m0Val := by
        rw [update]; simp [show f.params.length + 1 ≠ id by omega, hM0]
      have hNext := ih _ [] hPres.2 hM0Next hPresM0.2 hNoUnm hSelf.2 (fun _ h => by cases h) hNextValid
      refine ⟨fun env' hCont => ?_, fun v hRet => ?_⟩
      · dsimp [Flow.runAuxWith] at hCont ⊢
        rw [hCalleeEq] at hCont ⊢
        rw [← hCallEq]
        exact hNext.1 env' hCont
      · dsimp [Flow.runAuxWith] at hRet ⊢
        rw [hCalleeEq] at hRet ⊢
        rw [← hCallEq]
        obtain ⟨hEq, hLt, hP⟩ := hNext.2 v hRet
        refine ⟨hEq, hLt, fun q hq => ?_⟩
        have hEnvEq : (fun i => if i < f.params.length then update env id (recEnv1 f.name (args.map (·.eval env))) i else v) =
            (fun i => if i < f.params.length then env i else v) := by
          funext i; split
          · next hi => simp [update]; omega
          · rfl
        simpa [hEnvEq] using hP q hq
    · have hMemPrior : summary ∈ prior := by
        rcases List.mem_cons.mp hMem with rfl | hOld
        · exact False.elim (hIsSelf rfl)
        · exact hOld
      have hArgLen : (args.map (·.eval env)).length = summary.arity := by simp [hArity]
      have hPreHolds : ∀ p ∈ summary.preconditions,
          p.Holds (fun i => (args.map (·.eval env))[i]?.getD 0) := fun p hp =>
        (substituteCallPre_holds args env p).mp (entailed_sound _ _ env (hPre p hp) valid)
      obtain ⟨hResLt, hPost⟩ := hPrior summary hMemPrior (args.map (·.eval env)) hArgLen hPreHolds
      obtain ⟨hR1, hR2⟩ := hAgreePrior summary.name (args.map (·.eval env)) hIsSelf
      have hNextValid : FactsHold
          (.lt (.var id) (.const (2 ^ summary.resultWidth.bits)) ::
            summary.postconditions.map (substituteCallPost args id) ++ facts.map (filterAvoids id))
          (update env id (recEnv1 summary.name (args.map (·.eval env)))) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hTail
        · dsimp [LawProp.Holds, LawExpr.eval, update]; simpa [hR1] using hResLt
        · rcases List.mem_append.mp hTail with hPosts | hRetained
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hPosts
            exact (substituteCallPost_holds args id _ env q hFresh).mpr (by simpa [hR1] using hPost q hq)
          · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hRetained
            exact filterAvoids_sound id old env _ (valid old hOld)
      have hM0Next : update env id (recEnv1 summary.name (args.map (·.eval env))) (f.params.length + 1) = m0Val := by
        rw [update]; simp [show f.params.length + 1 ≠ id by omega, hM0]
      have hNext := ih _ [] hPres.2 hM0Next hPresM0.2 hNoUnm hSelf.2 (fun _ h => by cases h) hNextValid
      have hC : recEnv2 summary.name (args.map (·.eval env)) =
          recEnv1 summary.name (args.map (·.eval env)) := hR2.trans hR1.symm
      refine ⟨fun env' hCont => ?_, fun v hRet => ?_⟩
      · dsimp [Flow.runAuxWith] at hCont ⊢
        rw [← hName] at hCont ⊢
        rw [hC]
        exact hNext.1 env' hCont
      · dsimp [Flow.runAuxWith] at hRet ⊢
        rw [← hName] at hRet ⊢
        rw [hC]
        obtain ⟨hEq, hLt, hP⟩ := hNext.2 v hRet
        refine ⟨hEq, hLt, fun q hq => ?_⟩
        have hEnvEq : (fun i => if i < f.params.length then update env id (recEnv1 summary.name (args.map (·.eval env))) i else v) =
            (fun i => if i < f.params.length then env i else v) := by
          funext i; split
          · next hi => simp [update]; omega
          · rfl
        simpa [hEnvEq] using hP q hq
  | @obligations facts goals _ _ site hChk next ih =>
    have hConcl : site.conclusions = goals := hChk
    have hGoalsHold : ∀ g ∈ goals, g.Holds env := fun g hg =>
      site.sound env valid g (hConcl ▸ hg)
    exact ih env goals hPres hM0 hPresM0 hNoUnm hSelf hGoalsHold (site.extend env valid)
  | assertion site _ next ih | application site _ next ih =>
    exact ih env [] hPres hM0 hPresM0 hNoUnm hSelf (fun _ h => by cases h) (site.extend env valid)
  | branch yes no ihYes ihNo =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true] at hPres hPresM0 hNoUnm
    simp only [Flow.selfCallsGuardedAux, Bool.and_eq_true] at hSelf
    refine ⟨fun env' hCont => ?_, fun v hRet => ?_⟩
    · dsimp [Flow.runAuxWith] at hCont ⊢
      split at hCont
      · next hB =>
        rw [hB]; simp only [↓reduceIte]
        obtain ⟨hEq, ys, hOutY, hValidY⟩ := (ihYes env [] hPres.1 hM0 hPresM0.1 hNoUnm.1 hSelf.1 (fun _ h => by cases h)
          (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp hB))).1 env' hCont
        obtain ⟨joined, hJ⟩ := joinFacts_some_left hOutY
        exact ⟨hEq, joined, hJ, joinFacts_sound _ _ joined hJ env' (Or.inl ⟨ys, hOutY, hValidY⟩)⟩
      · next hB =>
        rw [Bool.eq_false_iff.mpr hB]; simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hEq, ns, hOutN, hValidN⟩ := (ihNo env [] hPres.2 hM0 hPresM0.2 hNoUnm.2 hSelf.2 (fun _ h => by cases h)
          (valid.cons (fun hp => hB ((LawProp.evalBool_eq_true_iff _ _).mpr hp)))).1 env' hCont
        obtain ⟨joined, hJ⟩ := joinFacts_some_right hOutN
        exact ⟨hEq, joined, hJ, joinFacts_sound _ _ joined hJ env' (Or.inr ⟨ns, hOutN, hValidN⟩)⟩
    · dsimp [Flow.runAuxWith] at hRet ⊢
      split at hRet
      · next hB =>
        rw [hB]; simp only [↓reduceIte]
        exact (ihYes env [] hPres.1 hM0 hPresM0.1 hNoUnm.1 hSelf.1 (fun _ h => by cases h)
          (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp hB))).2 v hRet
      · next hB =>
        rw [Bool.eq_false_iff.mpr hB]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (ihNo env [] hPres.2 hM0 hPresM0.2 hNoUnm.2 hSelf.2 (fun _ h => by cases h)
          (valid.cons (fun hp => hB ((LawProp.evalBool_eq_true_iff _ _).mpr hp)))).2 v hRet
  | ifJoin_none yes no hJoin ihYes ihNo =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true] at hPres hPresM0 hNoUnm
    simp only [Flow.selfCallsGuardedAux, Bool.and_eq_true] at hSelf
    refine ⟨fun env' hCont => ?_, fun v hRet => ?_⟩
    · dsimp [Flow.runAuxWith] at hCont
      split at hCont
      · next envMid hArm =>
        split at hArm
        · next hB =>
          have hG := (LawProp.evalBool_eq_true_iff _ _).mp hB
          obtain ⟨_, outFacts, hOut, _⟩ :=
            (ihYes env [] hPres.1.1 hM0 hPresM0.1.1 hNoUnm.1.1 hSelf.1.1 (fun _ h => by cases h) (valid.cons hG)).1 envMid hArm
          exact False.elim (joinFacts_not_none_left hOut hJoin)
        · next hB =>
          have hNg : ∀ p, _ := fun hp => hB ((LawProp.evalBool_eq_true_iff _ _).mpr hp)
          obtain ⟨_, outFacts, hOut, _⟩ :=
            (ihNo env [] hPres.1.2 hM0 hPresM0.1.2 hNoUnm.1.2 hSelf.1.2 (fun _ h => by cases h) (valid.cons hNg)).1 envMid hArm
          exact False.elim (joinFacts_not_none_right hOut hJoin)
      · cases hCont
    · dsimp [Flow.runAuxWith] at hRet ⊢
      split at hRet
      · next envMid hArm =>
        split at hArm
        · next hB =>
          have hG := (LawProp.evalBool_eq_true_iff _ _).mp hB
          obtain ⟨_, outFacts, hOut, _⟩ :=
            (ihYes env [] hPres.1.1 hM0 hPresM0.1.1 hNoUnm.1.1 hSelf.1.1 (fun _ h => by cases h) (valid.cons hG)).1 envMid hArm
          exact False.elim (joinFacts_not_none_left hOut hJoin)
        · next hB =>
          have hNg : ∀ p, _ := fun hp => hB ((LawProp.evalBool_eq_true_iff _ _).mpr hp)
          obtain ⟨_, outFacts, hOut, _⟩ :=
            (ihNo env [] hPres.1.2 hM0 hPresM0.1.2 hNoUnm.1.2 hSelf.1.2 (fun _ h => by cases h) (valid.cons hNg)).1 envMid hArm
          exact False.elim (joinFacts_not_none_right hOut hJoin)
      · next vRet hArm =>
        cases hRet
        split at hArm
        · next hB =>
          have hG := (LawProp.evalBool_eq_true_iff _ _).mp hB
          obtain ⟨hEq, hLt, hP⟩ :=
            (ihYes env [] hPres.1.1 hM0 hPresM0.1.1 hNoUnm.1.1 hSelf.1.1 (fun _ h => by cases h) (valid.cons hG)).2 v hArm
          exact ⟨by simp [hB, hEq], hLt, hP⟩
        · next hB =>
          have hNg : ∀ p, _ := fun hp => hB ((LawProp.evalBool_eq_true_iff _ _).mpr hp)
          obtain ⟨hEq, hLt, hP⟩ :=
            (ihNo env [] hPres.1.2 hM0 hPresM0.1.2 hNoUnm.1.2 hSelf.1.2 (fun _ h => by cases h) (valid.cons hNg)).2 v hArm
          have hBf := Bool.eq_false_iff.mpr hB
          exact ⟨by simp [hBf, hEq], hLt, hP⟩
  | ifJoin_some yes no hJoin next ihYes ihNo ihNext =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true] at hPres hPresM0 hNoUnm
    simp only [Flow.selfCallsGuardedAux, Bool.and_eq_true] at hSelf
    refine ⟨fun env' hCont => ?_, fun v hRet => ?_⟩
    · dsimp [Flow.runAuxWith] at hCont ⊢
      split at hCont
      · next envMid hArm =>
        split at hArm
        · next hB =>
          have hG := (LawProp.evalBool_eq_true_iff _ _).mp hB
          have hYes := ihYes env [] hPres.1.1 hM0 hPresM0.1.1 hNoUnm.1.1 hSelf.1.1 (fun _ h => by cases h) (valid.cons hG)
          obtain ⟨hArmEq, ys, hOutY, hValidY⟩ := hYes.1 envMid hArm
          have hM0Mid : envMid (f.params.length + 1) = m0Val := by
            rw [Flow.runAuxWith_preservesBelow (f.params.length + 2) _ recEnv1 env envMid hPresM0.1.1 hArm _ (by omega), hM0]
          have hNext := ihNext envMid [] hPres.2 hM0Mid hPresM0.2 hNoUnm.2 hSelf.2 (fun _ h => by cases h)
            (joinFacts_sound _ _ _ hJoin envMid (Or.inl ⟨ys, hOutY, hValidY⟩))
          obtain ⟨hNextEq, outF, hOut, hV⟩ := hNext.1 env' hCont
          simp only [hB, ↓reduceIte, hArmEq]
          exact ⟨hNextEq, outF, hOut, hV⟩
        · next hB =>
          have hNg : ∀ p, _ := fun hp => hB ((LawProp.evalBool_eq_true_iff _ _).mpr hp)
          have hNo := ihNo env [] hPres.1.2 hM0 hPresM0.1.2 hNoUnm.1.2 hSelf.1.2 (fun _ h => by cases h) (valid.cons hNg)
          obtain ⟨hArmEq, ns, hOutN, hValidN⟩ := hNo.1 envMid hArm
          have hM0Mid : envMid (f.params.length + 1) = m0Val := by
            rw [Flow.runAuxWith_preservesBelow (f.params.length + 2) _ recEnv1 env envMid hPresM0.1.2 hArm _ (by omega), hM0]
          have hNext := ihNext envMid [] hPres.2 hM0Mid hPresM0.2 hNoUnm.2 hSelf.2 (fun _ h => by cases h)
            (joinFacts_sound _ _ _ hJoin envMid (Or.inr ⟨ns, hOutN, hValidN⟩))
          obtain ⟨hNextEq, outF, hOut, hV⟩ := hNext.1 env' hCont
          simp only [hB, Bool.false_eq_true, ↓reduceIte, hArmEq]
          exact ⟨hNextEq, outF, hOut, hV⟩
      · cases hCont
    · dsimp [Flow.runAuxWith] at hRet ⊢
      split at hRet
      · next envMid hArm =>
        split at hArm
        · next hB =>
          have hG := (LawProp.evalBool_eq_true_iff _ _).mp hB
          have hYes := ihYes env [] hPres.1.1 hM0 hPresM0.1.1 hNoUnm.1.1 hSelf.1.1 (fun _ h => by cases h) (valid.cons hG)
          obtain ⟨hArmEq, ys, hOutY, hValidY⟩ := hYes.1 envMid hArm
          have hM0Mid : envMid (f.params.length + 1) = m0Val := by
            rw [Flow.runAuxWith_preservesBelow (f.params.length + 2) _ recEnv1 env envMid hPresM0.1.1 hArm _ (by omega), hM0]
          have hNext := ihNext envMid [] hPres.2 hM0Mid hPresM0.2 hNoUnm.2 hSelf.2 (fun _ h => by cases h)
            (joinFacts_sound _ _ _ hJoin envMid (Or.inl ⟨ys, hOutY, hValidY⟩))
          obtain ⟨hNextEq, hLt, hPost⟩ := hNext.2 v hRet
          simp only [hB, ↓reduceIte, hArmEq]
          refine ⟨hNextEq, hLt, fun q hq => ?_⟩
          have hEnvEq : (fun i => if i < f.params.length then envMid i else v) =
              (fun i => if i < f.params.length then env i else v) := by
            funext i; split
            · next hi => exact Flow.runAuxWith_preservesBelow f.params.length _ recEnv1 env envMid hPres.1.1 hArm i hi
            · rfl
          simpa [hEnvEq] using hPost q hq
        · next hB =>
          have hNg : ∀ p, _ := fun hp => hB ((LawProp.evalBool_eq_true_iff _ _).mpr hp)
          have hNo := ihNo env [] hPres.1.2 hM0 hPresM0.1.2 hNoUnm.1.2 hSelf.1.2 (fun _ h => by cases h) (valid.cons hNg)
          obtain ⟨hArmEq, ns, hOutN, hValidN⟩ := hNo.1 envMid hArm
          have hM0Mid : envMid (f.params.length + 1) = m0Val := by
            rw [Flow.runAuxWith_preservesBelow (f.params.length + 2) _ recEnv1 env envMid hPresM0.1.2 hArm _ (by omega), hM0]
          have hNext := ihNext envMid [] hPres.2 hM0Mid hPresM0.2 hNoUnm.2 hSelf.2 (fun _ h => by cases h)
            (joinFacts_sound _ _ _ hJoin envMid (Or.inr ⟨ns, hOutN, hValidN⟩))
          obtain ⟨hNextEq, hLt, hPost⟩ := hNext.2 v hRet
          simp only [hB, Bool.false_eq_true, ↓reduceIte, hArmEq]
          refine ⟨hNextEq, hLt, fun q hq => ?_⟩
          have hEnvEq : (fun i => if i < f.params.length then envMid i else v) =
              (fun i => if i < f.params.length then env i else v) := by
            funext i; split
            · next hi => exact Flow.runAuxWith_preservesBelow f.params.length _ recEnv1 env envMid hPres.1.2 hArm i hi
            · rfl
          simpa [hEnvEq] using hPost q hq
      · next vRet hArm =>
        cases hRet
        split at hArm
        · next hB =>
          have hG := (LawProp.evalBool_eq_true_iff _ _).mp hB
          obtain ⟨hEq, hLt, hP⟩ :=
            (ihYes env [] hPres.1.1 hM0 hPresM0.1.1 hNoUnm.1.1 hSelf.1.1 (fun _ h => by cases h) (valid.cons hG)).2 v hArm
          simp only [hB, ↓reduceIte, hEq]
          exact ⟨trivial, hLt, hP⟩
        · next hB =>
          have hNg : ∀ p, _ := fun hp => hB ((LawProp.evalBool_eq_true_iff _ _).mpr hp)
          obtain ⟨hEq, hLt, hP⟩ :=
            (ihNo env [] hPres.1.2 hM0 hPresM0.1.2 hNoUnm.1.2 hSelf.1.2 (fun _ h => by cases h) (valid.cons hNg)).2 v hArm
          simp only [hB, Bool.false_eq_true, ↓reduceIte, hEq]
          exact ⟨trivial, hLt, hP⟩
  | @whileLoop facts _ guard modified invariants measure bodyFlow updates nextFlow outBody hSub hUpd hMeas hEntry body hPresBody next ihBody ihNext =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hPres hPresM0 hNoUnm
    simp only [Flow.selfCallsGuardedAux, Bool.and_eq_true] at hSelf
    have hFrame : FactsHold (facts.map (filterAvoidsMany modified)) env := factsHold_filterAvoidsMany_entry valid (fun _ _ => rfl)
    have hInv : ∀ inv ∈ invariants, inv.Holds env := fun inv hi => entailed_sound _ inv env (hEntry inv hi) valid
    have hW : ∀ fuel e, LawExpr.eval e measure + 1 ≤ fuel →
        (∀ inv ∈ invariants, inv.Holds e) → FactsHold (facts.map (filterAvoidsMany modified)) e →
        e (f.params.length + 1) = m0Val →
        (∀ i < f.params.length, e i = env i) →
        (∀ env', runWhileAux guard (bodyFlow.runAuxWith recEnv1) updates fuel e = .cont env' →
          runWhileAux guard (bodyFlow.runAuxWith recEnv2) updates fuel e = .cont env' ∧
          FactsHold (.not guard :: (invariants ++ facts.map (filterAvoidsMany modified))) env' ∧
          env' (f.params.length + 1) = m0Val ∧
          ∀ i < f.params.length, env' i = env i) ∧
        (∀ v, runWhileAux guard (bodyFlow.runAuxWith recEnv1) updates fuel e = .ret v →
          runWhileAux guard (bodyFlow.runAuxWith recEnv2) updates fuel e = .ret v ∧
          v < 2 ^ f.resultWidth.bits ∧
          ∀ q ∈ f.postconditions, q.Holds (fun i => if i < f.params.length then env i else v)) := by
      intro fuel; induction fuel with
      | zero => intro _ hF; omega
      | succ fl ihF =>
        intro e hF hI hFr hM0E hAgreeE
        simp only [runWhileAux]
        by_cases hG : LawProp.evalBool e guard = true
        · simp only [hG, ↓reduceIte]
          have hBV : FactsHold (guard :: (invariants ++ facts.map (filterAvoidsMany modified))) e := by
            intro p hp; rcases List.mem_cons.mp hp with rfl | hT
            · exact (LawProp.evalBool_eq_true_iff e _).mp hG
            · rcases List.mem_append.mp hT with h1 | h2
              · exact hI p h1
              · exact hFr p h2
          have hBodyR := ihBody e [] hPres.1.1 hM0E hPresM0.1.1 hNoUnm.1 hSelf.1 (fun _ h => by cases h) hBV
          cases hB : bodyFlow.runAuxWith recEnv1 e with
          | ret v1 =>
            obtain ⟨hBEq, hLt, hPost⟩ := hBodyR.2 v1 hB
            simp only [hBEq]
            refine ⟨fun _ h => (by cases h), fun v h => ?_⟩
            cases h
            refine ⟨rfl, hLt, fun q hq => ?_⟩
            have hEq : (fun i => if i < f.params.length then e i else v1) = (fun i => if i < f.params.length then env i else v1) := by
              funext i; split
              · next hi => exact hAgreeE i hi
              · rfl
            simpa [hEq] using hPost q hq
          | cont env1 =>
            obtain ⟨hBEq, bodyOut, hOut, hV1⟩ := hBodyR.1 env1 hB
            simp only [hBEq]
            obtain ⟨hIP, hDec⟩ := hPresBody bodyOut hOut
            have hIN : ∀ inv ∈ invariants, inv.Holds (applyUpdates updates env1) := fun inv hm =>
              (substituteProp_holds (updatesSubst updates) env1 inv).mp (entailed_sound bodyOut _ env1 (hIP inv hm) hV1)
            have hFN : FactsHold (facts.map (filterAvoidsMany modified)) (applyUpdates updates env1) := by
              apply factsHold_filterAvoidsMany hFr; intro i hi
              rw [applyUpdates_eq_of_not_mem updates env1 i (fun hm => hi (of_decide_eq_true (List.all_eq_true.mp hUpd i hm)))]
              exact Flow.runAuxWith_preserves_unassigned bodyFlow recEnv1 e env1 hB i (fun hm => hi (of_decide_eq_true (List.all_eq_true.mp hSub i hm)))
            have hML : LawExpr.eval (applyUpdates updates env1) measure < LawExpr.eval env1 measure := by
              have := entailed_sound bodyOut _ env1 hDec hV1
              simpa [LawProp.Holds, LawExpr.eval, applyUpdates, substituteExpr_eval] using this
            have hME : LawExpr.eval env1 measure = LawExpr.eval e measure := by
              apply LawExpr.eval_congr_of_avoids; intro v hv
              apply Flow.runAuxWith_preserves_unassigned bodyFlow recEnv1 e env1 hB v
              intro hm; have := List.all_eq_true.mp hMeas v hm; rw [this] at hv; cases hv
            have hM0N : applyUpdates updates env1 (f.params.length + 1) = m0Val := by
              rw [applyUpdates_eq_of_not_mem updates env1 _ (fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, hEq⟩; have := hPresM0.1.2 p hp; omega)]
              rw [Flow.runAuxWith_preservesBelow (f.params.length + 2) _ recEnv1 e env1 hPresM0.1.1 hB _ (by omega), hM0E]
            have hAgreeN : ∀ i < f.params.length, applyUpdates updates env1 i = env i := by
              intro i hi
              rw [applyUpdates_eq_of_not_mem updates env1 i (fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩; have := hPres.1.2 p hp; omega)]
              rw [Flow.runAuxWith_preservesBelow f.params.length _ recEnv1 e env1 hPres.1.1 hB i hi, hAgreeE i hi]
            exact ihF _ (by omega) hIN hFN hM0N hAgreeN
        · have hFalse : LawProp.evalBool e guard = false := Bool.eq_false_iff.mpr hG
          simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun env' hCont => ?_, fun _ h => by cases h⟩
          cases hCont
          refine ⟨rfl, ?_, hM0E, hAgreeE⟩
          intro p hp; rcases List.mem_cons.mp hp with rfl | hT
          · exact (LawProp.evalBool_eq_false_iff e guard).mp hFalse
          · rcases List.mem_append.mp hT with h1 | h2
            · exact hI p h1
            · exact hFr p h2
    have hW0 := hW (measure.eval env + 1) env (Nat.le_refl _) hInv hFrame hM0 (fun _ _ => rfl)
    refine ⟨fun env' hCont => ?_, fun v hRet => ?_⟩
    · dsimp [Flow.runAuxWith] at hCont ⊢
      cases hL : runWhileAux guard (bodyFlow.runAuxWith recEnv1) updates (measure.eval env + 1) env with
      | ret _ => rw [hL] at hCont; cases hCont
      | cont envMid =>
        rw [hL] at hCont
        obtain ⟨hLEq, hLC, hM0Mid, _⟩ := hW0.1 envMid hL
        rw [hLEq]
        exact (ihNext envMid [] hPres.2 hM0Mid hPresM0.2 hNoUnm.2 hSelf.2 (fun _ h => by cases h) hLC).1 env' hCont
    · dsimp [Flow.runAuxWith] at hRet ⊢
      cases hL : runWhileAux guard (bodyFlow.runAuxWith recEnv1) updates (measure.eval env + 1) env with
      | ret v1 =>
        rw [hL] at hRet; cases hRet
        obtain ⟨hLEq, hLt, hPost⟩ := hW0.2 v hL
        rw [hLEq]; exact ⟨rfl, hLt, hPost⟩
      | cont envMid =>
        rw [hL] at hRet
        obtain ⟨hLEq, hLC, hM0Mid, hAgreeMid⟩ := hW0.1 envMid hL
        rw [hLEq]
        obtain ⟨hNextEq, hLt, hPost⟩ := (ihNext envMid [] hPres.2 hM0Mid hPresM0.2 hNoUnm.2 hSelf.2 (fun _ h => by cases h) hLC).2 v hRet
        refine ⟨hNextEq, hLt, fun q hq => ?_⟩
        have hEq : (fun i => if i < f.params.length then envMid i else v) = (fun i => if i < f.params.length then env i else v) := by
          funext i; split
          · next hi => exact hAgreeMid i hi
          · rfl
        simpa [hEq] using hPost q hq
  | whileUnmeasured _ _ _ _ _ _ => cases hNoUnm
  | @forRange facts _ idx lo hi modified invariants bodyFlow updates nextFlow outBody hIdx hSub hUpd hLo hHi hBound hEntry body hPresBody next ihBody ihNext =>
    simp only [Flow.preservesBelow, Flow.hasNoUnmeasured, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hPres hPresM0 hNoUnm
    simp only [Flow.selfCallsGuardedAux, Bool.and_eq_true] at hSelf
    let env0 := update env idx (lo.eval env)
    have hAgree0 : ∀ i, i ∉ (idx :: modified) → env0 i = env i := by
      intro i hiMem; simp only [List.mem_cons, not_or] at hiMem; simp [env0, update, hiMem.1]
    have hFrame0 : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) env0 := factsHold_filterAvoidsMany_entry valid hAgree0
    have hInv0 : ∀ inv ∈ invariants, inv.Holds env0 := fun inv hi => by
      have hSub0 := entailed_sound _ _ env (hEntry inv hi) valid
      rw [substituteProp_holds] at hSub0
      change inv.Holds (applyUpdates [(idx, lo)] env) at hSub0
      rw [applyUpdates_singleton] at hSub0
      exact hSub0
    have hLoEq : LawExpr.eval env0 lo = LawExpr.eval env lo := by
      apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree0 v; intro hm
      have := List.all_eq_true.mp hLo v hm; rw [this] at hv; cases hv
    have hHiEq : LawExpr.eval env0 hi = LawExpr.eval env hi := by
      apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree0 v; intro hm
      have := List.all_eq_true.mp hHi v hm; rw [this] at hv; cases hv
    have hBound0 : LawExpr.eval env lo ≤ LawExpr.eval env hi := entailed_sound _ _ env hBound valid
    have hIdx0 : env0 idx = LawExpr.eval env lo := by simp [env0, update]
    have hM0_0 : env0 (f.params.length + 1) = m0Val := by
      rw [← hM0]; simp [env0, update]; intro hEq; omega
    have hAgreeP0 : ∀ i < f.params.length, env0 i = env i := fun i hi => by
      simp [env0, update, Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPres.1.1.1)]
    have hF : ∀ steps e, e idx + steps = LawExpr.eval e hi → LawExpr.eval e lo ≤ e idx →
        (∀ inv ∈ invariants, inv.Holds e) → FactsHold (facts.map (filterAvoidsMany (idx :: modified))) e →
        e (f.params.length + 1) = m0Val → (∀ i < f.params.length, e i = env i) →
        (∀ env', runForAux idx (bodyFlow.runAuxWith recEnv1) updates steps e = .cont env' →
          runForAux idx (bodyFlow.runAuxWith recEnv2) updates steps e = .cont env' ∧
          FactsHold (.eq (.var idx) hi :: (invariants ++ facts.map (filterAvoidsMany (idx :: modified)))) env' ∧
          env' (f.params.length + 1) = m0Val ∧ ∀ i < f.params.length, env' i = env i) ∧
        (∀ v, runForAux idx (bodyFlow.runAuxWith recEnv1) updates steps e = .ret v →
          runForAux idx (bodyFlow.runAuxWith recEnv2) updates steps e = .ret v ∧
          v < 2 ^ f.resultWidth.bits ∧
          ∀ q ∈ f.postconditions, q.Holds (fun i => if i < f.params.length then env i else v)) := by
      intro steps; induction steps with
      | zero =>
        intro e hEnd hGe hI hFr hM0E hAgreeE
        refine ⟨fun env' hCont => ?_, fun _ h => by cases h⟩
        cases hCont
        refine ⟨rfl, ?_, hM0E, hAgreeE⟩
        intro p hp; rcases List.mem_cons.mp hp with rfl | hT
        · dsimp [LawProp.Holds, LawExpr.eval]; omega
        · rcases List.mem_append.mp hT with h1 | h2
          · exact hI p h1
          · exact hFr p h2
      | succ s ihS =>
        intro e hEnd hGe hI hFr hM0E hAgreeE
        simp only [runForAux]
        have hBV : FactsHold (.lt (.var idx) hi :: .le lo (.var idx) :: (invariants ++ facts.map (filterAvoidsMany (idx :: modified)))) e := by
          intro p hp; rcases List.mem_cons.mp hp with rfl | hT1
          · dsimp [LawProp.Holds, LawExpr.eval]; omega
          · rcases List.mem_cons.mp hT1 with rfl | hT2
            · exact hGe
            · rcases List.mem_append.mp hT2 with h1 | h2
              · exact hI p h1
              · exact hFr p h2
        have hBodyR := ihBody e [] hPres.1.1.2 hM0E hPresM0.1.1.2 hNoUnm.1 hSelf.1 (fun _ h => by cases h) hBV
        cases hB : bodyFlow.runAuxWith recEnv1 e with
        | ret v1 =>
          obtain ⟨hBEq, hLt, hPost⟩ := hBodyR.2 v1 hB
          simp only [hBEq]
          refine ⟨fun _ h => (by cases h), fun v h => ?_⟩
          cases h
          refine ⟨rfl, hLt, fun q hq => ?_⟩
          have hEq : (fun i => if i < f.params.length then e i else v1) = (fun i => if i < f.params.length then env i else v1) := by
            funext i; split
            · next hi => exact hAgreeE i hi
            · rfl
          simpa [hEq] using hPost q hq
        | cont env1 =>
          obtain ⟨hBEq, bodyOut, hOut, hV1⟩ := hBodyR.1 env1 hB
          simp only [hBEq]
          let nextEnv := applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env1
          have hIN : ∀ inv ∈ invariants, inv.Holds nextEnv := fun inv hm =>
            (substituteProp_holds (updatesSubst _) env1 inv).mp (entailed_sound bodyOut _ env1 (hPresBody bodyOut hOut inv hm) hV1)
          have hAgree : ∀ i, i ∉ (idx :: modified) → nextEnv i = e i := by
            intro i hiMem; simp only [List.mem_cons, not_or] at hiMem
            dsimp [nextEnv]; rw [applyUpdates_eq_of_not_mem ((idx, .add (.var idx) (.const 1)) :: updates) env1 i (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hiMem.1, fun hm => hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hUpd i hm))⟩)]
            exact Flow.runAuxWith_preserves_unassigned bodyFlow recEnv1 e env1 hB i (fun hm => hiMem.2 (of_decide_eq_true (List.all_eq_true.mp hSub i hm)))
          have hFN : FactsHold (facts.map (filterAvoidsMany (idx :: modified))) nextEnv := factsHold_filterAvoidsMany hFr hAgree
          have hE1Idx : env1 idx = e idx := Flow.runAuxWith_preserves_unassigned bodyFlow recEnv1 e env1 hB idx (fun hm => hIdx (of_decide_eq_true (List.all_eq_true.mp hSub idx hm)))
          have hIdxN : nextEnv idx = e idx + 1 := by dsimp [nextEnv, applyUpdates, argumentsEnv, updatesSubst]; simp [LawExpr.eval, hE1Idx]
          have hLoN : LawExpr.eval nextEnv lo = LawExpr.eval e lo := by
            apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree v; intro hm
            have := List.all_eq_true.mp hLo v hm; rw [this] at hv; cases hv
          have hHiN : LawExpr.eval nextEnv hi = LawExpr.eval e hi := by
            apply LawExpr.eval_congr_of_avoids; intro v hv; apply hAgree v; intro hm
            have := List.all_eq_true.mp hHi v hm; rw [this] at hv; cases hv
          have hM0N : nextEnv (f.params.length + 1) = m0Val := by
            have hNotUpd : (f.params.length + 1) ∉ ((idx, .add (.var idx) (.const 1)) :: updates).map Prod.fst := by
              simp only [List.map_cons, List.mem_cons, not_or]
              refine ⟨by omega, fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, hEq⟩; have := hPresM0.1.2 p hp; omega⟩
            dsimp [nextEnv]
            rw [applyUpdates_eq_of_not_mem _ env1 _ hNotUpd, Flow.runAuxWith_preservesBelow (f.params.length + 2) _ recEnv1 e env1 hPresM0.1.1.2 hB _ (by omega), hM0E]
          have hAgreeN : ∀ i < f.params.length, nextEnv i = env i := by
            intro i hi
            have hNotUpd : i ∉ ((idx, .add (.var idx) (.const 1)) :: updates).map Prod.fst := by
              simp only [List.map_cons, List.mem_cons, not_or]
              refine ⟨by omega, fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩; have := hPres.1.2 p hp; omega⟩
            dsimp [nextEnv]
            rw [applyUpdates_eq_of_not_mem _ env1 i hNotUpd, Flow.runAuxWith_preservesBelow f.params.length _ recEnv1 e env1 hPres.1.1.2 hB i hi, hAgreeE i hi]
          exact ihS nextEnv (by omega) (by omega) hIN hFN hM0N hAgreeN
    have hF0 := hF (hi.eval env - lo.eval env) env0 (by omega) (by omega) hInv0 hFrame0 hM0_0 hAgreeP0
    refine ⟨fun env' hCont => ?_, fun v hRet => ?_⟩
    · dsimp [Flow.runAuxWith] at hCont ⊢
      cases hL : runForAux idx (bodyFlow.runAuxWith recEnv1) updates (hi.eval env - lo.eval env) env0 with
      | ret _ => rw [hL] at hCont; cases hCont
      | cont envMid =>
        rw [hL] at hCont
        obtain ⟨hLEq, hLC, hM0Mid, _⟩ := hF0.1 envMid hL
        rw [hLEq]
        exact (ihNext envMid [] hPres.2 hM0Mid hPresM0.2 hNoUnm.2 hSelf.2 (fun _ h => by cases h) hLC).1 env' hCont
    · dsimp [Flow.runAuxWith] at hRet ⊢
      cases hL : runForAux idx (bodyFlow.runAuxWith recEnv1) updates (hi.eval env - lo.eval env) env0 with
      | ret v1 =>
        rw [hL] at hRet; cases hRet
        obtain ⟨hLEq, hLt, hPost⟩ := hF0.2 v hL
        rw [hLEq]; exact ⟨rfl, hLt, hPost⟩
      | cont envMid =>
        rw [hL] at hRet
        obtain ⟨hLEq, hLC, hM0Mid, hAgreeMid⟩ := hF0.1 envMid hL
        rw [hLEq]
        obtain ⟨hNextEq, hLt, hPost⟩ := (ihNext envMid [] hPres.2 hM0Mid hPresM0.2 hNoUnm.2 hSelf.2 (fun _ h => by cases h) hLC).2 v hRet
        refine ⟨hNextEq, hLt, fun q hq => ?_⟩
        have hEq : (fun i => if i < f.params.length then envMid i else v) = (fun i => if i < f.params.length then env i else v) := by
          funext i; split
          · next hi => exact hAgreeMid i hi
          · rfl
        simpa [hEq] using hPost q hq

private theorem Flow.preservesBelow_mono {n : Nat} {flow : Flow}
    (h : flow.preservesBelow (n + 2) = true) : flow.preservesBelow n = true := by
  induction flow with
  | ret | cont | unreachable => rfl
  | bind id _ next ih | castWidth id _ _ _ next ih | floatBin id _ _ _ _ next ih =>
    simp only [Flow.preservesBelow, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, ih h.2⟩
  | callBind id _ _ next ih =>
    simp only [Flow.preservesBelow, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, ih h.2⟩
  | branch _ y n ihY ihN =>
    simp only [Flow.preservesBelow, Bool.and_eq_true] at h ⊢
    exact ⟨ihY h.1, ihN h.2⟩
  | ifJoin _ y n nxt ihY ihN ihNxt =>
    simp only [Flow.preservesBelow, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ihY h.1.1, ihN h.1.2⟩, ihNxt h.2⟩
  | obligations _ next ih | assertion _ _ next ih | application _ _ _ _ next ih =>
    exact ih h
  | whileLoop _ _ _ _ body updates next ihB ihN | whileUnmeasured _ _ _ body updates next ihB ihN =>
    simp only [Flow.preservesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨ihB h.1.1, fun p hp => by have := h.1.2 p hp; omega⟩, ihN h.2⟩
  | forRange idx _ _ _ _ body updates next ihB ihN =>
    simp only [Flow.preservesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨by omega, ihB h.1.1.2⟩, fun p hp => by have := h.1.2 p hp; omega⟩, ihN h.2⟩

theorem evalRecFn_spec {package : CheckedSnapshot} {prior : List CalleeSummary}
    {baseFnEnv : FnEnv} (hPrior : FnFits baseFnEnv prior) (f : VerifiedFn)
    (m : LawExpr) (inner : Flow)
    (hFlow : f.flow = .bind (f.params.length + 1) m inner)
    (hFreshName : f.name ∉ prior.map (·.name))
    (hPres : inner.preservesBelow (f.params.length + 2) = true)
    (hNoUnm : inner.hasNoUnmeasured = true)
    (hSelf : inner.selfCallsGuarded f.name (f.params.length + 1) m = true)
    (accepted : AcceptedBlock package (f.summary :: prior)
      (fnRetEnsures f.params.length f.resultWidth f.postconditions)
      (bindingFacts (f.params.length + 1) m ++ f.preconditions.map (filterAvoids (f.params.length + 1)))
      inner none) :
    ∀ bound fuel argVals,
      argVals.length = f.params.length →
      (∀ p ∈ f.preconditions, p.Holds (fun i => argVals[i]?.getD 0)) →
      m.eval (fun i => argVals[i]?.getD 0) < bound →
      m.eval (fun i => argVals[i]?.getD 0) < fuel →
      let v := evalRecFn baseFnEnv f.name f.flow fuel argVals
      v < 2 ^ f.resultWidth.bits ∧
        (∀ q ∈ f.postconditions, q.Holds (fun i => if i < argVals.length then argVals[i]?.getD 0 else v)) ∧
        v = evalRecFn baseFnEnv f.name f.flow (m.eval (fun i => argVals[i]?.getD 0) + 1) argVals := by
  intro bound
  induction bound with
  | zero => intro _ _ _ _ hLt _; omega
  | succ bound ih =>
    intro fuel argVals hLen hPre hBound hFuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      let recEnv1 : FnEnv := fun name args =>
        if name = f.name then evalRecFn baseFnEnv f.name f.flow fuel' args else baseFnEnv name args
      let recEnv2 : FnEnv := fun name args =>
        if name = f.name then evalRecFn baseFnEnv f.name f.flow (m.eval (fun i => argVals[i]?.getD 0)) args
        else baseFnEnv name args
      let env1 : Env := update (fun i => argVals[i]?.getD 0) (f.params.length + 1)
        (m.eval (fun i => argVals[i]?.getD 0))
      have hPresArity : inner.preservesBelow f.params.length = true :=
        Flow.preservesBelow_mono hPres
      have hM0 : env1 (f.params.length + 1) = m.eval (fun i => argVals[i]?.getD 0) := by simp [env1, update]
      have hEntryValid : FactsHold
          (bindingFacts (f.params.length + 1) m ++ f.preconditions.map (filterAvoids (f.params.length + 1)))
          env1 :=
        FactsHold.bind hPre (f.params.length + 1) m
      have hSelfFits : ∀ args', args'.length = f.params.length →
          (∀ p ∈ f.preconditions, p.Holds (fun i => args'[i]?.getD 0)) →
          m.eval (fun i => args'[i]?.getD 0) < m.eval (fun i => argVals[i]?.getD 0) →
          recEnv1 f.name args' = recEnv2 f.name args' ∧
          recEnv1 f.name args' < 2 ^ f.resultWidth.bits ∧
          ∀ q ∈ f.postconditions, q.Holds (fun i => if i < args'.length then args'[i]?.getD 0 else recEnv1 f.name args') := by
        intro args' hLen' hPre' hLtM
        have h1 := ih fuel' args' hLen' hPre' (by omega) (by omega)
        have h2 := ih (m.eval (fun i => argVals[i]?.getD 0)) args' hLen' hPre' (by omega) hLtM
        refine ⟨?_, by simpa [recEnv1] using h1.1, by simpa [recEnv1] using h1.2.1⟩
        dsimp [recEnv1, recEnv2]
        rw [h1.2.2, h2.2.2]
      have hBody := AcceptedBlock.ret_holds_rec hFreshName hPrior
        (fun name args hNe => by simp [recEnv1, recEnv2, hNe])
        hSelfFits accepted env1 [] hPresArity hM0 hPres hNoUnm hSelf (fun _ h => by cases h) hEntryValid
      have hEval1 : evalRecFn baseFnEnv f.name f.flow (fuel' + 1) argVals =
          match inner.runAuxWith recEnv1 env1 with
          | .ret v => v
          | .cont _ => 0 := by
        show (match f.flow.runAuxWith recEnv1 (fun i => argVals[i]?.getD 0) with
          | .ret v => v
          | .cont _ => 0) = _
        rw [hFlow]
        rfl
      have hEval2 : evalRecFn baseFnEnv f.name f.flow (m.eval (fun i => argVals[i]?.getD 0) + 1) argVals =
          match inner.runAuxWith recEnv2 env1 with
          | .ret v => v
          | .cont _ => 0 := by
        show (match f.flow.runAuxWith recEnv2 (fun i => argVals[i]?.getD 0) with
          | .ret v => v
          | .cont _ => 0) = _
        rw [hFlow]
        rfl
      show let v := evalRecFn baseFnEnv f.name f.flow (fuel' + 1) argVals;
        v < 2 ^ f.resultWidth.bits ∧
          (∀ (q : LawProp), q ∈ f.postconditions →
            LawProp.Holds (fun i => if i < argVals.length then argVals[i]?.getD 0 else v) q) ∧
          v = evalRecFn baseFnEnv f.name f.flow (m.eval (fun i => argVals[i]?.getD 0) + 1) argVals
      dsimp only
      rw [hEval1, hEval2]
      cases hR : inner.runAuxWith recEnv1 env1 with
      | cont env' =>
        exfalso
        obtain ⟨_, _, hSome, _⟩ := hBody.1 env' hR
        cases hSome
      | ret v =>
        obtain ⟨hEq2, hLt, hPost⟩ := hBody.2 v hR
        have hPost' : ∀ q ∈ f.postconditions, q.Holds (fun i => if i < argVals.length then argVals[i]?.getD 0 else v) := by
          intro q hq
          have hEnvEq : (fun i => if i < argVals.length then argVals[i]?.getD 0 else v) =
              (fun i => if i < f.params.length then env1 i else v) := by
            funext i; split
            · next hi =>
              have hiP : i < f.params.length := hLen ▸ hi
              simp only [hiP, ↓reduceIte, env1, update, show i ≠ f.params.length + 1 by omega]
            · next hi =>
              have hiP : ¬ i < f.params.length := hLen ▸ hi
              simp [hiP]
          rw [hEnvEq]
          exact hPost q hq
        refine ⟨hLt, hPost', ?_⟩
        rw [hEq2]

theorem VerifiedFn.rec_fits {package : CheckedSnapshot} {prior : List CalleeSummary}
    {baseFnEnv : FnEnv} (hPrior : FnFits baseFnEnv prior) (f : VerifiedFn)
    (m : LawExpr) (inner : Flow)
    (hRec : f.measure = some m)
    (hFlow : f.flow = .bind (f.params.length + 1) m inner)
    (hFreshName : f.name ∉ prior.map (·.name))
    (hPres : inner.preservesBelow (f.params.length + 2) = true)
    (hNoUnm : inner.hasNoUnmeasured = true)
    (hSelf : inner.selfCallsGuarded f.name (f.params.length + 1) m = true)
    (accepted : AcceptedBlock package (f.summary :: prior)
      (fnRetEnsures f.params.length f.resultWidth f.postconditions)
      (bindingFacts (f.params.length + 1) m ++ f.preconditions.map (filterAvoids (f.params.length + 1)))
      inner none) :
    FnFits (extendFnEnv baseFnEnv f) (f.summary :: prior) := by
  intro s hs argVals hLen hPre
  rcases List.mem_cons.mp hs with rfl | hOld
  · dsimp [extendFnEnv, VerifiedFn.semantics, VerifiedFn.summary]
    rw [hRec]
    simp only [↓reduceIte]
    have hSpec := evalRecFn_spec hPrior f m inner hFlow hFreshName hPres hNoUnm hSelf accepted
      (m.eval (fun i => argVals[i]?.getD 0) + 1)
      (m.eval (fun i => argVals[i]?.getD 0) + 1)
      argVals hLen hPre (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    exact ⟨hSpec.1, hSpec.2.1⟩
  · have hNe : s.name ≠ f.name := fun hEq => hFreshName (hEq ▸ List.mem_map_of_mem hOld)
    simpa [extendFnEnv, hNe] using hPrior s hOld argVals hLen hPre

private def damagePackage : CheckedSnapshot :=
  ⟨⟨1, "main", [
    ⟨"Combat", "pub law damage_never_heals(hp: u32, dmg: u32) { always hp -| dmg <= hp }"⟩,
    ⟨"main", "import Combat"⟩]⟩, rfl, by decide, by decide, []⟩

private def damageFlow (initializer : LawExpr) : Flow :=
  .bind 2 initializer
    (.application "main" (some "Combat") "damage_never_heals"
      [⟨.u32, .local 0⟩, ⟨.u32, .local 1⟩]
      (.assertion [⟨"hp", .u32⟩, ⟨"dmg", .u32⟩, ⟨"after", .u32⟩]
        ["always", "after", "<=", "hp"] (.ret (.var 2))))

private def checksDamage (initializer : LawExpr) : Bool :=
  match (damageFlow initializer).check damagePackage
      [.lt (.var 0) (.const (2 ^ 32)), .lt (.var 1) (.const (2 ^ 32))] with
  | .ok _ => true
  | .error _ => false

#guard checksDamage (.sub (.var 0) (.var 1))
#guard !checksDamage (.var 1)

mutual
  /-- Unbounded big-step operational semantics for `Flow`, covering width casts,
      strict IEEE-754 float operations, and unmeasured loops. -/
  inductive Flow.Evaluates (fnEnv : FnEnv) : Flow → Env → ExecResult Env → Prop where
    | ret {env value} :
        Flow.Evaluates fnEnv (.ret value) env (.ret (value.eval env))
    | cont {env} :
        Flow.Evaluates fnEnv .cont env (.cont env)
    | unreachable {env locals} :
        Flow.Evaluates fnEnv (.unreachable locals) env (.ret 0)
    | bind {env id value next res} :
        Flow.Evaluates fnEnv next (update env id (value.eval env)) res →
        Flow.Evaluates fnEnv (.bind id value next) env res
    | castWidth {env id src dst value next res} :
        Flow.Evaluates fnEnv next (update env id (castWidthValue src dst (value.eval env))) res →
        Flow.Evaluates fnEnv (.castWidth id src dst value next) env res
    | floatBin {env id kind op lhs rhs next res} :
        Flow.Evaluates fnEnv next (update env id (floatBinValue kind op (lhs.eval env) (rhs.eval env))) res →
        Flow.Evaluates fnEnv (.floatBin id kind op lhs rhs next) env res
    | callBind {env id callee args next res} :
        Flow.Evaluates fnEnv next (update env id (fnEnv callee (args.map (·.eval env)))) res →
        Flow.Evaluates fnEnv (.callBind id callee args next) env res
    | branch_true {env guard yes no res} :
        guard.evalBool env = true →
        Flow.Evaluates fnEnv yes env res →
        Flow.Evaluates fnEnv (.branch guard yes no) env res
    | branch_false {env guard yes no res} :
        guard.evalBool env = false →
        Flow.Evaluates fnEnv no env res →
        Flow.Evaluates fnEnv (.branch guard yes no) env res
    | ifJoin_true_ret {env guard yes no next v} :
        guard.evalBool env = true →
        Flow.Evaluates fnEnv yes env (.ret v) →
        Flow.Evaluates fnEnv (.ifJoin guard yes no next) env (.ret v)
    | ifJoin_false_ret {env guard yes no next v} :
        guard.evalBool env = false →
        Flow.Evaluates fnEnv no env (.ret v) →
        Flow.Evaluates fnEnv (.ifJoin guard yes no next) env (.ret v)
    | ifJoin_true_cont {env guard yes no next env' res} :
        guard.evalBool env = true →
        Flow.Evaluates fnEnv yes env (.cont env') →
        Flow.Evaluates fnEnv next env' res →
        Flow.Evaluates fnEnv (.ifJoin guard yes no next) env res
    | ifJoin_false_cont {env guard yes no next env' res} :
        guard.evalBool env = false →
        Flow.Evaluates fnEnv no env (.cont env') →
        Flow.Evaluates fnEnv next env' res →
        Flow.Evaluates fnEnv (.ifJoin guard yes no next) env res
    | whileLoop_false {env guard modified invariants measure body updates next res} :
        guard.evalBool env = false →
        Flow.Evaluates fnEnv next env res →
        Flow.Evaluates fnEnv (.whileLoop guard modified invariants measure body updates next) env res
    | whileLoop_step_ret {env guard modified invariants measure body updates next v} :
        guard.evalBool env = true →
        Flow.Evaluates fnEnv body env (.ret v) →
        Flow.Evaluates fnEnv (.whileLoop guard modified invariants measure body updates next) env (.ret v)
    | whileLoop_step_cont {env guard modified invariants measure body updates next env1 res} :
        guard.evalBool env = true →
        Flow.Evaluates fnEnv body env (.cont env1) →
        Flow.Evaluates fnEnv (.whileLoop guard modified invariants measure body updates next) (applyUpdates updates env1) res →
        Flow.Evaluates fnEnv (.whileLoop guard modified invariants measure body updates next) env res
    | whileUnmeasured_false {env guard modified invariants body updates next res} :
        guard.evalBool env = false →
        Flow.Evaluates fnEnv next env res →
        Flow.Evaluates fnEnv (.whileUnmeasured guard modified invariants body updates next) env res
    | whileUnmeasured_step_ret {env guard modified invariants body updates next v} :
        guard.evalBool env = true →
        Flow.Evaluates fnEnv body env (.ret v) →
        Flow.Evaluates fnEnv (.whileUnmeasured guard modified invariants body updates next) env (.ret v)
    | whileUnmeasured_step_cont {env guard modified invariants body updates next env1 res} :
        guard.evalBool env = true →
        Flow.Evaluates fnEnv body env (.cont env1) →
        Flow.Evaluates fnEnv (.whileUnmeasured guard modified invariants body updates next) (applyUpdates updates env1) res →
        Flow.Evaluates fnEnv (.whileUnmeasured guard modified invariants body updates next) env res
    | forRange_ret {env idx lo hi modified invariants body updates next v} :
        Flow.ForEvaluates fnEnv idx body updates (hi.eval env - lo.eval env) (update env idx (lo.eval env)) (.ret v) →
        Flow.Evaluates fnEnv (.forRange idx lo hi modified invariants body updates next) env (.ret v)
    | forRange_cont {env idx lo hi modified invariants body updates next env' res} :
        Flow.ForEvaluates fnEnv idx body updates (hi.eval env - lo.eval env) (update env idx (lo.eval env)) (.cont env') →
        Flow.Evaluates fnEnv next env' res →
        Flow.Evaluates fnEnv (.forRange idx lo hi modified invariants body updates next) env res
    | obligations {env goals next res} :
        Flow.Evaluates fnEnv next env res →
        Flow.Evaluates fnEnv (.obligations goals next) env res
    | assertion {env locals clauses next res} :
        Flow.Evaluates fnEnv next env res →
        Flow.Evaluates fnEnv (.assertion locals clauses next) env res
    | application {env caller qualifier name args next res} :
        Flow.Evaluates fnEnv next env res →
        Flow.Evaluates fnEnv (.application caller qualifier name args next) env res

  inductive Flow.ForEvaluates (fnEnv : FnEnv) :
      Nat → Flow → List (Nat × LawExpr) → Nat → Env → ExecResult Env → Prop where
    | zero {idx body updates env} :
        Flow.ForEvaluates fnEnv idx body updates 0 env (.cont env)
    | step_ret {idx body updates steps env v} :
        Flow.Evaluates fnEnv body env (.ret v) →
        Flow.ForEvaluates fnEnv idx body updates (steps + 1) env (.ret v)
    | step_cont {idx body updates steps env env1 res} :
        Flow.Evaluates fnEnv body env (.cont env1) →
        Flow.ForEvaluates fnEnv idx body updates steps
          (applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env1) res →
        Flow.ForEvaluates fnEnv idx body updates (steps + 1) env res
end

def EnvFitsWidths (widths : Nat → Width) (env : Env) : Prop :=
  ∀ i, env i < 2 ^ (widths i).bits

private theorem update_fitsWidths {wmap : Nat → Width} {env : Env}
    (hEnv : EnvFitsWidths wmap env) {id val : Nat} (hVal : val < 2 ^ (wmap id).bits) :
    EnvFitsWidths wmap (update env id val) := by
  intro i
  unfold update
  split
  · next hEq => subst hEq; exact hVal
  · exact hEnv i

private theorem applyUpdates_fitsWidths {wmap : Nat → Width} (updates : List (Nat × LawExpr))
    {env : Env} (hEnv : EnvFitsWidths wmap env)
    (hUpd : ∀ p ∈ updates, p.2.eval env < 2 ^ (wmap p.1).bits) :
    EnvFitsWidths wmap (applyUpdates updates env) := by
  intro i
  dsimp [applyUpdates, argumentsEnv, updatesSubst]
  cases hFind : updates.find? (fun p => p.1 == i) with
  | none => exact hEnv i
  | some p =>
    have hMem := List.mem_of_find?_eq_some hFind
    have hEq : p.1 = i := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × LawExpr => p.1 == i) hFind)
    simpa [hEq] using hUpd p hMem

inductive Flow.WidthSafe (widths : Nat → Width) (fnEnv : FnEnv) : Flow → Prop where
  | ret {value} : Flow.WidthSafe widths fnEnv (.ret value)
  | cont : Flow.WidthSafe widths fnEnv .cont
  | unreachable {locals} : Flow.WidthSafe widths fnEnv (.unreachable locals)
  | bind {id value next} :
      (∀ env, EnvFitsWidths widths env → value.eval env < 2 ^ (widths id).bits) →
      Flow.WidthSafe widths fnEnv next →
      Flow.WidthSafe widths fnEnv (.bind id value next)
  | castWidth {id src dst value next} :
      widths id = dst →
      Flow.WidthSafe widths fnEnv next →
      Flow.WidthSafe widths fnEnv (.castWidth id src dst value next)
  | floatBin {id kind op lhs rhs next} :
      widths id = .float kind →
      Flow.WidthSafe widths fnEnv next →
      Flow.WidthSafe widths fnEnv (.floatBin id kind op lhs rhs next)
  | callBind {id callee args next} :
      (∀ env, EnvFitsWidths widths env → fnEnv callee (args.map (·.eval env)) < 2 ^ (widths id).bits) →
      Flow.WidthSafe widths fnEnv next →
      Flow.WidthSafe widths fnEnv (.callBind id callee args next)
  | branch {guard yes no} :
      Flow.WidthSafe widths fnEnv yes →
      Flow.WidthSafe widths fnEnv no →
      Flow.WidthSafe widths fnEnv (.branch guard yes no)
  | ifJoin {guard yes no next} :
      Flow.WidthSafe widths fnEnv yes →
      Flow.WidthSafe widths fnEnv no →
      Flow.WidthSafe widths fnEnv next →
      Flow.WidthSafe widths fnEnv (.ifJoin guard yes no next)
  | whileLoop {guard modified invariants measure body updates next} :
      Flow.WidthSafe widths fnEnv body →
      (∀ env, EnvFitsWidths widths env → ∀ p ∈ updates, p.2.eval env < 2 ^ (widths p.1).bits) →
      Flow.WidthSafe widths fnEnv next →
      Flow.WidthSafe widths fnEnv (.whileLoop guard modified invariants measure body updates next)
  | whileUnmeasured {guard modified invariants body updates next} :
      Flow.WidthSafe widths fnEnv body →
      (∀ env, EnvFitsWidths widths env → ∀ p ∈ updates, p.2.eval env < 2 ^ (widths p.1).bits) →
      Flow.WidthSafe widths fnEnv next →
      Flow.WidthSafe widths fnEnv (.whileUnmeasured guard modified invariants body updates next)
  | forRange {idx lo hi modified invariants body updates next} :
      (∀ env, EnvFitsWidths widths env → lo.eval env < 2 ^ (widths idx).bits) →
      Flow.WidthSafe widths fnEnv body →
      (∀ env, EnvFitsWidths widths env → ∀ p ∈ ((idx, .add (.var idx) (.const 1)) :: updates),
        p.2.eval env < 2 ^ (widths p.1).bits) →
      Flow.WidthSafe widths fnEnv next →
      Flow.WidthSafe widths fnEnv (.forRange idx lo hi modified invariants body updates next)
  | obligations {goals next} :
      Flow.WidthSafe widths fnEnv next →
      Flow.WidthSafe widths fnEnv (.obligations goals next)
  | assertion {locals clauses next} :
      Flow.WidthSafe widths fnEnv next →
      Flow.WidthSafe widths fnEnv (.assertion locals clauses next)
  | application {caller qualifier name args next} :
      Flow.WidthSafe widths fnEnv next →
      Flow.WidthSafe widths fnEnv (.application caller qualifier name args next)

private theorem Flow.preserves_widths_aux {widths : Nat → Width} {fnEnv : FnEnv} :
    ∀ {flow : Flow} {env : Env} {res : ExecResult Env},
      Flow.Evaluates fnEnv flow env res →
      Flow.WidthSafe widths fnEnv flow →
      EnvFitsWidths widths env →
      ∀ env', res = .cont env' → EnvFitsWidths widths env' := by
  refine @Flow.Evaluates.rec fnEnv
    (motive_1 := fun flow env res _ =>
      Flow.WidthSafe widths fnEnv flow → EnvFitsWidths widths env →
      ∀ env', res = .cont env' → EnvFitsWidths widths env')
    (motive_2 := fun idx body updates _ env res _ =>
      Flow.WidthSafe widths fnEnv body →
      (∀ e, EnvFitsWidths widths e → ∀ p ∈ ((idx, .add (.var idx) (.const 1)) :: updates),
        p.2.eval e < 2 ^ (widths p.1).bits) →
      EnvFitsWidths widths env →
      ∀ env', res = .cont env' → EnvFitsWidths widths env')
    (ret := fun _ _ _ h => by cases h)
    (cont := fun _ hEnv _ h => by cases h; exact hEnv)
    (unreachable := fun _ _ _ h => by cases h)
    (bind := fun _ ih hSafe hEnv env' h => by
      cases hSafe with | bind hVal hNext => exact ih hNext (update_fitsWidths hEnv (hVal _ hEnv)) env' h)
    (castWidth := fun {env id src dst value next res} _ ih hSafe hEnv env' h => by
      cases hSafe with
      | castWidth hDst hNext =>
        have hLt : castWidthValue src dst (value.eval env) < 2 ^ (widths id).bits := by
          rw [hDst]; exact castWidthValue_lt src dst _
        exact ih hNext (update_fitsWidths hEnv hLt) env' h)
    (floatBin := fun {env id kind op lhs rhs next res} _ ih hSafe hEnv env' h => by
      cases hSafe with
      | floatBin hKind hNext =>
        have hLt : floatBinValue kind op (lhs.eval env) (rhs.eval env) < 2 ^ (widths id).bits := by
          rw [hKind]; exact floatBinValue_lt kind op _ _
        exact ih hNext (update_fitsWidths hEnv hLt) env' h)
    (callBind := fun _ ih hSafe hEnv env' h => by
      cases hSafe with | callBind hCall hNext => exact ih hNext (update_fitsWidths hEnv (hCall _ hEnv)) env' h)
    (branch_true := fun _ _ ih hSafe hEnv env' h => by
      cases hSafe with | branch hY _ => exact ih hY hEnv env' h)
    (branch_false := fun _ _ ih hSafe hEnv env' h => by
      cases hSafe with | branch _ hN => exact ih hN hEnv env' h)
    (ifJoin_true_ret := fun _ _ _ _ _ _ h => by cases h)
    (ifJoin_false_ret := fun _ _ _ _ _ _ h => by cases h)
    (ifJoin_true_cont := fun _ _ _ ihY ihN hSafe hEnv env'' h => by
      cases hSafe with | ifJoin hY _ hNext => exact ihN hNext (ihY hY hEnv _ rfl) env'' h)
    (ifJoin_false_cont := fun _ _ _ ihN ihNext hSafe hEnv env'' h => by
      cases hSafe with | ifJoin _ hN hNext => exact ihNext hNext (ihN hN hEnv _ rfl) env'' h)
    (whileLoop_false := fun _ _ ih hSafe hEnv env' h => by
      cases hSafe with | whileLoop _ _ hNext => exact ih hNext hEnv env' h)
    (whileLoop_step_ret := fun _ _ _ _ _ _ h => by cases h)
    (whileLoop_step_cont := fun {env guard modified invariants measure body updates next env1 res} _ _ _ ihB ihLoop hSafe hEnv env' h => by
      cases hSafe with
      | whileLoop hB hUpd hNext =>
        have hEnv1 := ihB hB hEnv _ rfl
        exact ihLoop (.whileLoop hB hUpd hNext) (applyUpdates_fitsWidths _ hEnv1 (hUpd _ hEnv1)) env' h)
    (whileUnmeasured_false := fun _ _ ih hSafe hEnv env' h => by
      cases hSafe with | whileUnmeasured _ _ hNext => exact ih hNext hEnv env' h)
    (whileUnmeasured_step_ret := fun _ _ _ _ _ _ h => by cases h)
    (whileUnmeasured_step_cont := fun {env guard modified invariants body updates next env1 res} _ _ _ ihB ihLoop hSafe hEnv env' h => by
      cases hSafe with
      | whileUnmeasured hB hUpd hNext =>
        have hEnv1 := ihB hB hEnv _ rfl
        exact ihLoop (.whileUnmeasured hB hUpd hNext) (applyUpdates_fitsWidths _ hEnv1 (hUpd _ hEnv1)) env' h)
    (forRange_ret := fun _ _ _ _ _ h => by cases h)
    (forRange_cont := fun _ _ ihFor ihNext hSafe hEnv env'' h => by
      cases hSafe with
      | forRange hLo hB hUpd hNext =>
        exact ihNext hNext (ihFor hB hUpd (update_fitsWidths hEnv (hLo _ hEnv)) _ rfl) env'' h)
    (obligations := fun _ ih hSafe hEnv env' h => by
      cases hSafe with | obligations hNext => exact ih hNext hEnv env' h)
    (assertion := fun _ ih hSafe hEnv env' h => by
      cases hSafe with | assertion hNext => exact ih hNext hEnv env' h)
    (application := fun _ ih hSafe hEnv env' h => by
      cases hSafe with | application hNext => exact ih hNext hEnv env' h)
    (zero := fun _ _ hEnv _ h => by cases h; exact hEnv)
    (step_ret := fun _ _ _ _ _ _ h => by cases h)
    (step_cont := fun _ _ ihB ihRest hB hUpd hEnv env' h => by
      have hEnv1 := ihB hB hEnv _ rfl
      exact ihRest hB hUpd (applyUpdates_fitsWidths _ hEnv1 (hUpd _ hEnv1)) env' h)

theorem Flow.preserves_widths {widths : Nat → Width} {fnEnv : FnEnv} {flow : Flow}
    (hSafe : Flow.WidthSafe widths fnEnv flow) {env env' : Env}
    (hEnv : EnvFitsWidths widths env)
    (hEval : Flow.Evaluates fnEnv flow env (.cont env')) :
    EnvFitsWidths widths env' :=
  Flow.preserves_widths_aux hEval hSafe hEnv env' rfl

private def strictFloatResult (op : Aethel.StrictFloat.BinOp) (lhs rhs : Nat) : Flow :=
  .floatBin 0 .f32 op (.const lhs) (.const rhs) (.ret (.var 0))

example : Flow.run (fun _ => 0) (strictFloatResult .add 0x3f800000 0x40000000) = 0x40400000 := rfl
example : Flow.run (fun _ => 0) (strictFloatResult .sub 0x40400000 0x3f800000) = 0x40000000 := rfl
example : Flow.run (fun _ => 0) (strictFloatResult .mul 0x3fc00000 0x40000000) = 0x40400000 := rfl
example : Flow.run (fun _ => 0) (strictFloatResult .div 0x40400000 0x40000000) = 0x3fc00000 := rfl

example (flow : Flow) (env : Env) :
    flow.erase.runAux env = flow.runAux env := by
  exact flow.erase_runAuxWith (fun _ _ => 0) env

end Aethel.PointPackage

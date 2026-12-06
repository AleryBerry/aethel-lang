import Aethel.Laws.PointDeclarations
import Aethel.Laws.ExecutionProofs

namespace Aethel.PointPackage

open LawAutoProver PointLaws

/-- An annotation retains both its source meaning and the fact context at
    its position. Only the executable scalar operations enter runtime code. -/
inductive Flow where
  | ret (value : LawExpr)
  | bind (id : Nat) (value : LawExpr) (next : Flow)
  | branch (guard : LawProp) (yes no : Flow)
  | obligations (goals : List LawProp) (next : Flow)
  | assertion (locals : List Parameter) (clauses : List String) (next : Flow)
  | application (caller : String) (qualifier : Option String) (name : String)
      (arguments : List Argument) (next : Flow)

def Flow.erase : Flow → Code
  | .ret value => .ret value
  | .bind id value next => .bind id value next.erase
  | .branch guard yes no => .branch guard yes.erase no.erase
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next => next.erase

/-- Execute scalar operations and pass through compile-time annotations. -/
def Flow.run (env : Env) : Flow → Nat
  | .ret value => value.eval env
  | .bind id value next => next.run (update env id (value.eval env))
  | .branch guard yes no => if guard.evalBool env then yes.run env else no.run env
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next => next.run env

theorem Flow.erase_run (flow : Flow) (env : Env) :
    flow.erase.run env = flow.run env := by
  induction flow generalizing env with
  | ret => rfl
  | bind id value next ih => exact ih _
  | branch guard yes no ihYes ihNo =>
    simp [Flow.erase, Flow.run, Code.run, ihYes, ihNo]
  | obligations goals next ih => exact ih _
  | assertion locals clauses next ih => exact ih _
  | application caller qualifier name arguments next ih => exact ih _

abbrev FactsHold (facts : List LawProp) (env : Env) := ∀ p ∈ facts, p.Holds env

/-- A proof tree indexed by the exact flow and the facts available at its
    entry. Every site is paired with the checked facts it exports. -/
inductive Accepted (package : CheckedSnapshot) : List LawProp → Flow → Type where
  | ret : Accepted package facts (.ret value)
  | bind {id : Nat} :
      Accepted package (bindingFacts id value ++ facts.filter (LawProp.avoids id)) next →
      Accepted package facts (.bind id value next)
  | branch {guard : LawProp} :
      Accepted package (guard :: facts) yes →
      Accepted package (.not guard :: facts) no →
      Accepted package facts (.branch guard yes no)
  | obligations (site : CheckedSite facts) :
      checkGoals facts goals = .ok site →
      Accepted package (site.conclusions ++ facts) next →
      Accepted package facts (.obligations goals next)
  | assertion (site : CheckedSite facts) :
      checkInline locals facts clauses = .ok site →
      Accepted package (site.conclusions ++ facts) next →
      Accepted package facts (.assertion locals clauses next)
  | application (site : CheckedSite facts) :
      checkNamed package caller qualifier name arguments facts = .ok site →
      Accepted package (site.conclusions ++ facts) next →
      Accepted package facts (.application caller qualifier name arguments next)

def Flow.check (package : CheckedSnapshot) (facts : List LawProp) :
    (flow : Flow) → Except String (Accepted package facts flow)
  | .ret _ => .ok .ret
  | .bind id value next => do
    return .bind (← next.check package (bindingFacts id value ++ facts.filter (LawProp.avoids id)))
  | .branch guard yes no => do
    return .branch (← yes.check package (guard :: facts)) (← no.check package (.not guard :: facts))
  | .obligations goals next =>
    match evidence : checkGoals facts goals with
    | .error message => .error message
    | .ok site => do
      return .obligations site evidence (← next.check package (site.conclusions ++ facts))
  | .assertion locals clauses next =>
    match evidence : checkInline locals facts clauses with
    | .error message => .error message
    | .ok site => do
      return .assertion site evidence (← next.check package (site.conclusions ++ facts))
  | .application caller qualifier name arguments next =>
    match evidence : checkNamed package caller qualifier name arguments facts with
    | .error message => .error message
    | .ok site => do
      return .application site evidence (← next.check package (site.conclusions ++ facts))

theorem FactsHold.cons {facts : List LawProp} {env : Env} {p : LawProp}
    (valid : FactsHold facts env) (holds : p.Holds env) : FactsHold (p :: facts) env := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | member
  · exact holds
  · exact valid q member

theorem FactsHold.bind {facts : List LawProp} {env : Env} (valid : FactsHold facts env)
    (id : Nat) (value : LawExpr) :
    FactsHold (bindingFacts id value ++ facts.filter (LawProp.avoids id))
      (update env id (value.eval env)) := by
  intro p hp
  rcases List.mem_append.mp hp with fresh | retained
  · exact bindingFacts_sound env id value p fresh
  · obtain ⟨old, untouched⟩ := List.mem_filter.mp retained
    exact (LawProp.holds_update_of_avoids p env id (value.eval env) untouched).mpr (valid p old)

theorem CheckedSite.extend {facts : List LawProp} (site : CheckedSite facts)
    (env : Env) (valid : FactsHold facts env) : FactsHold (site.conclusions ++ facts) env := by
  intro p hp
  rcases List.mem_append.mp hp with new | old
  · exact site.sound env valid p new
  · exact valid p old

/-- Interpret the annotation trace over the branch selected by execution.
    The proposition includes each site's conclusions when execution visits it. -/
def Accepted.TraceSafe {package : CheckedSnapshot} {facts : List LawProp} {flow : Flow}
    (env : Env) : Accepted package facts flow → Prop
  | .ret => True
  | .bind (id := id) (value := value) next => next.TraceSafe (update env id (value.eval env))
  | .branch (guard := guard) yes no =>
    (guard.Holds env → yes.TraceSafe env) ∧ (¬ guard.Holds env → no.TraceSafe env)
  | .obligations site _ next | .assertion site _ next | .application site _ next =>
    FactsHold site.conclusions env ∧ next.TraceSafe env

theorem Accepted.traceSafe {package : CheckedSnapshot} {facts : List LawProp} {flow : Flow}
    (accepted : Accepted package facts flow) (env : Env) (valid : FactsHold facts env) :
    accepted.TraceSafe env := by
  induction accepted generalizing env with
  | ret => trivial
  | bind next ih => exact ih _ (valid.bind _ _)
  | branch yes no ihYes ihNo =>
    exact ⟨fun h => ihYes env (valid.cons h), fun h => ihNo env (valid.cons h)⟩
  | obligations site evidence next ih | assertion site evidence next ih | application site evidence next ih =>
    exact ⟨site.sound env valid, ih env (site.extend env valid)⟩

/-- The runtime visits proof sites without consulting proof evidence. The
    path records descent through the flow, with 1 marking the false edge. -/
def Flow.visits (env : Env) (path : List Nat) : Flow → List (List Nat × Env)
  | .ret _ => []
  | .bind id value next => next.visits (update env id (value.eval env)) (0 :: path)
  | .branch guard yes no =>
    if guard.evalBool env then yes.visits env (0 :: path) else no.visits env (1 :: path)
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next =>
    (path, env) :: next.visits env (0 :: path)

/-- The evidence tree supplies the exact propositions associated with each
    occurrence, in the order selected by the independent runtime traversal. -/
def Accepted.goalsAtVisits {package : CheckedSnapshot} {facts : List LawProp} {flow : Flow}
    (env : Env) (path : List Nat) :
    Accepted package facts flow → List ((List Nat × Env) × List LawProp)
  | .ret => []
  | .bind (id := id) (value := value) next =>
    next.goalsAtVisits (update env id (value.eval env)) (0 :: path)
  | .branch (guard := guard) yes no =>
    if guard.evalBool env then yes.goalsAtVisits env (0 :: path)
    else no.goalsAtVisits env (1 :: path)
  | .obligations site _ next | .assertion site _ next | .application site _ next =>
    ((path, env), site.conclusions) :: next.goalsAtVisits env (0 :: path)

theorem Accepted.goals_cover_visits {package : CheckedSnapshot} {facts : List LawProp} {flow : Flow}
    (accepted : Accepted package facts flow) (env : Env) (path : List Nat) :
    (accepted.goalsAtVisits env path).map Prod.fst = flow.visits env path := by
  induction accepted generalizing env path with
  | ret => rfl
  | bind next ih => exact ih _ _
  | branch yes no ihYes ihNo =>
    simp only [Accepted.goalsAtVisits, Flow.visits]
    split <;> first | exact ihYes _ _ | exact ihNo _ _
  | obligations site proof next ih | assertion site proof next ih | application site proof next ih =>
    simp [Accepted.goalsAtVisits, Flow.visits, ih]

theorem Accepted.visit_goals_hold {package : CheckedSnapshot} {facts : List LawProp} {flow : Flow}
    (accepted : Accepted package facts flow) (env : Env) (path : List Nat)
    (valid : FactsHold facts env) :
    ∀ event ∈ accepted.goalsAtVisits env path, FactsHold event.2 event.1.2 := by
  induction accepted generalizing env path with
  | ret => simp [Accepted.goalsAtVisits]
  | bind next ih => exact ih _ _ (valid.bind _ _)
  | branch yes no ihYes ihNo =>
    simp only [Accepted.goalsAtVisits]
    split
    · rename_i h
      exact ihYes _ _ (valid.cons ((LawProp.evalBool_eq_true_iff _ _).mp h))
    · rename_i h
      exact ihNo _ _ (valid.cons (fun hp => h ((LawProp.evalBool_eq_true_iff _ _).mpr hp)))
  | obligations site proof next ih | assertion site proof next ih | application site proof next ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · exact site.sound env valid
    · exact ih _ _ (site.extend env valid) event later

theorem Accepted.every_visit_checked {package : CheckedSnapshot} {facts : List LawProp}
    {flow : Flow} (accepted : Accepted package facts flow) (env : Env)
    (valid : FactsHold facts env) :
    ∀ event ∈ flow.visits env [], ∃ observation ∈ accepted.goalsAtVisits env [],
      observation.1 = event ∧ FactsHold observation.2 event.2 := by
  intro event member
  obtain ⟨witness, found, agrees, holds⟩ :=
    ExecutionProofs.cover_visits Prod.fst (fun observation => FactsHold observation.2 observation.1.2)
      (accepted.goals_cover_visits env []) (accepted.visit_goals_hold env [] valid) event member
  exact ⟨witness, found, agrees, agrees ▸ holds⟩

private def damagePackage : CheckedSnapshot :=
  ⟨⟨1, "main", [
    ⟨"Combat", "pub law damage_never_heals(hp: u32, dmg: u32) { always hp -| dmg <= hp }"⟩,
    ⟨"main", "import Combat"⟩]⟩, rfl, by decide, by decide⟩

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

end Aethel.PointPackage

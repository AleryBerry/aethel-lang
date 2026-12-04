import Init.Data.List.FinRange
namespace Aethel.MeasuredLoop

/-- A typed statement preserves the environment invariant at its boundary. -/
structure Statement (Env : Type) (Valid : Env → Prop) where
  execute : Env → Env
  preserves : ∀ env, Valid env → Valid (execute env)

def executeBlock {Env : Type} {Valid : Env → Prop}
    (body : List (Statement Env Valid)) (env : Env) : Env :=
  body.foldl (fun current stmt => stmt.execute current) env

theorem executeBlock_preserves {Env : Type} {Valid : Env → Prop}
    (body : List (Statement Env Valid)) (env : Env) (valid : Valid env) :
    Valid (executeBlock body env) := by
  induction body generalizing env with
  | nil => exact valid
  | cons stmt body ih =>
    exact ih (stmt.execute env) (stmt.preserves env valid)

/-- The guarded small step executes one complete block. -/
inductive Step {Env : Type} {Valid : Env → Prop}
    (guard : Env → Bool) (body : List (Statement Env Valid)) : Env → Env → Prop where
  | iterate : guard env = true → Step guard body env (executeBlock body env)

theorem progress {Env : Type} {Valid : Env → Prop}
    (guard : Env → Bool) (body : List (Statement Env Valid)) (env : Env) :
    guard env = false ∨ ∃ next, Step guard body env next := by
  cases h : guard env with
  | false => exact .inl rfl
  | true => exact .inr ⟨executeBlock body env, .iterate h⟩

theorem Step.preserves {Env : Type} {Valid : Env → Prop}
    {guard : Env → Bool} {body : List (Statement Env Valid)} {env next : Env}
    (step : Step guard body env next) (valid : Valid env) : Valid next := by
  cases step
  exact executeBlock_preserves body env valid

/-- Finite loop executions are defined independently of the termination measure. -/
inductive Runs {Env : Type} {Valid : Env → Prop}
    (guard : Env → Bool) (body : List (Statement Env Valid)) : Env → Env → Prop where
  | exit : guard env = false → Runs guard body env env
  | iterate : guard env = true → Runs guard body (executeBlock body env) result →
      Runs guard body env result

theorem terminates {Env : Type} {Valid : Env → Prop}
    (guard : Env → Bool) (body : List (Statement Env Valid)) (measure : Env → Nat)
    (decreases : ∀ env, Valid env → guard env = true →
      measure (executeBlock body env) < measure env)
    (env : Env) (valid : Valid env) :
    ∃ result, Runs guard body env result ∧ Valid result ∧ guard result = false := by
  cases hGuard : guard env with
  | false => exact ⟨env, .exit hGuard, valid, hGuard⟩
  | true =>
    have hDecrease := decreases env valid hGuard
    obtain ⟨result, runs, resultValid, exits⟩ :=
      terminates guard body measure decreases (executeBlock body env)
        (executeBlock_preserves body env valid)
    exact ⟨result, .iterate hGuard runs, resultValid, exits⟩
termination_by measure env

end Aethel.MeasuredLoop

namespace Aethel.MeasuredRecursion

/-- A recursive call can use the typed result to choose its next action. -/
inductive Body (Arg Result : Type) where
  | ret : Result → Body Arg Result
  | call : Arg → (Result → Body Arg Result) → Body Arg Result

def Body.Decreases {Arg Result : Type} (smaller : Arg → Arg → Prop) (arg : Arg) :
    Body Arg Result → Prop
  | .ret _ => True
  | .call next resume => smaller next arg ∧ ∀ value, (resume value).Decreases smaller arg

/-- Big-step semantics independent of the well-founded ordering. -/
inductive Evaluates {Arg Result : Type} (body : Arg → Body Arg Result) :
    Body Arg Result → Result → Prop where
  | ret : Evaluates body (.ret value) value
  | call : Evaluates body (body next) intermediate →
      Evaluates body (resume intermediate) value → Evaluates body (.call next resume) value

/-- Compose two expressions while retaining recursive calls in evaluation order. -/
def Body.then {Arg Result : Type} (resume : Result → Body Arg Result) :
    Body Arg Result → Body Arg Result
  | .ret value => resume value
  | .call next continuation => .call next fun value => (continuation value).then resume

theorem Evaluates.then {Arg Result : Type} {body : Arg → Body Arg Result}
    {code : Body Arg Result} {intermediate final : Result}
    (first : Evaluates body code intermediate)
    {resume : Result → Body Arg Result} (rest : Evaluates body (resume intermediate) final) :
    Evaluates body (code.then resume) final := by
  induction first with
  | ret => exact rest
  | call invoked _ _ ih => exact .call invoked (ih rest)

/-- A finite result type permits checking every continuation, including
ones that are not reached by a particular call. -/
def Body.checkDecrease {Arg : Type} {size : Nat}
    (smaller : Arg → Arg → Prop) [DecidableRel smaller] (arg : Arg) :
    Body Arg (Fin size) → Bool
  | .ret _ => true
  | .call next resume => decide (smaller next arg) &&
      (List.finRange size).all (fun value => (resume value).checkDecrease smaller arg)

theorem Body.checkDecrease_exact {Arg : Type} {size : Nat}
    (smaller : Arg → Arg → Prop) [DecidableRel smaller] (arg : Arg)
    (code : Body Arg (Fin size)) :
    code.checkDecrease smaller arg = true ↔ code.Decreases smaller arg := by
  induction code with
  | ret => simp [checkDecrease, Decreases]
  | call next resume ih =>
    simp only [checkDecrease, Decreases, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    constructor
    · rintro ⟨decreases, returns⟩
      exact ⟨decreases, fun value => (ih value).mp (returns value (List.mem_finRange value))⟩
    · rintro ⟨decreases, returns⟩
      exact ⟨decreases, fun value _ => (ih value).mpr (returns value)⟩

def checkFunction {domain range : Nat} (smaller : Fin domain → Fin domain → Prop)
    [DecidableRel smaller] (body : Fin domain → Body (Fin domain) (Fin range)) : Bool :=
  (List.finRange domain).all fun arg => (body arg).checkDecrease smaller arg

theorem checkFunction_exact {domain range : Nat} (smaller : Fin domain → Fin domain → Prop)
    [DecidableRel smaller] (body : Fin domain → Body (Fin domain) (Fin range)) :
    checkFunction smaller body = true ↔ ∀ arg, (body arg).Decreases smaller arg := by
  simp only [checkFunction, List.all_eq_true, Body.checkDecrease_exact, List.mem_finRange, true_implies]

/-- A mutually recursive call identifies both the declaration and its argument. -/
abbrev GroupArg (functions domain : Nat) := Fin functions × Fin domain

def checkGroup {functions domain range : Nat}
    (smaller : GroupArg functions domain → GroupArg functions domain → Prop)
    [DecidableRel smaller]
    (body : GroupArg functions domain → Body (GroupArg functions domain) (Fin range)) :
    Bool :=
  (List.finRange functions).all fun declaration =>
    (List.finRange domain).all fun argument =>
      (body (declaration, argument)).checkDecrease smaller (declaration, argument)

theorem checkGroup_exact {functions domain range : Nat}
    (smaller : GroupArg functions domain → GroupArg functions domain → Prop)
    [DecidableRel smaller]
    (body : GroupArg functions domain → Body (GroupArg functions domain) (Fin range)) :
    checkGroup smaller body = true ↔ ∀ arg, (body arg).Decreases smaller arg := by
  simp only [checkGroup, List.all_eq_true, Body.checkDecrease_exact, List.mem_finRange, true_implies]
  exact ⟨fun checked (declaration, argument) => checked declaration argument,
    fun checked declaration argument => checked (declaration, argument)⟩

/-- Execute a body using a recursive evaluator available only for smaller
arguments. Continuations remain structurally recursive on the body. -/
def Body.run {Arg Result : Type} {smaller : Arg → Arg → Prop} {arg : Arg}
    (call : (next : Arg) → smaller next arg → Result) :
    (code : Body Arg Result) → code.Decreases smaller arg → Result
  | .ret value, _ => value
  | .call next resume, checked =>
    let value := call next checked.1
    (resume value).run call (checked.2 value)

def run {Arg Result : Type} {smaller : Arg → Arg → Prop}
    (wf : WellFounded smaller) (body : Arg → Body Arg Result)
    (decreases : ∀ arg, (body arg).Decreases smaller arg) : Arg → Result :=
  wf.fix fun arg call => (body arg).run call (decreases arg)

private theorem Body.run_correct {Arg Result : Type} {smaller : Arg → Arg → Prop}
    {arg : Arg} (body : Arg → Body Arg Result)
    (call : (next : Arg) → smaller next arg → Result)
    (sound : ∀ next smallerArg, Evaluates body (body next) (call next smallerArg))
    (code : Body Arg Result) (checked : code.Decreases smaller arg) :
    Evaluates body code (code.run call checked) := by
  induction code with
  | ret value => exact .ret
  | call next resume ih =>
    exact .call (sound next checked.1) (ih _ _)

theorem run_correct {Arg Result : Type} {smaller : Arg → Arg → Prop}
    (wf : WellFounded smaller) (body : Arg → Body Arg Result)
    (decreases : ∀ arg, (body arg).Decreases smaller arg) (arg : Arg) :
    Evaluates body (body arg) (run wf body decreases arg) := by
  induction arg using wf.induction with
  | h arg ih =>
    rw [run, WellFounded.fix_eq]
    exact Body.run_correct body _ ih (body arg) (decreases arg)

/-- Semantic termination for any well-founded argument ordering, including
natural-number measures and lexicographic products. -/
theorem total {Arg Result : Type} {smaller : Arg → Arg → Prop}
    (wf : WellFounded smaller) (body : Arg → Body Arg Result)
    (decreases : ∀ arg, (body arg).Decreases smaller arg)
    (arg : Arg) : ∃ value, Evaluates body (body arg) value :=
  ⟨run wf body decreases arg, run_correct wf body decreases arg⟩

/-- The runtime stack holds typed continuations for suspended calls. -/
abbrev Stack (Arg Result : Type) := List (Result → Body Arg Result)

inductive Step {Arg Result : Type} (body : Arg → Body Arg Result) :
    Body Arg Result → Stack Arg Result → Body Arg Result → Stack Arg Result → Prop where
  | invoke : Step body (.call next resume) stack (body next) (resume :: stack)
  | resume : Step body (.ret value) (continueWith :: stack) (continueWith value) stack

inductive Steps {Arg Result : Type} (body : Arg → Body Arg Result) :
    Body Arg Result → Stack Arg Result → Body Arg Result → Stack Arg Result → Prop where
  | refl : Steps body code stack code stack
  | next : Step body code stack intermediate pending →
      Steps body intermediate pending final remaining → Steps body code stack final remaining

theorem Steps.trans {Arg Result : Type} {body : Arg → Body Arg Result}
    {code middle final : Body Arg Result} {stack pending remaining : Stack Arg Result}
    (first : Steps body code stack middle pending)
    (second : Steps body middle pending final remaining) : Steps body code stack final remaining := by
  induction first with
  | refl => exact second
  | next step _ ih => exact .next step (ih second)

theorem Evaluates.smallSteps {Arg Result : Type} {body : Arg → Body Arg Result}
    {code : Body Arg Result} {value : Result} (evaluated : Evaluates body code value)
    (stack : Stack Arg Result) : Steps body code stack (.ret value) stack := by
  induction evaluated generalizing stack with
  | ret => exact .refl
  | call _ _ callIH resumeIH =>
    exact .next .invoke ((callIH (_ :: stack)).trans (.next .resume (resumeIH stack)))

theorem progress {Arg Result : Type} (body : Arg → Body Arg Result)
    (code : Body Arg Result) (stack : Stack Arg Result) :
    (∃ value, code = .ret value ∧ stack = []) ∨
      ∃ next pending, Step body code stack next pending := by
  cases code with
  | call next resume => exact .inr ⟨_, _, .invoke⟩
  | ret value =>
    cases stack with
    | nil => exact .inl ⟨value, rfl, rfl⟩
    | cons resume stack => exact .inr ⟨_, _, .resume⟩

theorem Step.deterministic {Arg Result : Type} {body : Arg → Body Arg Result}
    {code left right : Body Arg Result} {stack leftStack rightStack : Stack Arg Result}
    (first : Step body code stack left leftStack)
    (second : Step body code stack right rightStack) :
    left = right ∧ leftStack = rightStack := by
  cases first <;> cases second <;> exact ⟨rfl, rfl⟩

theorem terminates_smallSteps {Arg Result : Type} {smaller : Arg → Arg → Prop}
    (wf : WellFounded smaller) (body : Arg → Body Arg Result)
    (decreases : ∀ arg, (body arg).Decreases smaller arg) (arg : Arg) :
    ∃ value, Steps body (body arg) [] (.ret value) [] := by
  obtain ⟨value, evaluates⟩ := total wf body decreases arg
  exact ⟨value, evaluates.smallSteps []⟩

end Aethel.MeasuredRecursion

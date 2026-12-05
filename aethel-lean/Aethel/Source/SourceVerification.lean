import Aethel.Source.SourceSyntax
import Lean.Data.Json.Parser

namespace Aethel.SourceVerification

open Core Functional Structured Lean

/-- Name resolution is relative to the current record parameter and to the
field paths named in that function's access contract. -/
def FieldAt (source : Source) (root : String) (paths : List String)
    (path : FieldPath) (offset : Nat) : Prop :=
  path.root = root ∧ path.field ∈ paths ∧
    ∃ value, source.fields[offset]? = some (path.field, value)

private def ContractSlot (source : Source) (paths : List String) (offset : Nat) : Prop :=
  ∃ field value, source.fields[offset]? = some (field, value) ∧ field ∈ paths

inductive TaskAccessesAt (source : Source) (root : String) (paths : List String) :
    SourceTask → ByteTask → Prop where
  | done : TaskAccessesAt source root paths [] []
  | next {access : TaskAccess FieldPath} :
      FieldAt source root paths access.target offset → TaskAccessesAt source root paths tail resolved →
      TaskAccessesAt source root paths (access :: tail) (access.map (fun _ => offset) :: resolved)

inductive TasksAt (source : Source) (root : String) (paths : List String) :
    List SourceTask → List ByteTask → Prop where
  | empty : TasksAt source root paths [] []
  | next : TaskAccessesAt source root paths task resolved → TasksAt source root paths tail loweredTail →
      TasksAt source root paths (task :: tail) (resolved :: loweredTail)

abbrev Callees := List (String × FunctionMIR)

structure CallAt (callees : Callees) (root : String) (paths : List String)
    (name argument : String) (callee : FunctionMIR) : Prop where
  sameRoot : argument = root
  found : callees.lookup name = some callee
  covered : ∀ field ∈ callee.paths, field ∈ paths

structure ViewBinding where
  name : String
  mode : AccessMode
  offset : Nat

abbrev ViewScopes := List ViewBinding

def ViewScopes.names (scopes : ViewScopes) : List String := scopes.map ViewBinding.name

private theorem ViewScopes.name_at {scopes : ViewScopes} {index : Nat} {binding : ViewBinding}
    (bound : scopes[index]? = some binding) : scopes.names[index]? = some binding.name := by
  simp [ViewScopes.names, bound]

inductive ReadAt (source : Source) (root : String) (paths : List String) (scopes : ViewScopes) :
    SourcePlace → Place → Prop where
  | field : FieldAt source root paths path offset → ReadAt source root paths scopes (.field path) (.field offset)
  | view : scopes[index]? = some ⟨name, mode, offset⟩ →
      ReadAt source root paths scopes (.view name) (.view index offset)

inductive OperandAt (source : Source) (root : String) (paths : List String) (scopes : ViewScopes) :
    ByteOperand SourcePlace → ByteOperand Place → Prop where
  | literal : OperandAt source root paths scopes (.literal value) (.literal value)
  | place : ReadAt source root paths scopes place resolved →
      OperandAt source root paths scopes (.place place) (.place resolved)

inductive WriteAt (source : Source) (root : String) (paths : List String) (scopes : ViewScopes) :
    SourcePlace → Place → Prop where
  | field : FieldAt source root paths path offset → WriteAt source root paths scopes (.field path) (.field offset)
  | view : scopes[index]? = some ⟨name, .exclusive, offset⟩ → ContractSlot source paths offset →
      WriteAt source root paths scopes (.view name) (.view index offset)

private def Operations.thenDo (body next : Operations) : Operations :=
  match body with
  | .done => next
  | _ => .sequence body next

private theorem Operations.thenDo_writes (body next : Operations) :
    (body.thenDo next).writes = body.writes ++ next.writes := by
  cases body <;> rfl

/-- Every use of a callback parameter is an invocation within its callee. -/
def ScopedHelper.LexicallyScoped (helper : ScopedHelper) : Prop :=
  helper.returned = none ∧ ∀ parameter ∈ helper.invocations, parameter = helper.parameter

private instance (helper : ScopedHelper) : Decidable helper.LexicallyScoped := by
  unfold ScopedHelper.LexicallyScoped
  infer_instance

private def Source.scopedCallee (source : Source) (name : String) : Option ScopedHelper :=
  source.scopedHelpers.find? (fun helper => helper.name == name)

/-- The source body determines each operation, comparison, arm, and call.
The caller's path contract must cover the callee's complete contract. -/
inductive Lowers (source : Source) (callees : Callees) (root : String) (paths : List String) :
    ViewScopes → Body → Operations → Prop where
  | done : Lowers source callees root paths scopes .done .done
  | discard : ReadAt source root paths scopes place resolved → Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.discard place next) (.discard resolved rest)
  | assign : WriteAt source root paths scopes place target → Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.assign place value next) (.assign target value rest)
  | copy : WriteAt source root paths scopes place target → ReadAt source root paths scopes operand resolved →
      Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.copy place operand next) (.copy target resolved rest)
  | subtractFrom : WriteAt source root paths scopes place target →
      ReadAt source root paths scopes operand resolved →
      Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.subtractFrom place operand amount next)
        (.subtractFrom target resolved amount rest)
  | assignCall : WriteAt source root paths scopes place target → CallAt callees root paths name argument callee →
      callee.result = .byte result → Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.assignCall place name argument next)
        (.call name callee.body (.copy target (.field result) rest))
  | view {inside : Body} :
      FieldAt source root paths path offset → name ≠ root → name ∉ ViewScopes.names scopes →
      Lowers source callees root paths (⟨name, mode, offset⟩ :: scopes) (inside.loanWindow name).before inner →
      Lowers source callees root paths scopes (inside.loanWindow name).after tail →
      Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.view mode name (.field path) inside next)
        (.withView mode offset inner (tail.thenDo rest))
  | reborrow : scopes[index]? = some ⟨parent, authority, offset⟩ → authority.Allows mode →
      name ≠ root → name ∉ ViewScopes.names scopes →
      Lowers source callees root paths (scopes.set index ⟨name, mode, offset⟩) inside inner →
      Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.view mode name (.view parent) inside next)
        (.reborrow index mode inner rest)
  | branch {kind : ByteBranch} : ReadAt source root paths scopes place resolved →
      OperandAt source root paths scopes kind.operand right →
      Lowers source callees root paths scopes yes yesOps → Lowers source callees root paths scopes no noOps →
      Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.branch place kind yes no next)
        (.branch resolved kind.comparison right yesOps noOps rest)
  | range : OperandAt source root paths scopes first resolvedFirst →
      OperandAt source root paths scopes stop resolvedStop →
      Lowers source callees root paths scopes body loopOps → Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.range first stop body next)
        (.range resolvedFirst resolvedStop loopOps rest)
  | countdown : FieldAt source root paths counter offset →
      Lowers source callees root paths scopes afterDecrease effects → offset ∉ effects.writes →
      Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.countdown counter threshold amount positive afterDecrease next)
        (Operations.countdown offset threshold amount effects rest)
  | call : CallAt callees root paths name argument callee →
      Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.call name argument next)
        (.call name callee.body (callee.discardResult rest))
  | scopedCall : source.scopedCallee name = some helper →
      Lowers source callees root paths scopes callback actual →
      Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.scopedCall name callback next)
        (.call name (helper.expand actual) rest)
  | bindView {inside : Body} : CallAt callees root paths name argument callee → callee.result = .view mode offset →
      binding ≠ root → binding ∉ ViewScopes.names scopes →
      Lowers source callees root paths (⟨binding, mode, offset⟩ :: scopes) (inside.loanWindow binding).before body →
      Lowers source callees root paths scopes (inside.loanWindow binding).after tail →
      Lowers source callees root paths scopes (.bindView binding name argument inside)
        (.call name callee.body (.withView mode offset body tail))
  | bindViewIf {inside : Body} : CallAt callees root paths name argument callee →
      callee.result = .viewIf mode condition comparison right yesOffset noOffset →
      binding ≠ root → binding ∉ ViewScopes.names scopes →
      Lowers source callees root paths (⟨binding, mode, yesOffset⟩ :: scopes)
        (inside.loanWindow binding).before yesBody →
      Lowers source callees root paths (⟨binding, mode, noOffset⟩ :: scopes)
        (inside.loanWindow binding).before noBody →
      Lowers source callees root paths scopes (inside.loanWindow binding).after tail →
      Lowers source callees root paths scopes (.bindView binding name argument inside)
        (.call name callee.body (.branch condition comparison right
          (.withView mode yesOffset yesBody .done) (.withView mode noOffset noBody .done) tail))
  | fork : TasksAt source root paths tasks resolved →
      Lowers source callees root paths scopes next rest →
      Lowers source callees root paths scopes (.fork tasks next) (.fork resolved rest)

/-- The actual callback is lowered in the caller's live view scope. The
callee contributes exactly its declared invocations, and the caller's
continuation receives the same view scope. -/
theorem Lowers.scoped_call_uses_caller_views {source : Source} {callees : Callees} {root : String}
    {paths : List String} {scopes : ViewScopes} {name : String} {callback next : Body} {ops : Operations}
    (linked : Lowers source callees root paths scopes (.scopedCall name callback next) ops) :
    ∃ helper actual rest, helper ∈ source.scopedHelpers ∧ helper.name = name ∧
      Lowers source callees root paths scopes callback actual ∧
      Lowers source callees root paths scopes next rest ∧ ops = .call name (helper.expand actual) rest := by
  cases linked with
  | scopedCall found actual rest =>
    have named := List.find?_some (p := fun helper : ScopedHelper => helper.name == name) found
    exact ⟨_, _, _, List.mem_of_find?_eq_some found, beq_iff_eq.mp named, actual, rest, rfl⟩

private def fieldNames (source : Source) : List String := source.fields.map Prod.fst

private theorem uniqueLookup {names : List String} (unique : names.Nodup) {left right : Nat}
    {name : String} (first : names[left]? = some name) (second : names[right]? = some name) :
    left = right :=
  unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp first).choose (first.trans second.symm)

theorem ReadAt.reborrow_scope {scopes : ViewScopes} {index : Nat} {parent child : String}
    {authority mode : AccessMode} {offset : Nat} (parentAt : scopes[index]? = some ⟨parent, authority, offset⟩)
    (fresh : child ∉ scopes.names) (unique : scopes.names.Nodup)
    (source : Source) (root : String) (paths : List String) :
    let inner := scopes.set index ⟨child, mode, offset⟩
    ReadAt source root paths inner (.view child) (.view index offset) ∧
      ∀ resolved, ¬ ReadAt source root paths inner (.view parent) resolved := by
  have original := ViewScopes.name_at parentAt
  have active := (List.getElem?_eq_some_iff.mp original).choose
  have inScope := (List.getElem?_eq_some_iff.mp parentAt).choose
  have distinct : child ≠ parent := fun same => fresh (same.symm ▸ List.mem_of_getElem? original)
  have renamed : ViewScopes.names (scopes.set index ⟨child, mode, offset⟩) = scopes.names.set index child := by
    simp [ViewScopes.names]
  refine ⟨.view (List.getElem?_set_self inScope), ?_⟩
  intro resolved usable
  cases usable with
  | view bound =>
    rename_i seen _ _
    have visible := ViewScopes.name_at bound
    rw [renamed] at visible
    by_cases same : seen = index
    · subst seen
      rw [List.getElem?_set_self active] at visible
      exact distinct (Option.some.inj visible)
    · rw [List.getElem?_set_ne (Ne.symm same)] at visible
      exact same (uniqueLookup unique visible original)

private theorem FieldAt.unique {source : Source} {root : String} {paths : List String}
    {path : FieldPath} {left right : Nat} (first : FieldAt source root paths path left)
    (second : FieldAt source root paths path right) (names : (fieldNames source).Nodup) :
    left = right := by
  obtain ⟨_, _, _, leftField⟩ := first
  obtain ⟨_, _, _, rightField⟩ := second
  apply uniqueLookup names (name := path.field)
  · simp [fieldNames, List.getElem?_map, leftField]
  · simp [fieldNames, List.getElem?_map, rightField]

private theorem TaskAccessesAt.unique {source : Source} {root : String} {paths : List String}
    {task : SourceTask} {first second : ByteTask}
    (left : TaskAccessesAt source root paths task first) (right : TaskAccessesAt source root paths task second)
    (fields : (fieldNames source).Nodup) : first = second := by
  induction left generalizing second with
  | done => cases right; rfl
  | next target _ ih =>
    cases right with
    | next field tail => rw [target.unique field fields, ih tail]

private theorem TasksAt.unique {source : Source} {root : String} {paths : List String}
    {tasks : List SourceTask} {first second : List ByteTask}
    (left : TasksAt source root paths tasks first) (right : TasksAt source root paths tasks second)
    (fields : (fieldNames source).Nodup) : first = second := by
  induction left generalizing second with
  | empty => cases right; rfl
  | next task _ ih =>
    cases right with
    | next same rest => rw [task.unique same fields, ih rest]

private theorem ReadAt.unique {source : Source} {root : String} {paths : List String} {scopes : ViewScopes}
    {place : SourcePlace} {left right : Place} (first : ReadAt source root paths scopes place left)
    (second : ReadAt source root paths scopes place right) (names : (fieldNames source).Nodup)
    (views : scopes.names.Nodup) : left = right := by
  cases first with
  | field first =>
    cases second with
    | field second => exact congrArg Place.field (first.unique second names)
  | view first =>
    cases second with
    | view second =>
      have firstName := ViewScopes.name_at first
      have secondName := ViewScopes.name_at second
      obtain rfl := uniqueLookup views firstName secondName
      exact congrArg (Place.view _) (congrArg ViewBinding.offset (Option.some.inj (first.symm.trans second)))

private theorem OperandAt.unique {source : Source} {root : String} {paths : List String} {scopes : ViewScopes}
    {operand : ByteOperand SourcePlace} {left right : ByteOperand Place}
    (first : OperandAt source root paths scopes operand left) (second : OperandAt source root paths scopes operand right)
    (names : (fieldNames source).Nodup) (views : scopes.names.Nodup) : left = right := by
  cases first with
  | literal => cases second; rfl
  | place read =>
    cases second with
    | place other => exact congrArg ByteOperand.place (read.unique other names views)

private theorem WriteAt.readable {source : Source} {root : String} {paths : List String} {scopes : ViewScopes}
    {place : SourcePlace} {target : Place} (access : WriteAt source root paths scopes place target) :
    ReadAt source root paths scopes place target := by
  cases access with
  | field resolved => exact .field resolved
  | view found _ => exact .view found

private theorem WriteAt.unique {source : Source} {root : String} {paths : List String} {scopes : ViewScopes}
    {place : SourcePlace} {left right : Place} (first : WriteAt source root paths scopes place left)
    (second : WriteAt source root paths scopes place right) (names : (fieldNames source).Nodup)
    (views : scopes.names.Nodup) : left = right :=
  first.readable.unique second.readable names views

private theorem CallAt.unique {callees : Callees} {root : String} {paths : List String}
    {name argument : String} {left right : FunctionMIR}
    (first : CallAt callees root paths name argument left)
    (second : CallAt callees root paths name argument right) : left = right :=
  Option.some.inj (first.found.symm.trans second.found)

private theorem names_set_nodup {names : List String} {name : String} (unique : names.Nodup)
    (fresh : name ∉ names) (index : Nat) : (names.set index name).Nodup := by
  induction index generalizing names with
  | zero => cases names <;> simp_all
  | succ index ih =>
    cases names with
    | nil => simp
    | cons first rest =>
      obtain ⟨firstAbsent, restUnique⟩ := List.nodup_cons.mp unique
      simp only [List.set_cons_succ, List.nodup_cons]
      refine ⟨fun found => ?_, ih restUnique (fun member => fresh (.tail _ member))⟩
      rcases List.mem_or_eq_of_mem_set found with old | new
      · exact firstAbsent old
      · exact fresh (new ▸ List.mem_cons_self)

theorem Lowers.unique {source : Source} {callees : Callees} {root : String}
    {paths : List String} {scopes : ViewScopes} {body : Body} {left right : Operations}
    (first : Lowers source callees root paths scopes body left)
    (second : Lowers source callees root paths scopes body right)
    (names : (fieldNames source).Nodup) (views : scopes.names.Nodup) : left = right := by
  induction first generalizing right with
  | done =>
    cases second
    rfl
  | discard place _ ih =>
    cases second with
    | discard rhs rest => rw [place.unique rhs names views, ih rest views]
  | assign field _ ih =>
    cases second with
    | assign rhs rest => rw [field.unique rhs names views, ih rest views]
  | copy field place _ ih =>
    cases second with
    | copy target rhs rest => rw [field.unique target names views, place.unique rhs names views, ih rest views]
  | subtractFrom field place _ ih =>
    cases second with
    | subtractFrom target rhs rest =>
      rw [field.unique target names views, place.unique rhs names views, ih rest views]
  | assignCall field callee result _ ih =>
    cases second with
    | assignCall target invoked returned rest =>
      cases callee.unique invoked
      rw [field.unique target names views, FunctionResult.byte.inj (result.symm.trans returned), ih rest views]
  | view field _ fresh _ _ _ inner suffix after =>
    cases second with
    | view target _ _ body rest next =>
      obtain rfl := field.unique target names
      rw [inner body (List.nodup_cons.mpr ⟨fresh, views⟩), suffix rest views, after next views]
  | reborrow parent _ _ fresh _ _ inside after =>
    cases second with
    | reborrow other _ _ _ body rest =>
      have parentName := ViewScopes.name_at parent
      have otherName := ViewScopes.name_at other
      obtain rfl := uniqueLookup views parentName otherName
      obtain rfl := congrArg ViewBinding.offset (Option.some.inj (parent.symm.trans other))
      rw [inside body (by simpa only [ViewScopes.names, List.map_set] using names_set_nodup views fresh _),
        after rest views]
  | branch place operand _ _ _ positive negative after =>
    cases second with
    | branch lhs rhs yes no rest =>
      rw [place.unique lhs names views, operand.unique rhs names views, positive yes views,
        negative no views, after rest views]
  | range start stop _ _ inner after =>
    cases second with
    | range lhs rhs body rest =>
      rw [start.unique lhs names views, stop.unique rhs names views, inner body views, after rest views]
  | countdown counter _ _ _ inside after =>
    cases second with
    | countdown same body _ rest => rw [counter.unique same names, inside body views, after rest views]
  | call callee _ after =>
    cases second with
    | call invoked rest =>
      cases callee.unique invoked
      rw [after rest views]
  | scopedCall found _ _ inside after =>
    cases second with
    | scopedCall other invoked rest =>
      cases Option.some.inj (found.symm.trans other)
      rw [inside invoked views, after rest views]
  | bindView callee result _ fresh _ _ inner suffix =>
    cases second with
    | bindView invoked returned _ _ body rest =>
      cases callee.unique invoked
      obtain ⟨rfl, rfl⟩ := FunctionResult.view.inj (result.symm.trans returned)
      rw [inner body (List.nodup_cons.mpr ⟨fresh, views⟩), suffix rest views]
    | bindViewIf invoked returned =>
      cases callee.unique invoked
      cases result.symm.trans returned
  | bindViewIf callee result _ fresh _ _ _ yes no suffix =>
    cases second with
    | bindView invoked returned =>
      cases callee.unique invoked
      cases result.symm.trans returned
    | bindViewIf invoked returned _ _ otherYes otherNo rest =>
      cases callee.unique invoked
      cases result.symm.trans returned
      have scopeNames := List.nodup_cons.mpr ⟨fresh, views⟩
      rw [yes otherYes scopeNames, no otherNo scopeNames, suffix rest views]
  | fork tasks _ after =>
    cases second with
    | fork same rest => rw [tasks.unique same names, after rest views]

def Contract (source : Source) (paths : List String) : Prop :=
  paths.Nodup ∧ (∀ field ∈ paths, field ∈ fieldNames source)

private def allowsCall (calleePaths callerPaths : List String) : Prop :=
  ∀ field ∈ calleePaths, field ∈ callerPaths

instance (source : Source) (paths : List String) : Decidable (Contract source paths) :=
  inferInstanceAs (Decidable (paths.Nodup ∧ (∀ field ∈ paths, field ∈ fieldNames source)))

instance (calleePaths callerPaths : List String) : Decidable (allowsCall calleePaths callerPaths) :=
  inferInstanceAs (Decidable (∀ field ∈ calleePaths, field ∈ callerPaths))

private def returnOperand : ByteOperand FieldPath → ByteOperand SourcePlace
  | .literal value => .literal value
  | .place field => .place (.field field)

inductive ReturnsAt (source : Source) (root : String) (paths : List String) :
    HelperResult → FunctionResult → Prop where
  | unit : ReturnsAt source root paths .unit .unit
  | byte : FieldAt source root paths path offset → ReturnsAt source root paths (.byte path) (.byte offset)
  | view : FieldAt source root paths path offset →
      ReturnsAt source root paths (.view mode path) (.view mode offset)

  | viewIf : FieldAt source root paths condition offset →
      OperandAt source root paths [] (returnOperand right) bound →
      FieldAt source root paths yes yesOffset → FieldAt source root paths no noOffset →
      ReturnsAt source root paths (.viewIf mode condition comparison right yes no)
        (.viewIf mode (.field offset) comparison bound yesOffset noOffset)

private theorem ReturnsAt.unique {source : Source} {root : String} {paths : List String}
    {result : HelperResult} {left right : FunctionResult}
    (first : ReturnsAt source root paths result left) (second : ReturnsAt source root paths result right)
    (names : (fieldNames source).Nodup) : left = right := by
  cases first with
  | unit => cases second; rfl
  | byte first =>
    cases second with
    | byte second => exact congrArg FunctionResult.byte (first.unique second names)
  | view first =>
    cases second with
    | view second => exact congrArg (FunctionResult.view _) (first.unique second names)

  | viewIf guard operand yes no =>
    cases second with
    | viewIf otherGuard otherOperand otherYes otherNo =>
      rw [guard.unique otherGuard names, operand.unique otherOperand names List.nodup_nil,
        yes.unique otherYes names, no.unique otherNo names]

/-- Only earlier declarations are visible within a helper. This gives an
acyclic call graph and prevents an unverified helper body from being used. -/
inductive Declares (source : Source) : Callees → List Helper → List FunctionMIR → Prop where
  | done : Declares source callees [] []
  | next : callees.lookup helper.name = none → Contract source helper.paths →
      Lowers source callees helper.parameter helper.paths [] helper.body body →
      ReturnsAt source helper.parameter helper.paths helper.result result →
      Declares source ((helper.name, ⟨helper.name, helper.paths, body, result⟩) :: callees) rest functions →
      Declares source callees (helper :: rest) (⟨helper.name, helper.paths, body, result⟩ :: functions)

private theorem Declares.unique {source : Source} {callees : Callees} {helpers : List Helper}
    {left right : List FunctionMIR} (first : Declares source callees helpers left)
    (second : Declares source callees helpers right) (names : (fieldNames source).Nodup) :
    left = right := by
  induction first generalizing right with
  | done => cases second; rfl
  | next _ _ body result _ ih =>
    cases second with
    | next _ _ otherBody otherResult rest =>
      cases body.unique otherBody names List.nodup_nil
      cases result.unique otherResult names
      rw [ih rest]

private def entryCallees (functions : List FunctionMIR) : Callees :=
  functions.reverse.map fun fnMir => (fnMir.name, fnMir)

inductive OwnershipMoves : List String → String → List OwnerMove → Prop where
  | done : OwnershipMoves spent owner []
  | advance : move.fromName = owner → move.toName ≠ owner → move.toName ∉ spent →
      OwnershipMoves (owner :: spent) move.toName rest →
      OwnershipMoves spent owner (move :: rest)

private theorem OwnershipMoves.keeps_fresh {spent : List String} {owner : String} {moves : List OwnerMove}
    (valid : OwnershipMoves spent owner moves) (fresh : owner ∉ spent) :
    ownerAfter owner moves ∉ spent ++ moves.map OwnerMove.fromName := by
  induction valid with
  | done => simpa only [ownerAfter, List.map_nil, List.append_nil] using fresh
  | advance fromName same reused _ ih =>
    have remaining := ih (by simpa only [List.mem_cons, not_or] using And.intro same reused)
    intro duplicate
    apply remaining
    simpa only [ownerAfter, List.map_cons, List.cons_append, List.mem_cons, List.mem_append, fromName,
      or_assoc, or_left_comm] using duplicate

structure SourceTrace (source : Source) (mir : SourceMIR) : Prop where
  distinctFields : (fieldNames source).Nodup
  nonemptyRecord : source.fields ≠ []
  version : mir.version = currentRecordSourceMIRVersion
  recordName : mir.record = source.record
  initialBytes : mir.fields = source.fields
  ownership : OwnershipMoves [] source.root source.moves
  moved : mir.moves = source.moves
  declarations : Declares source [] source.functions mir.functions
  body : Lowers source (entryCallees mir.functions) source.currentRoot (fieldNames source) [] source.body mir.body
  result : FieldAt source source.currentRoot (fieldNames source) source.result mir.result
  scopedHelpers : mir.scopedHelpers = source.scopedHelpers
  scopedDeclarations : ∀ helper ∈ source.scopedHelpers, helper.LexicallyScoped

theorem SourceTrace.current_owner_not_retired {source : Source} {mir : SourceMIR}
    (linked : SourceTrace source mir) : source.currentRoot ∉ mir.moves.map OwnerMove.fromName := by
  rw [linked.moved]
  exact linked.ownership.keeps_fresh (by simp)

/-- The declared source operations, contracts, and results determine a unique
reference MIR independently of the encoder and the resource checker. -/
theorem SourceTrace.unique {source : Source} {left right : SourceMIR}
    (first : SourceTrace source left) (second : SourceTrace source right) : left = right := by
  obtain ⟨names, _, leftVersion, leftRecord, leftFields, _, leftMoves, leftFns, leftBody, leftResult,
    leftScoped, _⟩ := first
  obtain ⟨_, _, rightVersion, rightRecord, rightFields, _, rightMoves, rightFns, rightBody, rightResult,
    rightScoped, _⟩ := second
  have functions := leftFns.unique rightFns names
  rw [← functions] at rightBody
  have body := leftBody.unique rightBody names List.nodup_nil
  have result := leftResult.unique rightResult names
  cases left
  cases right
  simp_all

private theorem ReturnsAt.view_origin {source : Source} {root : String} {paths : List String}
    {syntaxResult : HelperResult} {result : FunctionResult}
    (returned : ReturnsAt source root paths syntaxResult result)
    {mode : AccessMode} {offset : Nat} (view : result = .view mode offset) :
    ∃ field, syntaxResult = .view mode field ∧ FieldAt source root paths field offset := by
  cases returned with
  | unit | byte | viewIf => cases view
  | view located =>
    cases view
    exact ⟨_, rfl, located⟩

private theorem Declares.view_origin {source : Source} {callees : Callees} {helpers : List Helper}
    {functions : List FunctionMIR} (declared : Declares source callees helpers functions)
    {fnMir : FunctionMIR} (member : fnMir ∈ functions) {mode : AccessMode} {offset : Nat}
    (result : fnMir.result = .view mode offset) :
    ∃ helper ∈ helpers, helper.name = fnMir.name ∧
      ∃ field, helper.result = .view mode field ∧ FieldAt source helper.parameter fnMir.paths field offset := by
  induction declared with
  | done => cases member
  | next _ _ _ returned _ ih =>
    rcases List.mem_cons.mp member with rfl | remaining
    · exact ⟨_, List.mem_cons_self, rfl, returned.view_origin result⟩
    · obtain ⟨helper, inTail, origin⟩ := ih remaining
      exact ⟨helper, List.mem_cons_of_mem _ inTail, origin⟩

/-- A returned view names a byte in the caller's record parameter and in
the callee's declared access contract. -/
theorem SourceTrace.returned_view_origin {source : Source} {mir : SourceMIR}
    (linked : SourceTrace source mir) {fnMir : FunctionMIR} (member : fnMir ∈ mir.functions)
    {mode : AccessMode} {offset : Nat} (result : fnMir.result = .view mode offset) :
    ∃ helper ∈ source.functions, helper.name = fnMir.name ∧
      ∃ field, helper.result = .view mode field ∧ FieldAt source helper.parameter fnMir.paths field offset :=
  linked.declarations.view_origin member result

/-- Every potentially written byte is a field named by the caller's contract. -/
def WritesWithin (source : Source) (paths : List String) (body : Operations) : Prop :=
  ∀ offset ∈ body.writes, ContractSlot source paths offset

private theorem FieldAt.contractSlot {source : Source} {root : String} {paths : List String}
    {path : FieldPath} {offset : Nat} (located : FieldAt source root paths path offset) : ContractSlot source paths offset := by
  obtain ⟨_, allowed, initial, found⟩ := located
  exact ⟨_, initial, found, allowed⟩

private theorem WriteAt.contractSlot {source : Source} {root : String} {paths : List String} {scopes : ViewScopes}
    {place : SourcePlace} {target : Place} (located : WriteAt source root paths scopes place target) :
    ContractSlot source paths target.offset := by
  cases located with
  | field resolved => exact resolved.contractSlot
  | view _ contracted => exact contracted

private theorem TaskAccessesAt.writeWithin {source : Source} {root : String} {paths : List String}
    {statements : SourceTask} {task : ByteTask} (lowered : TaskAccessesAt source root paths statements task)
    {offset : Nat} (written : offset ∈ task.writes) : ContractSlot source paths offset := by
  induction lowered with
  | done => cases written
  | next target _ ih =>
    cases ‹TaskAccess FieldPath› with
    | read field => exact ih written
    | write field value =>
      rcases List.mem_cons.mp written with rfl | remaining
      · exact target.contractSlot
      · exact ih remaining

private theorem TasksAt.writeWithin {source : Source} {root : String} {paths : List String}
    {statements : List SourceTask} {tasks : List ByteTask}
    (lowered : TasksAt source root paths statements tasks)
    {offset : Nat} (written : offset ∈ ByteTask.writes tasks.flatten) : ContractSlot source paths offset := by
  induction lowered with
  | empty => cases written
  | next task _ ih =>
    simp only [List.flatten_cons, ByteTask.writes, List.filterMap_append, List.mem_append] at written
    exact written.elim task.writeWithin ih

private def Callees.WriteContracts (source : Source) (callees : Callees) : Prop :=
  ∀ name fnMir, callees.lookup name = some fnMir → WritesWithin source fnMir.paths fnMir.body

private theorem WritesWithin.weaken {source : Source} {narrower broader : List String}
    {body : Operations} (holds : WritesWithin source narrower body)
    (subset : ∀ name ∈ narrower, name ∈ broader) : WritesWithin source broader body := by
  intro offset written
  obtain ⟨field, value, found, h⟩ := holds offset written
  exact ⟨field, value, found, subset field h⟩

theorem Lowers.writesWithin {source : Source} {callees : Callees} {root : String}
    {paths : List String} {scopes : ViewScopes}
    {body : Body} {ops : Operations} (lowered : Lowers source callees root paths scopes body ops)
    (known : Callees.WriteContracts source callees) : WritesWithin source paths ops := by
  intro offset written
  induction lowered with
  | done => simp [Operations.writes] at written
  | discard _ _ ih => exact ih written
  | assign field _ ih | copy field _ _ ih | subtractFrom field _ _ ih =>
    rcases List.mem_cons.mp written with equal | remaining
    · subst offset
      exact field.contractSlot
    · exact ih remaining
  | assignCall field callee _ _ ih =>
    rcases List.mem_append.mp written with called | rest
    · exact ((known _ _ callee.found).weaken callee.covered) offset called
    · rcases List.mem_cons.mp rest with equal | remaining
      · subst offset
        exact field.contractSlot
      · exact ih remaining
  | reborrow _ _ _ _ _ _ inside after =>
    exact (List.mem_append.mp written).elim inside after
  | range _ _ _ _ inside after =>
    simp only [Operations.writes] at written
    split at written
    · exact after (by simpa only [List.nil_append] using written)
    · exact (List.mem_append.mp written).elim inside after
  | view _ _ _ _ _ _ inside tail after =>
    simp only [Operations.writes, Operations.thenDo_writes] at written
    rcases List.mem_append.mp written with borrowed | remaining
    · exact inside borrowed
    · exact (List.mem_append.mp remaining).elim tail after
  | countdown field _ _ _ inside after =>
    simp only [Operations.countdown, Operations.countdownIteration, Operations.writes, List.append_nil,
      List.cons_append, List.mem_cons, List.mem_append] at written
    rcases written with same | remaining
    · subst offset
      exact field.contractSlot
    · exact remaining.elim inside after
  | branch _ _ _ _ _ yes no after =>
    simp only [Operations.writes] at written
    split at written
    · exact (List.mem_append.mp written).elim yes after
    · exact (List.mem_append.mp written).elim no after
    · exact (List.mem_append.mp written).elim (fun either => (List.mem_append.mp either).elim yes no) after
  | call resolved _ ih =>
    rcases List.mem_append.mp written with called | rest
    · exact ((known _ _ resolved.found).weaken resolved.covered) offset called
    · apply ih
      unfold FunctionMIR.discardResult at rest
      split at rest
      all_goals try simpa [Operations.writes] using rest
      simp only [Operations.writes] at rest
      split at rest <;> simpa using rest
  | scopedCall _ _ _ inside after =>
    exact (List.mem_append.mp written).elim (fun invoked => inside (ScopedHelper.expand_writes _ invoked)) after
  | bindView callee _ _ _ _ _ inside after =>
    rcases List.mem_append.mp written with called | remaining
    · exact ((known _ _ callee.found).weaken callee.covered) offset called
    · exact (List.mem_append.mp remaining).elim inside after
  | bindViewIf callee _ _ _ _ _ _ yes no after =>
    rcases List.mem_append.mp written with called | remaining
    · exact ((known _ _ callee.found).weaken callee.covered) offset called
    simp only [Operations.writes, List.append_nil] at remaining
    split at remaining
    · exact (List.mem_append.mp remaining).elim yes after
    · exact (List.mem_append.mp remaining).elim no after
    · exact (List.mem_append.mp remaining).elim (fun either => (List.mem_append.mp either).elim yes no) after
  | fork tasks _ after =>
    exact (List.mem_append.mp written).elim tasks.writeWithin after

theorem Declares.writesWithin {source : Source} {callees : Callees} {helpers : List Helper}
    {functions : List FunctionMIR} (declared : Declares source callees helpers functions)
    (known : Callees.WriteContracts source callees) :
    ∀ fnMir ∈ functions, WritesWithin source fnMir.paths fnMir.body := by
  induction declared with
  | done => simp
  | next _ _ lowered _ _ ih =>
    have bodyProof := lowered.writesWithin known
    intro fnMir member
    rcases List.mem_cons.mp member with rfl | rest
    · exact bodyProof
    · refine ih ?_ fnMir rest
      intro name candidate found
      simp only [List.lookup] at found
      split at found
      · cases found
        exact bodyProof
      · exact known name candidate found

theorem SourceTrace.helper_write_contract {source : Source} {mir : SourceMIR}
    (linked : SourceTrace source mir) (fnMir : FunctionMIR) (member : fnMir ∈ mir.functions) :
    WritesWithin source fnMir.paths fnMir.body :=
  linked.declarations.writesWithin (by simp [Callees.WriteContracts]) fnMir member

def resolveField (source : Source) (root : String) (paths : List String) (path : FieldPath) :
    Except Error (Subtype (FieldAt source root paths path)) := do
  if resolved : path.root = root then
    match found : source.fields.findIdx? (fun field => field.1 == path.field) with
    | some offset =>
      if allowed : path.field ∈ paths then
        return ⟨offset, resolved, allowed, by
          obtain ⟨bound, name, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
          exact ⟨source.fields[offset].2, (List.getElem?_eq_getElem bound).trans
            (congrArg some (Prod.ext (beq_iff_eq.mp name) rfl))⟩⟩
      else throw (.invalidContract path.field)
    | none => throw (.unknownField path.root path.field)
  else throw (.unknownField path.root path.field)

private structure ResolvedView (scopes : ViewScopes) (name : String) where
  index : Nat
  mode : AccessMode
  offset : Nat
  found : scopes[index]? = some ⟨name, mode, offset⟩

/-- Resolve a field through the ordered actual arguments of a two-record call. -/
inductive CallerRecord where
  | first
  | second
  deriving DecidableEq, Repr

def CallerRecord.owner : CallerRecord → OwnerId
  | .first => 0
  | .second => 1

def CallerRecord.handle (side : CallerRecord) (firstWidth offset : Nat) : HandleId :=
  match side with
  | .first => offset
  | .second => firstWidth + offset

inductive CallerFieldAt (source : Source) (second : SourceRecordInitializer)
    (firstParameter secondParameter : RecordParameter) (path : FieldPath) :
    CallerRecord → Nat → Prop where
  | first : FieldAt source firstParameter.name firstParameter.paths path offset →
      CallerFieldAt source second firstParameter secondParameter path .first offset
  | second : FieldAt { source with fields := second.fields }
      secondParameter.name secondParameter.paths path offset →
      CallerFieldAt source second firstParameter secondParameter path .second offset

def resolveCallerField (source : Source) (second : SourceRecordInitializer)
    (firstParameter secondParameter : RecordParameter) (path : FieldPath) :
    Except Error { resolved : CallerRecord × Nat //
      CallerFieldAt source second firstParameter secondParameter path resolved.1 resolved.2 } := do
  if firstParameter.name = secondParameter.name then
    throw (.duplicateParameter firstParameter.name)
  else if path.root = firstParameter.name then
    let field ← resolveField source firstParameter.name firstParameter.paths path
    return ⟨(.first, field.val), .first field.property⟩
  else
    let field ← resolveField { source with fields := second.fields }
      secondParameter.name secondParameter.paths path
    return ⟨(.second, field.val), .second field.property⟩

theorem CallerFieldAt.entry_handle {source : Source} {second : SourceRecordInitializer}
    {firstParameter secondParameter : RecordParameter} {path : FieldPath}
    {side : CallerRecord} {offset : Nat} {entered : State}
    (field : CallerFieldAt source second firstParameter secondParameter path side offset)
    (ran : Core.run {} (twoRecordEntry (source.fields.map Prod.snd) (second.fields.map Prod.snd)) =
      some entered) :
    entered.handle (side.handle source.fields.length offset) =
      some ⟨⟨side.owner, offset⟩, .exclusive⟩ := by
  obtain ⟨left, right⟩ := twoRecordEntry_handles ran
  cases field with
  | first located =>
    obtain ⟨_, _, _, found⟩ := located
    exact left offset (by simpa using (List.getElem?_eq_some_iff.mp found).choose)
  | second located =>
    obtain ⟨_, _, _, found⟩ := located
    simpa [CallerRecord.handle, CallerRecord.owner] using
      right offset (by simpa using (List.getElem?_eq_some_iff.mp found).choose)

private def resolveView (scopes : ViewScopes) (name : String) : Except Error (ResolvedView scopes name) :=
  match found : scopes.findIdx? (fun entry => entry.name == name) with
  | some index =>
    have located := List.findIdx?_eq_some_iff_getElem.mp found
    have bound := located.choose
    .ok ⟨index, scopes[index].mode, scopes[index].offset, by
      rw [List.getElem?_eq_getElem bound]
      have named := beq_iff_eq.mp located.choose_spec.1
      rw [← named]⟩
  | none => .error (.unknownView name)

private def freshBinding (root : String) (scopes : ViewScopes) (name : String) :
    Except Error (PLift (name ≠ root ∧ name ∉ scopes.names)) :=
  if fresh : name ≠ root ∧ name ∉ scopes.names then .ok ⟨fresh⟩
  else .error (.duplicateView name)

private def lowerRead (source : Source) (root : String) (paths : List String) (scopes : ViewScopes)
    (place : SourcePlace) :
    Except Error (Subtype (ReadAt source root paths scopes place)) :=
  match place with
  | .field path => do
    let field ← resolveField source root paths path
    return ⟨.field field.val, .field field.property⟩
  | .view name => do
    let view ← resolveView scopes name
    return ⟨.view view.index view.offset, .view view.found⟩

private def lowerOperand (source : Source) (root : String) (paths : List String) (scopes : ViewScopes) :
    (operand : ByteOperand SourcePlace) → Except Error (Subtype (OperandAt source root paths scopes operand))
  | .literal value => .ok ⟨.literal value, .literal⟩
  | .place target => do
    let read ← lowerRead source root paths scopes target
    return ⟨.place read.val, .place read.property⟩

private def lowerStore (source : Source) (root : String) (paths : List String) (scopes : ViewScopes)
    (place : SourcePlace) : Except Error (Subtype (WriteAt source root paths scopes place)) :=
  match place with
  | .field path => do
    let field ← resolveField source root paths path
    return ⟨.field field.val, .field field.property⟩
  | .view name => do
    let view ← resolveView scopes name
    if exclusive : view.mode = .exclusive then
      match located : source.fields[view.offset]? with
      | none => throw (.unknownView name)
      | some (field, initial) =>
        if allowed : field ∈ paths then
          return ⟨.view view.index view.offset,
            .view (by simpa only [exclusive] using view.found) ⟨field, initial, located, allowed⟩⟩
        else throw (.invalidContract field)
    else throw (.immutableView name)

private def resolveCall (callees : Callees) (root : String) (paths : List String) (name argument : String) :
    Except Error (Subtype (CallAt callees root paths name argument)) := do
  match found : callees.lookup name with
  | none => throw (.unknownFunction name)
  | some callee =>
    if covered : allowsCall callee.paths paths then
      if same : argument = root then
        return ⟨callee, same, found, covered⟩
      else throw (.invalidArgument name)
    else throw (.invalidContract name)

private def lowerReturn (source : Source) (root : String) (paths : List String) :
    (result : HelperResult) → Except Error (Subtype (ReturnsAt source root paths result))
  | .unit => .ok ⟨.unit, .unit⟩
  | .byte field => do
    let offset ← resolveField source root paths field
    return ⟨.byte offset.val, .byte offset.property⟩
  | .view mode field => do
    let offset ← resolveField source root paths field
    return ⟨.view mode offset.val, .view offset.property⟩
  | .viewIf mode guard comparison right yes no => do
    let access ← resolveField source root paths guard
    let bound ← lowerOperand source root paths [] (returnOperand right)
    let yesField ← resolveField source root paths yes
    let noField ← resolveField source root paths no
    return ⟨.viewIf mode (.field access.val) comparison bound.val yesField.val noField.val,
      .viewIf access.property bound.property yesField.property noField.property⟩

  | .viewTree .. => throw (.syntax "nested view return requires record call lowering")

private def lowerTask (source : Source) (root : String) (paths : List String) :
    (task : SourceTask) → Except Error (Subtype (TaskAccessesAt source root paths task))
  | [] => .ok ⟨[], .done⟩
  | access :: tail => do
    let target ← resolveField source root paths access.target
    let rest ← lowerTask source root paths tail
    return ⟨access.map (fun _ => target.val) :: rest.val, .next target.property rest.property⟩

private def lowerTasks (source : Source) (root : String) (paths : List String) :
    (tasks : List SourceTask) → Except Error (Subtype (TasksAt source root paths tasks))
  | [] => .ok ⟨[], .empty⟩
  | next :: tail => do
    let task ← lowerTask source root paths next
    let rest ← lowerTasks source root paths tail
    return ⟨task.val :: rest.val, .next task.property rest.property⟩

private def lowerLoanBody (source : Source) (callees : Callees) (root : String) (paths : List String)
    (scopes : ViewScopes) (binding : ViewBinding) (body : Body)
    (lower : (localScopes : ViewScopes) → (part : Body) → sizeOf part ≤ sizeOf body →
      Except Error (Subtype (Lowers source callees root paths localScopes part))) :
    Except Error { ops : Operations × Operations //
      Lowers source callees root paths (binding :: scopes) (body.loanWindow binding.name).before ops.1 ∧
      Lowers source callees root paths scopes (body.loanWindow binding.name).after ops.2 } := do
  let window := body.loanWindow binding.name
  let borrowed ← lower (binding :: scopes) window.before window.beforeSize
  let released ← lower scopes window.after window.afterSize
  return ⟨(borrowed.val, released.val), borrowed.property, released.property⟩

private def lowerBody (source : Source) (callees : Callees) (root : String) (paths : List String)
    (scopes : ViewScopes) :
    (body : Body) → Except Error (Subtype (Lowers source callees root paths scopes body))
  | .done => .ok ⟨.done, .done⟩
  | .discard place next => do
    let access ← lowerRead source root paths scopes place
    let rest ← lowerBody source callees root paths scopes next
    return ⟨.discard access.val rest.val, .discard access.property rest.property⟩
  | .assign place value next => do
    let target ← lowerStore source root paths scopes place
    let rest ← lowerBody source callees root paths scopes next
    return ⟨.assign target.val value rest.val, .assign target.property rest.property⟩
  | .copy place operand next => do
    let target ← lowerStore source root paths scopes place
    let loaded ← lowerRead source root paths scopes operand
    let rest ← lowerBody source callees root paths scopes next
    return ⟨.copy target.val loaded.val rest.val, .copy target.property loaded.property rest.property⟩
  | .subtractFrom place operand amount next => do
    let target ← lowerStore source root paths scopes place
    let loaded ← lowerRead source root paths scopes operand
    let rest ← lowerBody source callees root paths scopes next
    return ⟨.subtractFrom target.val loaded.val amount rest.val,
      .subtractFrom target.property loaded.property rest.property⟩
  | .assignCall place name argument next => do
    let target ← lowerStore source root paths scopes place
    let callee ← resolveCall callees root paths name argument
    match returns : callee.val.result with
    | .byte result =>
      let rest ← lowerBody source callees root paths scopes next
      return ⟨.call name callee.val.body (.copy target.val (.field result) rest.val),
        .assignCall target.property callee.property returns rest.property⟩
    | _ => throw (.invalidCallResult name)
  | .view mode name (.field path) inside next => do
    let fresh ← freshBinding root scopes name
    let field ← resolveField source root paths path
    let rest ← lowerBody source callees root paths scopes next
    let loan ← lowerLoanBody source callees root paths scopes ⟨name, mode, field.val⟩ inside fun localScopes part _ =>
      lowerBody source callees root paths localScopes part
    return ⟨.withView mode field.val loan.val.1 (loan.val.2.thenDo rest.val),
      .view field.property fresh.down.1 fresh.down.2 loan.property.1 loan.property.2 rest.property⟩
  | .view mode name (.view parent) inside next => do
    let fresh ← freshBinding root scopes name
    let loan ← resolveView scopes parent
    if allowed : loan.mode.Allows mode then
      let inner ← lowerBody source callees root paths (scopes.set loan.index ⟨name, mode, loan.offset⟩) inside
      let rest ← lowerBody source callees root paths scopes next
      return ⟨.reborrow loan.index mode inner.val rest.val,
        .reborrow loan.found allowed fresh.down.1 fresh.down.2 inner.property rest.property⟩
    else throw (.invalidReborrow parent)
  | .branch place kind yes no next => do
    let access ← lowerRead source root paths scopes place
    let bound ← lowerOperand source root paths scopes kind.operand
    let yes ← lowerBody source callees root paths scopes yes
    let no ← lowerBody source callees root paths scopes no
    let rest ← lowerBody source callees root paths scopes next
    return ⟨.branch access.val kind.comparison bound.val yes.val no.val rest.val,
      .branch access.property bound.property yes.property no.property rest.property⟩
  | .range first stop body next => do
    let start ← lowerOperand source root paths scopes first
    let finish ← lowerOperand source root paths scopes stop
    let loop ← lowerBody source callees root paths scopes body
    let rest ← lowerBody source callees root paths scopes next
    return ⟨.range start.val finish.val loop.val rest.val,
      .range start.property finish.property loop.property rest.property⟩
  | .countdown counter threshold amount _ afterDecrease next => do
    let field ← resolveField source root paths counter
    let effects ← lowerBody source callees root paths scopes afterDecrease
    let rest ← lowerBody source callees root paths scopes next
    if stable : field.val ∉ effects.val.writes then
      return ⟨Operations.countdown field.val threshold amount effects.val rest.val,
        .countdown field.property effects.property stable rest.property⟩
    else throw .invalidDecreases
  | .call name argument next => do
    let callee ← resolveCall callees root paths name argument
    let rest ← lowerBody source callees root paths scopes next
    return ⟨.call name callee.val.body (callee.val.discardResult rest.val), .call callee.property rest.property⟩
  | .scopedCall name callback next => do
    match found : source.scopedCallee name with
    | none => throw (.unknownFunction name)
    | some helper =>
      let actual ← lowerBody source callees root paths scopes callback
      let rest ← lowerBody source callees root paths scopes next
      return ⟨.call name (helper.expand actual.val) rest.val, .scopedCall found actual.property rest.property⟩
  | .bindView binding name argument inside => do
    let fresh ← freshBinding root scopes binding
    let callee ← resolveCall callees root paths name argument
    match returns : callee.val.result with
    | .view mode offset =>
      let loan ← lowerLoanBody source callees root paths scopes ⟨binding, mode, offset⟩ inside
        fun localScopes part _ => lowerBody source callees root paths localScopes part
      return ⟨.call name callee.val.body (.withView mode offset loan.val.1 loan.val.2),
        .bindView callee.property returns fresh.down.1 fresh.down.2 loan.property.1 loan.property.2⟩
    | .viewIf mode condition comparison right yesOffset noOffset =>
      let window := inside.loanWindow binding
      have _beforeSize := (inside.loanWindow binding).beforeSize
      have _afterSize := (inside.loanWindow binding).afterSize
      let yes ← lowerBody source callees root paths (⟨binding, mode, yesOffset⟩ :: scopes) window.before
      let no ← lowerBody source callees root paths (⟨binding, mode, noOffset⟩ :: scopes) window.before
      let rest ← lowerBody source callees root paths scopes window.after
      return ⟨.call name callee.val.body (.branch condition comparison right
          (.withView mode yesOffset yes.val .done) (.withView mode noOffset no.val .done) rest.val),
        .bindViewIf callee.property returns fresh.down.1 fresh.down.2 yes.property no.property rest.property⟩
    | _ => throw (.invalidCallResult name)
  | .bindViewMany .. => throw (.syntax "multiple record call lowering")
  | .fork tasks next => do
    let lowered ← lowerTasks source root paths tasks
    let rest ← lowerBody source callees root paths scopes next
    return ⟨.fork lowered.val rest.val, .fork lowered.property rest.property⟩
termination_by body => sizeOf body
decreasing_by
  all_goals simp_wf <;> omega

private def lowerHelpers (source : Source) (callees : Callees) :
    (helpers : List Helper) → Except Error (Subtype (Declares source callees helpers))
  | [] => .ok ⟨[], .done⟩
  | helper :: rest => do
    unless helper.additionalParameters.isEmpty do
      throw (.syntax "multiple record parameter lowering")
    if valid : callees.lookup helper.name = none ∧ Contract source helper.paths then
      let body ← lowerBody source callees helper.parameter helper.paths [] helper.body
      let result ← lowerReturn source helper.parameter helper.paths helper.result
      let fnMir : FunctionMIR := ⟨helper.name, helper.paths, body.val, result.val⟩
      let remaining ← lowerHelpers source ((helper.name, fnMir) :: callees) rest
      return ⟨fnMir :: remaining.val, .next valid.1 valid.2 body.property result.property remaining.property⟩
    else throw (.invalidContract helper.name)

private def checkMoves (spent : List String) (owner : String) :
    (moves : List OwnerMove) → Except Error (PLift (OwnershipMoves spent owner moves))
  | [] => .ok ⟨.done⟩
  | move :: rest => do
    if allowed : move.fromName = owner ∧ move.toName ≠ owner ∧ move.toName ∉ spent then
      let tail ← checkMoves (owner :: spent) move.toName rest
      return ⟨.advance allowed.1 allowed.2.1 allowed.2.2 tail.down⟩
    else throw (.invalidMove move.fromName move.toName)

private def checkScopedHelpers (known : List String) :
    (helpers : List ScopedHelper) → Except Error (PLift (∀ helper ∈ helpers, helper.LexicallyScoped))
  | [] => .ok ⟨by simp⟩
  | helper :: rest => do
    if helper.name ∈ known then throw (.duplicateFunction helper.name)
    if helper.returned.isSome then throw .callbackEscape
    if safe : helper.LexicallyScoped then
      let tail ← checkScopedHelpers (helper.name :: known) rest
      return ⟨fun declared member => by
        rcases List.mem_cons.mp member with rfl | remaining
        · exact safe
        · exact tail.down declared remaining⟩
    else throw (.invalidScopedCallback helper.name)

private def lower (source : Source) : Except Error (Subtype (SourceTrace source)) := do
  if fields : (fieldNames source).Nodup ∧ source.fields ≠ [] then
    let callbacks ← checkScopedHelpers (source.functions.map Helper.name) source.scopedHelpers
    let moves ← checkMoves [] source.root source.moves
    let functions ← lowerHelpers source [] source.functions
    let body ← lowerBody source (entryCallees functions.val) source.currentRoot (fieldNames source) [] source.body
    let result ← resolveField source source.currentRoot (fieldNames source) source.result
    return ⟨⟨currentRecordSourceMIRVersion, source.record, source.fields, source.moves, functions.val, body.val,
      result.val, source.scopedHelpers⟩, fields.1, fields.2, rfl, rfl, rfl, moves.down, rfl, functions.property,
      body.property, result.property, rfl, callbacks.down⟩
  else throw (.syntax "at least one distinct record field")

structure CheckedRecord where
  source : Source
  mir : SourceMIR
  lowers : SourceTrace source mir
  checked : mir.check = true

def checkRecord (source : Source) : Except Error { record : CheckedRecord // record.source = source } := do
  unless source.additionalRecords.isEmpty do
    throw (.syntax "multiple record entry lowering")
  let lowered ← lower source
  if safe : lowered.val.check = true then
    return ⟨⟨source, lowered.val, lowered.property, safe⟩, rfl⟩
  else throw .resourceConflict

structure Verified (input : String) extends CheckedRecord where
  spelled : tokens input = source.tokens

/-- Check the actual source and build its operations in the reference MIR. -/
def verify (input : String) : Except Error (Verified input) := do
  let source ← parseSource (tokens input)
  if spelled : tokens input = source.tokens then
    let ⟨accepted, same⟩ ← checkRecord source
    return ⟨accepted, same ▸ spelled⟩
  else throw (.syntax "canonical record fragment")

theorem Verified.executes {input : String} (accepted : Verified input) :
    ∃ steps final, Structured.Executes Env.empty {} accepted.mir.code steps final ∧ final.views = [] :=
  SourceMIR.executes accepted.checked

theorem Verified.scoped_callees_cannot_escape {input : String} (accepted : Verified input)
    {helper : ScopedHelper} (declared : helper ∈ accepted.mir.scopedHelpers) : helper.LexicallyScoped :=
  accepted.lowers.scopedDeclarations helper (accepted.lowers.scopedHelpers ▸ declared)

theorem Verified.prefix_safe {input : String} (accepted : Verified input) {first rest : Program}
    {final : State}
    (ran : Structured.Executes Env.empty {} accepted.mir.code (first ++ rest) final) :
    ∃ middle, Runs {} first middle ∧ Runs middle rest final ∧ final.views = [] ∧
      middle.OwnersValid ∧ middle.ReferencesLive ∧ middle.ViewsCompatible := by
  obtain ⟨_, checkedFinal, checkedRun, closed⟩ := accepted.executes
  have same : final = checkedFinal := congrArg Prod.snd (Option.some.inj (ran.agrees.symm.trans checkedRun.agrees))
  exact ran.prefix_safe (same ▸ closed)

def execute {input : String} (accepted : Verified input) : Option UInt8 :=
  accepted.mir.run.bind fun state => state.observations.head?

theorem Verified.execute_correct {input : String} (accepted : Verified input) :
    ∃ steps final value, Structured.Executes Env.empty {} accepted.mir.code steps final ∧
      final.views = [] ∧ execute accepted = some value ∧
      ∃ before after, Step before (.read accepted.mir.result) after ∧ Step after (.destroy 0) final := by
  obtain ⟨steps, final, ran, closed⟩ := accepted.executes
  obtain ⟨before, after, value, read, drop, observed⟩ := accepted.mir.main_result ran
  exact ⟨steps, final, value, ran, closed, by simp [execute, ← accepted.mir.run_agrees, ran.agrees, observed], before, after, read, drop⟩

/-- A helper preserves each field outside its declared contract, including
writes made through any of its transitive callees. -/
theorem Verified.helper_preserves_unlisted_field {input : String} (accepted : Verified input)
    {fnMir : FunctionMIR} (declared : fnMir ∈ accepted.mir.functions)
    {state next : State} {offset depth : Nat} {field : String} {initial : UInt8}
    (rooted : RecordAddresses state) (knownField : accepted.source.fields[offset]? = some (field, initial))
    (unlisted : field ∉ fnMir.paths) (ran : fnMir.body.run depth state = some next) :
    next.byte ⟨0, offset⟩ = state.byte ⟨0, offset⟩ := by
  apply Operations.run_preserves_byte rooted ran
  intro written
  obtain ⟨name, value, found, allowed⟩ := accepted.lowers.helper_write_contract fnMir declared offset written
  have same : name = field := congrArg Prod.fst (Option.some.inj (found.symm.trans knownField))
  exact unlisted (same ▸ allowed)

def encodeCanonicalMIR {α : Type} [ToJson α] (mir : α) : String :=
  (toJson mir).compress

def decodeCanonicalMIR {α : Type} [ToJson α] [FromJson α] (text : String) : Except Error α := do
  let json ← (Json.parse text).mapError (fun _ => .invalidSourceMIR)
  let mir ← (fromJson? json).mapError (fun _ => .invalidSourceMIR)
  if text.trimAscii.toString = encodeCanonicalMIR mir then return mir
  else throw .invalidSourceMIR

def matchCanonicalMIR {α : Type} [ToJson α] [FromJson α] [DecidableEq α]
    (text : String) (expected : α) : Except Error (PLift (decodeCanonicalMIR text = .ok expected)) :=
  match decodeCanonicalMIR text with
  | .error err => .error err
  | .ok candidate =>
    if same : candidate = expected then .ok ⟨congrArg Except.ok same⟩
    else .error .sourceMIRMismatch

def encodeMIR (mir : SourceMIR) : String := encodeCanonicalMIR mir

def decodeMIR (text : String) : Except Error SourceMIR := decodeCanonicalMIR text

structure MatchingMIR (input text : String) where
  accepted : Verified input
  decoded : decodeMIR text = .ok accepted.mir

/-- A separately supplied reference MIR must agree with the whole rederived
module, including both branch arms and every helper's contract and body. -/
def verifyMIR (input text : String) : Except Error (MatchingMIR input text) := do
  let accepted ← verify input
  let matched ← matchCanonicalMIR text accepted.mir
  return ⟨accepted, matched.down⟩

theorem MatchingMIR.corresponds {input text : String} (matchMIR : MatchingMIR input text) :
    ∃ source mir, decodeMIR text = .ok mir ∧ tokens input = source.tokens ∧
      SourceTrace source mir ∧
      ∃ steps final, Structured.Executes Env.empty {} mir.code steps final ∧ final.views = [] :=
  ⟨matchMIR.accepted.source, matchMIR.accepted.mir, matchMIR.decoded,
    matchMIR.accepted.spelled, matchMIR.accepted.lowers, matchMIR.accepted.executes⟩

end Aethel.SourceVerification

namespace Aethel.SourceVerification.TwoRecordReturn

open Core Functional Structured Lean

structure ReturnedField where
  handle : HandleId
  owner : OwnerId
  offset : Nat
  deriving ToJson

inductive ReturnChoice where
  | field (mode : AccessMode) (field : ReturnedField)
  | branch (mode : AccessMode) (guard : HandleId) (comparison : Comparison)
      (right : ByteOperand HandleId) (yes no : ReturnedField)
  | nested (guard : HandleId) (comparison : Comparison)
      (right : ByteOperand HandleId) (yes no : ReturnChoice)
  deriving ToJson

deriving instance ToJson for AccessTarget

inductive FieldBlock where
  | done
  | discard (target : AccessTarget) (next : FieldBlock)
  | assign (target : AccessTarget) (value : UInt8) (next : FieldBlock)
  | copy (target source : AccessTarget) (next : FieldBlock)
  | subtract (target source : AccessTarget) (amount : UInt8) (next : FieldBlock)
  | branch (guard : AccessTarget) (comparison : Comparison) (right : ByteOperand AccessTarget)
      (yes no next : FieldBlock)
  | range (first stop : ByteOperand AccessTarget) (body next : FieldBlock)
  | countdown (counter : AccessTarget) (threshold amount : UInt8) (body next : FieldBlock)
  | scope (mode : AccessMode) (view : ViewId) (handle : HandleId) (body after next : FieldBlock)
  | reborrow (view : ViewId) (mode : AccessMode) (body next : FieldBlock)
  | call (name : String) (firstView : ViewId) (body next : FieldBlock)
  deriving ToJson

private def bindOperand (operand : ByteOperand AccessTarget)
    (body : Code (.byte :: ctx)) : Code ctx :=
  match operand with
  | .literal value => .letValue (.byte value) body
  | .place target => .read target body

private def rebaseTarget (base : Nat) : AccessTarget → AccessTarget
  | .handle id => .handle id
  | .view id => .view (base + id)

private def rebaseOperand (base : Nat) : ByteOperand AccessTarget → ByteOperand AccessTarget
  | .literal value => .literal value
  | .place target => .place (rebaseTarget base target)

private def FieldBlock.code : FieldBlock → Nat → Continuation → Continuation
  | .done, _, rest => rest
  | .discard target next, base, rest => fun ctx =>
    .read (rebaseTarget base target) (next.code base rest (.byte :: ctx))
  | .assign target value next, base, rest => fun ctx =>
    .write (rebaseTarget base target) (.byte value) (next.code base rest ctx)
  | .copy target source next, base, rest => fun ctx =>
    .read (rebaseTarget base source) (.write (rebaseTarget base target) (.var .here) (next.code base rest (.byte :: ctx)))
  | .subtract target source amount next, base, rest => fun ctx =>
    .read (rebaseTarget base source) (.write (rebaseTarget base target) (.byteSubSat (.var .here) (.byte amount))
      (next.code base rest (.byte :: ctx)))
  | .branch guard comparison right yes no next, base, rest => fun ctx =>
    let join := next.code base rest
    let choose : Code (.byte :: .byte :: ctx) :=
      .branch (comparison.term (.var (.there .here)) (.var .here))
        (yes.code base join _) (no.code base join _)
    .read (rebaseTarget base guard) (bindOperand (rebaseOperand base right) choose)
  | .range first stop body next, base, rest => fun ctx =>
    bindOperand (rebaseOperand base first) (bindOperand (rebaseOperand base stop) (selectRange first stop fun count =>
      repeatCode (body.code base) count (next.code base rest) (.byte :: .byte :: ctx)))

  | .countdown counter threshold amount body next, base, rest => fun ctx =>
    let iteration : Continuation → Continuation := fun tail _ =>
      .read (rebaseTarget base counter) (.write (rebaseTarget base counter) (.byteSubSat (.var .here) (.byte amount)) (body.code base tail _))
    let repetitions := IterationCount.countdown threshold amount
    .read (rebaseTarget base counter) (.selectByte (.var .here) fun initial =>
      repeatCode iteration (repetitions.ofByte initial.val) (next.code base rest) (.byte :: ctx))

  | .scope mode id handle body after next, base, rest => fun ctx =>
    .instruction (.reserve (base + id) handle mode)
      (body.code base (fun inner => .instruction (.release (base + id)) (after.code base (next.code base rest) inner)) ctx)

  | .reborrow _ _ body next, base, rest => body.code base (next.code base rest)
  | .call _ firstView body next, base, rest => body.code (base + firstView) (next.code base rest)

def CompletesWith (cleanup : Program) (start : State) (trace : Program) (final : State) : Prop :=
  ∃ body before, trace = body ++ cleanup ∧ Runs start body before ∧
    body.all Instruction.keepsExtents = true ∧ Runs before cleanup final

private theorem CompletesWith.prepend {cleanup trace : Program} {start middle final : State}
    {op : Instruction} (post : CompletesWith cleanup middle trace final)
    (step : Step start op middle) (kept : op.keepsExtents = true) :
    CompletesWith cleanup start (op :: trace) final := by
  obtain ⟨body, before, rfl, ran, fixed, finished⟩ := post
  exact ⟨op :: body, before, rfl, .cons step ran, by simp [kept, fixed], finished⟩

private def CleanupPost (cleanup : Program) (rest : Continuation) : Prop :=
  ∀ {ctx} {env : Env ctx} {start steps final},
    Structured.Executes env start (rest ctx) steps final → CompletesWith cleanup start steps final

private theorem repeat_cleanup (body : Continuation → Continuation) (count : Nat)
    (cleanup : Program) (frame : ∀ rest, CleanupPost cleanup rest → CleanupPost cleanup (body rest))
    (rest : Continuation) (post : CleanupPost cleanup rest) :
    CleanupPost cleanup (repeatCode body count rest) := by
  induction count with
  | zero => exact post
  | succ count ih =>
    intro _ _ _ _ _ ran
    cases ran with
    | selectByte _ chosen => exact frame _ ih chosen

private theorem read_keepsExtents (target : AccessTarget) :
    target.readInstruction.keepsExtents = true := by cases target <;> rfl

private theorem write_keepsExtents (target : AccessTarget) (value : UInt8) :
    (target.writeInstruction value).keepsExtents = true := by cases target <;> rfl

private theorem bindOperand_cleanup {operand : ByteOperand AccessTarget} {env : Env ctx}
    {state final : State} {body : Code (.byte :: ctx)} {steps cleanup : Program}
    (ran : Structured.Executes env state (bindOperand operand body) steps final)
    (post : ∀ {value middle rest}, Structured.Executes (env.extend value) middle body rest final →
      CompletesWith cleanup middle rest final) :
    CompletesWith cleanup state steps final := by
  cases operand with
  | literal => cases ran with | letValue _ following => exact post following
  | place target =>
    cases ran with | read step _ following => exact (post following).prepend step (read_keepsExtents target)

private theorem FieldBlock.code_post (block : FieldBlock) (cleanup : Program)
    (base : Nat) (rest : Continuation) (post : CleanupPost cleanup rest) :
    CleanupPost cleanup (block.code base rest) := by
  induction block generalizing base rest with
  | done => exact post
  | discard _ _ ih =>
    intro _ _ _ _ _ ran
    cases ran with
    | read step _ following => exact (ih base rest post following).prepend step (read_keepsExtents _)
  | assign _ _ _ ih =>
    intro _ _ _ _ _ ran
    cases ran with
    | write _ step following => exact (ih base rest post following).prepend step (write_keepsExtents _ _)
  | copy _ _ _ ih | subtract _ _ _ _ ih =>
    all_goals
      intro _ _ _ _ _ ran
      cases ran with
      | read readStep _ loaded =>
        cases loaded with
        | write _ writeStep following =>
          exact ((ih base rest post following).prepend writeStep (write_keepsExtents _ _)).prepend
            readStep (read_keepsExtents _)
  | branch _ _ _ _ _ _ yes no next =>
    intro _ _ _ _ _ ran
    cases ran with
    | read step _ loaded =>
      refine (bindOperand_cleanup loaded ?_).prepend step (read_keepsExtents _)
      intro _ _ _ chosen
      cases chosen with
      | branchTrue _ following => exact yes base _ (next base rest post) following
      | branchFalse _ following => exact no base _ (next base rest post) following
  | range _ _ body next inside after =>
    intro _ _ _ _ _ ran
    refine bindOperand_cleanup ran fun readStop => bindOperand_cleanup readStop ?_
    intro _ _ _ selected
    have repeated (count : Nat) :
        CleanupPost cleanup (repeatCode (body.code base) count (next.code base rest)) :=
      repeat_cleanup (body.code base) count cleanup (inside base)
        (next.code base rest) (after base rest post)
    unfold selectRange at selected
    split at selected
    · exact repeated _ selected
    · cases selected with | selectByte _ following => exact repeated _ following
  | countdown _ _ _ body next inside after =>
    intro _ _ _ _ _ ran
    cases ran with
    | read step _ selected =>
      cases selected with
      | selectByte _ repeated =>
        refine (repeat_cleanup _ _ cleanup ?_ _ (after base rest post) repeated).prepend
          step (read_keepsExtents _)
        intro tail tailPost _ _ _ _ _ iteration
        cases iteration with
        | read readStep _ loaded =>
          cases loaded with
          | write _ writeStep following =>
            exact ((inside base tail tailPost following).prepend writeStep (write_keepsExtents _ _)).prepend
              readStep (read_keepsExtents _)
  | scope _ _ _ _ _ _ inside after next =>
    intro _ _ _ _ _ ran
    cases ran with
    | instruction reserve opened =>
      refine (inside base _ ?_ opened).prepend reserve rfl
      intro _ _ _ _ _ released
      cases released with
      | instruction release resumed => exact (after base _ (next base rest post) resumed).prepend release rfl
  | reborrow _ _ _ _ inside after =>
    exact inside base _ (after base rest post)
  | call _ _ _ _ inside after =>
    exact inside _ _ (after base rest post)

private abbrev LoanOrigins := List (ViewId × List HandleId)

private def writtenHandles (origins : LoanOrigins) : AccessTarget → List HandleId
  | .handle handle => [handle]
  | .view view => (origins.lookup view).getD []

private def FieldBlock.writes (origins : LoanOrigins) : FieldBlock → List HandleId
  | .done => []
  | .discard _ next => next.writes origins
  | .assign target _ next | .copy target _ next | .subtract target _ _ next =>
    writtenHandles origins target ++ next.writes origins
  | .branch _ _ _ yes no next => yes.writes origins ++ no.writes origins ++ next.writes origins
  | .range _ _ body next | .reborrow _ _ body next => body.writes origins ++ next.writes origins
  | .call _ _ body next => body.writes [] ++ next.writes origins
  | .countdown target _ _ body next =>
    writtenHandles origins target ++ body.writes origins ++ next.writes origins
  | .scope _ id handle body after next =>
    body.writes ((id, [handle]) :: origins) ++ after.writes origins ++ next.writes origins

structure MIR where
  version : Nat := 1
  records : List (String × List (String × UInt8))
  helper : String
  formals : List (String × List String)
  actuals : List String
  helperBody : FieldBlock
  choice : ReturnChoice
  callerLoan : FieldBlock
  callerTail : FieldBlock
  result : HandleId
  deriving ToJson

private def useReturned (mode : AccessMode) (field : ReturnedField)
    (loan : FieldBlock) (rest : Continuation) : Code ctx :=
  .instruction (.reserve 0 field.handle mode)
    (.requireLocation (.view 0) ⟨field.owner, field.offset⟩
      (loan.code 0 (fun inner => .instruction (.release 0) (rest inner)) ctx))

private def branchReturn (guard : HandleId) (comparison : Comparison) (right : ByteOperand HandleId)
    (yes no : Continuation) : Continuation := fun ctx =>
  let choose : Code (.byte :: .byte :: ctx) :=
    .branch (comparison.term (.var (.there .here)) (.var .here)) (yes _) (no _)
  .read (.handle guard) (match right with
    | .literal value => .letValue (.byte value) choose
    | .place handle => .read (.handle handle) choose)

private def ReturnChoice.code (loan : FieldBlock) (exit : Continuation) : ReturnChoice → Continuation
  | .field mode returned => fun _ => useReturned mode returned loan exit
  | .branch mode guard comparison right yes no =>
    branchReturn guard comparison right (fun _ => useReturned mode yes loan exit)
      (fun _ => useReturned mode no loan exit)
  | .nested guard comparison right yes no =>
    branchReturn guard comparison right (yes.code loan exit) (no.code loan exit)

def MIR.entry (mir : MIR) : Program :=
  recordEntries 0 0 (mir.records.map fun record => record.2.map Prod.snd)

def MIR.cleanup (mir : MIR) : Program :=
  .read mir.result :: (List.range mir.records.length).reverse.map .destroy

private theorem useReturned_post (mode : AccessMode) (field : ReturnedField)
    (loan : FieldBlock) (exit : Continuation) (cleanup : Program) (post : CleanupPost cleanup exit) :
    CleanupPost cleanup (fun _ => useReturned mode field loan exit) := by
  intro _ _ _ _ _ ran
  cases ran with
  | instruction reserve opened =>
    cases opened with
    | requireLocation _ body =>
      refine (loan.code_post cleanup 0 _ ?_ body).prepend reserve rfl
      intro _ _ _ _ _ released
      cases released with | instruction release resumed => exact (post resumed).prepend release rfl

private theorem branchReturn_post (guard : HandleId) (comparison : Comparison)
    (right : ByteOperand HandleId) (yes no : Continuation) (cleanup : Program)
    (left : CleanupPost cleanup yes) (rightPost : CleanupPost cleanup no) :
    CleanupPost cleanup (branchReturn guard comparison right yes no) := by
  intro _ _ _ _ _ ran
  cases ran with
  | read guardStep _ first =>
    cases right <;>
      first
      | cases first with
        | letValue _ chosen =>
          cases chosen with
          | branchTrue _ continued => exact (left continued).prepend guardStep (read_keepsExtents _)
          | branchFalse _ continued => exact (rightPost continued).prepend guardStep (read_keepsExtents _)
      | cases first with
        | read operandStep _ chosen =>
          cases chosen with
          | branchTrue _ continued => exact ((left continued).prepend operandStep (read_keepsExtents _)).prepend guardStep (read_keepsExtents _)
          | branchFalse _ continued => exact ((rightPost continued).prepend operandStep (read_keepsExtents _)).prepend guardStep (read_keepsExtents _)

private theorem ReturnChoice.code_post (choice : ReturnChoice) (loan : FieldBlock)
    (exit : Continuation) (cleanup : Program) (post : CleanupPost cleanup exit) :
    CleanupPost cleanup (choice.code loan exit) := by
  induction choice with
  | field mode returned => exact useReturned_post mode returned loan exit cleanup post
  | branch mode guard comparison right yes no =>
    exact branchReturn_post guard comparison right _ _ cleanup
      (useReturned_post mode yes loan exit cleanup post) (useReturned_post mode no loan exit cleanup post)
  | nested guard comparison right _ _ yes no =>
    exact branchReturn_post guard comparison right _ _ cleanup yes no

def MIR.code (mir : MIR) : Code [] :=
  let exit := mir.callerTail.code 0 (fun _ =>
    Code.prepend mir.cleanup .finish)
  Code.prepend mir.entry
    (mir.helperBody.code 0 (mir.choice.code mir.callerLoan exit) [])

theorem MIR.executes_cleanup {mir : MIR} {steps : Program} {final : State}
    (ran : Structured.Executes Env.empty {} mir.code steps final) :
    ∃ entered suffix, steps = mir.entry ++ suffix ∧ Runs {} mir.entry entered ∧
      CompletesWith mir.cleanup entered suffix final := by
  obtain ⟨entered, suffix, splitTrace, entry, body⟩ := ran.prepend_split mir.entry
  let exit : Continuation := fun _ => Code.prepend mir.cleanup .finish
  have post : CleanupPost mir.cleanup exit := by
    intro _ _ _ _ _ done
    obtain ⟨_, _, splitExit, cleanup, finished⟩ := done.prepend_split mir.cleanup
    cases finished
    exact ⟨[], _, by simpa using splitExit, .nil, rfl, cleanup⟩
  exact ⟨entered, suffix, splitTrace, entry, mir.helperBody.code_post mir.cleanup 0 _
    (mir.choice.code_post mir.callerLoan _ mir.cleanup
      (mir.callerTail.code_post mir.cleanup 0 exit post)) body⟩

private theorem destroy_preserves_observations {keys : List OwnerId} {before final : State}
    (ran : Runs before (keys.map Instruction.destroy) final) :
    final.observations = before.observations := by
  induction keys generalizing before with
  | nil => cases ran; rfl
  | cons owner rest ih =>
    cases ran with
    | cons destroyed later =>
      cases destroyed
      exact ih (before := before.removeOwner owner) later

theorem MIR.cleanup_observes {mir : MIR} {before final : State}
    (cleanup : Runs before mir.cleanup final) :
    ∃ handle value, before.handle mir.result = some handle ∧
      before.byte handle.location = some value ∧ final.observations.head? = some value := by
  cases cleanup with
  | cons read destroys =>
    have observations := destroy_preserves_observations destroys
    cases read with
    | read found live _ =>
      exact ⟨_, _, found, live, by simp [observations, State.observe]⟩

private theorem destroy_filters_allocations {keys : List OwnerId} {before final : State}
    (ran : Runs before (keys.map Instruction.destroy) final) :
    final.resources.allocations = before.resources.allocations.filter (fun entry => !keys.contains entry.1) := by
  induction keys generalizing before with
  | nil => cases ran; symm; exact List.filter_eq_self.mpr (by simp)
  | cons owner rest ih =>
    cases ran with
    | cons destroyed later =>
      cases destroyed
      rw [ih (before := before.removeOwner owner) later]
      simp only [State.removeOwner, State.resources, List.filter_map, List.filter_filter, Function.comp_def]
      apply congrArg (List.map fun a : Allocation => (a.owner, a.bytes.length))
      apply List.filter_congr
      intro allocation _
      by_cases equal : allocation.owner = owner <;> simp [equal]

/-- Cleanup retires every owner listed by the record entry. -/
theorem MIR.cleanup_allocations {mir : MIR} {entered before final : State}
    (entry : Core.Runs {} mir.entry entered)
    (fixed : before.resources.allocations = entered.resources.allocations)
    (cleanup : Core.Runs before mir.cleanup final) :
    final.allocations = [] := by
  cases cleanup with
  | cons read destroys =>
    cases read
    have allocations := (recordEntries_allocations (Core.run_complete entry)).1
    have frame := destroy_filters_allocations destroys
    change final.resources.allocations =
      before.resources.allocations.filter
        (fun entry => !(List.range mir.records.length).reverse.contains entry.1) at frame
    rw [fixed] at frame
    have keys : entered.resources.allocations.map Prod.fst = (List.range mir.records.length).reverse := by
      simp [State.resources, allocations, List.map_reverse, List.map_map, List.zipIdx_map_snd,
        List.range_eq_range', Function.comp_def]
    have empty : final.resources.allocations = [] := by
      rw [frame, List.filter_eq_nil_iff]
      intro allocation present
      have member := List.mem_map_of_mem (f := Prod.fst) present
      rw [keys] at member
      simp [member]
    exact List.map_eq_nil_iff.mp empty

def targets (source : Source) : Bool :=
  !source.additionalRecords.isEmpty || source.functions.any (fun helper =>
    !helper.additionalParameters.isEmpty || match helper.result with
      | .viewTree .. => true
      | _ => false)

private def lowerBlockOperand (resolve : SourcePlace → Except Error AccessTarget) :
    ByteOperand SourcePlace → Except Error (ByteOperand AccessTarget)
  | .literal value => pure (.literal value)
  | .place target => return .place (← resolve target)

private structure LocalLoan where
  name : String
  mode : AccessMode
  handles : List HandleId
  downgraded : Bool

private def findLoan (loans : List LocalLoan) (name : String) : Except Error (Nat × LocalLoan) := do
  let some index := loans.findIdx? (fun loan => loan.name == name) | throw (.unknownView name)
  let some loan := loans[index]? | throw (.unknownView name)
  return (index, loan)

private def resolveBlockPlace (field : FieldPath → Except Error HandleId) (loans : List LocalLoan)
    (writing : Bool) : SourcePlace → Except Error AccessTarget
  | .field path => return .handle (← field path)
  | .view name => do
    let (index, loan) ← findLoan loans name
    if writing && loan.downgraded then throw (.immutableView name)
    return .view (loans.length - (index + 1))

private def ReturnChoice.authority : ReturnChoice → AccessMode × List HandleId
  | .field mode returned => (mode, [returned.handle])
  | .branch mode _ _ _ yes no => (mode, [yes.handle, no.handle])
  | .nested _ _ _ yes no =>
    let (mode, handles) := yes.authority
    (mode, handles ++ no.authority.2)

private def ReturnChoice.scope (id : ViewId) (active rest : FieldBlock) : ReturnChoice → FieldBlock
  | .field mode returned => .scope mode id returned.handle active .done rest
  | .branch mode guard comparison right yes no =>
    let bound := match right with
      | .literal value => ByteOperand.literal value
      | .place handle => .place (.handle handle)
    .branch (.handle guard) comparison bound (.scope mode id yes.handle active .done .done)
      (.scope mode id no.handle active .done .done) rest

  | .nested guard comparison right yes no =>
    let bound := match right with
      | .literal value => ByteOperand.literal value
      | .place handle => .place (.handle handle)
    .branch (.handle guard) comparison bound (yes.scope id active .done) (no.scope id active .done) rest

private def lowerViewTree (field : FieldPath → Except Error ReturnedField) (mode : AccessMode) :
    ViewResult → Except Error ReturnChoice
  | .field path => return .field mode (← field path)
  | .branch guard comparison right yes no => do
    let condition ← field guard
    let bound ← match right with
      | .literal value => pure (.literal value)
      | .place path => pure (.place (← field path).handle)
    return .nested condition.handle comparison bound (← lowerViewTree field mode yes) (← lowerViewTree field mode no)

private def lowerReturnChoice (field : FieldPath → Except Error ReturnedField) (name : String) :
    HelperResult → Except Error ReturnChoice
  | .view mode path => return .field mode (← field path)
  | .viewIf mode guard comparison right yes no => do
    let condition ← field guard
    let bound ← match right with
      | .literal value => pure (.literal value)
      | .place path => pure (.place (← field path).handle)
    return .branch mode condition.handle comparison bound (← field yes) (← field no)
  | .viewTree mode result => lowerViewTree field mode result
  | _ => throw (.invalidCallResult name)

private structure RecordCall where
  body : FieldBlock
  returned : Option ReturnChoice

private def lowerFieldBlock (call : String → List String → Except Error RecordCall) (field : FieldPath → Except Error HandleId) (roots : List String)
    (loans : List LocalLoan) (block : Body) : Except Error FieldBlock := do
  let resolve := resolveBlockPlace field loans false
  let write := resolveBlockPlace field loans true
  match block with
  | .done => pure .done
  | .discard place next => do
    return .discard (← resolve place) (← lowerFieldBlock call field roots loans next)
  | .assign destination value next => do
    return .assign (← write destination) value (← lowerFieldBlock call field roots loans next)
  | .copy destination source next => do
    return .copy (← write destination) (← resolve source) (← lowerFieldBlock call field roots loans next)
  | .subtractFrom destination source amount next => do
    return .subtract (← write destination) (← resolve source) amount
      (← lowerFieldBlock call field roots loans next)
  | .branch guard form yes no next => do
    let condition ← resolve guard
    let bound ← lowerBlockOperand resolve form.operand
    return .branch condition form.comparison bound (← lowerFieldBlock call field roots loans yes)
      (← lowerFieldBlock call field roots loans no) (← lowerFieldBlock call field roots loans next)
  | .range first stop body next => do
    return .range (← lowerBlockOperand resolve first) (← lowerBlockOperand resolve stop)
      (← lowerFieldBlock call field roots loans body) (← lowerFieldBlock call field roots loans next)
  | .countdown counter threshold amount _ afterDecrease next => do
    let handle ← field counter
    let effects ← lowerFieldBlock call field roots loans afterDecrease
    let origins := loans.reverse.zipIdx |>.map fun (loan, id) => (id, loan.handles)
    if handle ∈ effects.writes origins then
      throw .invalidDecreases
    else
      return .countdown (.handle handle) threshold amount effects (← lowerFieldBlock call field roots loans next)
  | .view mode name (.field path) inside next => do
    if roots.contains name || loans.any (fun loan => loan.name == name) then
      throw (.invalidArgument name)
    let handle ← field path
    let window := inside.loanWindow name
    have _beforeSize := (inside.loanWindow name).beforeSize
    have _afterSize := (inside.loanWindow name).afterSize
    let active ← lowerFieldBlock call field roots (⟨name, mode, [handle], false⟩ :: loans) window.before
    let after ← lowerFieldBlock call field roots loans window.after
    let rest ← lowerFieldBlock call field roots loans next
    return .scope mode loans.length handle active after rest
  | .view mode name (.view parent) inside next => do
    if roots.contains name || loans.any (fun loan => loan.name == name) then
      throw (.invalidArgument name)
    let (index, loan) ← findLoan loans parent
    unless loan.mode.Allows mode do throw (.invalidReborrow parent)
    let child ← lowerFieldBlock call field roots (loans.set index ⟨name, mode, loan.handles, loan.downgraded || loan.mode != mode⟩) inside
    let rest ← lowerFieldBlock call field roots loans next
    return .reborrow (loans.length - (index + 1)) mode child rest
  | .call name argument next => do
    let callee ← call name [argument]
    let rest ← lowerFieldBlock call field roots loans next
    let after := match callee.returned with
      | none => rest
      | some choice => choice.scope loans.length .done rest
    return .call name loans.length callee.body after
  | .bindView binding name argument inside => do
    if roots.contains binding || loans.any (fun loan => loan.name == binding) then
      throw (.invalidArgument binding)
    let callee ← call name [argument]
    let some choice := callee.returned | throw (.invalidCallResult name)
    let (mode, handles) := choice.authority
    let window := inside.loanWindow binding
    have _beforeSize := (inside.loanWindow binding).beforeSize
    have _afterSize := (inside.loanWindow binding).afterSize
    let active ← lowerFieldBlock call field roots (⟨binding, mode, handles, false⟩ :: loans) window.before
    let rest ← lowerFieldBlock call field roots loans window.after
    return .call name loans.length callee.body (choice.scope loans.length active rest)
  | .bindViewMany binding name first additional inside => do
    if roots.contains binding || loans.any (fun loan => loan.name == binding) then
      throw (.invalidArgument binding)
    let callee ← call name (first :: additional)
    let some choice := callee.returned | throw (.invalidCallResult name)
    let (mode, handles) := choice.authority
    let window := inside.loanWindow binding
    have _beforeSize := (inside.loanWindow binding).beforeSize
    have _afterSize := (inside.loanWindow binding).afterSize
    let active ← lowerFieldBlock call field roots (⟨binding, mode, handles, false⟩ :: loans) window.before
    let rest ← lowerFieldBlock call field roots loans window.after
    return .call name loans.length callee.body (choice.scope loans.length active rest)
  | _ => throw (.syntax "two-record field statements")
termination_by sizeOf block
decreasing_by all_goals simp_wf <;> omega

private structure RecordSlot where
  owner : OwnerId
  first : HandleId
  fields : List (String × UInt8)

private def recordSlots (owner : OwnerId) (first : HandleId) :
    List (String × List (String × UInt8)) → List (String × RecordSlot)
  | [] => []
  | (name, fields) :: rest =>
    (name, ⟨owner, first, fields⟩) :: recordSlots (owner + 1) (first + fields.length) rest

theorem recordSlots_entry_handle {records : List (String × List (String × UInt8))}
    {owner first : Nat} {name : String} {slot : RecordSlot} {initial final : State}
    (member : (name, slot) ∈ recordSlots owner first records)
    (ran : Core.run initial (recordEntries owner first (records.map fun r => r.2.map Prod.snd)) =
      some final) {offset : Nat} (within : offset < slot.fields.length) :
    final.handle (slot.first + offset) = some ⟨⟨slot.owner, offset⟩, .exclusive⟩ := by
  induction records generalizing owner first initial with
  | nil => simp [recordSlots] at member
  | cons record rest ih =>
    obtain ⟨recordName, fields⟩ := record
    simp only [List.map_cons, recordEntries, Core.run_append] at ran
    obtain ⟨middle, entry, tail⟩ := Option.bind_eq_some_iff.mp ran
    rcases List.mem_cons.mp member with same | later
    · obtain ⟨_, rfl⟩ := Prod.mk.inj same
      have earlier : first + offset < first + (fields.map Prod.snd).length :=
        Nat.add_lt_add_left (by simpa using within) first
      rw [recordEntries_preserves_earlier tail earlier]
      rw [(Core.byteRegionEntryFrom_exact _ _ _ entry).2.2]
      simp [within]
    · exact ih later (by simpa using tail)

private abbrev RecordBindings := List (String × (List String × RecordSlot))

private structure RecordHelper where
  parameters : List RecordParameter
  instantiate : List RecordSlot → Except Error RecordCall

private def resolveBoundField (source : Source) (bindings : RecordBindings)
    (path : FieldPath) : Except Error ReturnedField := do
  let some (paths, slot) := bindings.lookup path.root | throw (.unknownField path.root path.field)
  let offset ← resolveField { source with fields := slot.fields } path.root paths path
  return ⟨slot.first + offset.val, slot.owner, offset.val⟩

theorem resolveBoundField_entry_handle {source : Source} {bindings : RecordBindings}
    {path : FieldPath} {returned : ReturnedField} {paths : List String} {slot : RecordSlot}
    {records : List (String × List (String × UInt8))} {owner first : Nat} {initial final : State}
    (binding : bindings.lookup path.root = some (paths, slot))
    (member : ∃ name, (name, slot) ∈ recordSlots owner first records)
    (accepted : resolveBoundField source bindings path = .ok returned)
    (ran : Core.run initial (recordEntries owner first (records.map fun r => r.2.map Prod.snd)) =
      some final) :
    final.handle returned.handle = some ⟨⟨returned.owner, returned.offset⟩, .exclusive⟩ := by
  cases outcome : resolveField { source with fields := slot.fields } path.root paths path with
  | error error => simp [resolveBoundField, binding, outcome, Functor.map, Except.map] at accepted
  | ok offset =>
    have same : (⟨slot.first + offset.val, slot.owner, offset.val⟩ : ReturnedField) = returned := by
      simpa [resolveBoundField, binding, outcome, Functor.map, Except.map] using accepted
    subst returned
    obtain ⟨_, _, value, located⟩ := offset.property
    obtain ⟨name, slotAt⟩ := member
    exact recordSlots_entry_handle slotAt ran (List.getElem?_eq_some_iff.mp located).choose

private def resolveRecordCall (known : List (String × RecordHelper))
    (bindings : RecordBindings) (name : String) (arguments : List String) : Except Error RecordCall := do
  let some helper := known.lookup name | throw (.unknownFunction name)
  unless arguments.length == helper.parameters.length && decide arguments.Nodup do
    throw (.invalidArgument name)
  let actuals ← (arguments.zip helper.parameters).mapM fun (argument, parameter) => do
    let some (paths, slot) := bindings.lookup argument | throw (.invalidArgument name)
    unless parameter.paths.all paths.contains do throw (.invalidContract name)
    return slot
  helper.instantiate actuals

private def lowerRecordHelpers (source : Source) (slots : List RecordSlot)
    (helpers : List Helper) : Except Error (List (String × RecordHelper)) :=
  helpers.foldlM (fun known helper => do
    unless (known.lookup helper.name).isNone do throw (.duplicateFunction helper.name)
    let first : RecordParameter := ⟨helper.parameter, helper.paths⟩
    let parameters := first :: helper.additionalParameters
    unless (parameters.map RecordParameter.name).Nodup do throw (.duplicateParameter helper.name)
    let instantiate := fun actuals => do
      let bindings := (parameters.zip actuals).map fun (parameter, slot) =>
        (parameter.name, parameter.paths, slot)
      let field := resolveBoundField source bindings
      let handle := fun path => return (← field path).handle
      let body ← lowerFieldBlock (resolveRecordCall known bindings) handle (bindings.map Prod.fst) [] helper.body
      let returned ← match helper.result with
        | .unit => pure none
        | result => pure (some (← lowerReturnChoice field helper.name result))
      return (⟨body, returned⟩ : RecordCall)
    let sample := slots.take parameters.length
    unless sample.length == parameters.length do throw (.invalidArgument helper.name)
    let _ ← instantiate sample
    return (helper.name, ⟨parameters, instantiate⟩) :: known) []

private def lower (source : Source) :
    Except Error { mir : MIR // (mir.records.map Prod.fst).Nodup } := do
  let records := (source.root, source.fields) ::
    source.additionalRecords.map (fun entry => (entry.name, entry.fields))
  let slots := recordSlots 0 0 records
  let bindings := slots.map fun (name, slot) => (name, slot.fields.map Prod.fst, slot)
  let roots := slots.map Prod.fst
  if distinct : (records.map Prod.fst).Nodup then
    let [] := source.moves | throw (.syntax "unmoved caller records")
    let [] := source.scopedHelpers | throw (.syntax "record view helper")
    let (binding, name, actuals, inside) ← match source.body with
      | .bindViewMany binding name first additional inside => pure (binding, name, first :: additional, inside)
      | .bindView binding name argument inside => pure (binding, name, [argument], inside)
      | _ => throw (.syntax "bound record view call")
    let known ← lowerRecordHelpers source (slots.map Prod.snd) source.functions
    let some helper := known.lookup name | throw (.unknownFunction name)
    let callerCall := resolveRecordCall known bindings
    let called ← callerCall name actuals
    let some choice := called.returned | throw (.invalidCallResult name)
    unless binding ∉ roots do throw (.invalidArgument binding)
    let window := inside.loanWindow binding
    let (loanMode, loanHandles) := choice.authority
    let field := fun path => return (← resolveBoundField source bindings path).handle
    let callerLoan ← lowerFieldBlock callerCall field roots [⟨binding, loanMode, loanHandles, false⟩] window.before
    let callerTail ← lowerFieldBlock callerCall field roots [] window.after
    let result ← field source.result
    return ⟨⟨1, records, name, helper.parameters.map (fun parameter => (parameter.name, parameter.paths)),
      actuals, called.body, choice, callerLoan, callerTail, result⟩, distinct⟩
  else throw (.invalidArgument source.root)

structure Verified (source : Source) where
  mir : MIR
  distinctRecords : (mir.records.map Prod.fst).Nodup
  lowered : lower source = .ok ⟨mir, distinctRecords⟩
  checked : Structured.check {} mir.code = true

def verify (source : Source) (candidate : Option String) : Except Error (Verified source) := do
  match lowered : lower source with
  | .error error => throw error
  | .ok mir =>
    if let some text := candidate then
      let decoded ← (Json.parse text).mapError fun _ => Error.invalidSourceMIR
      unless encodeCanonicalMIR decoded = encodeCanonicalMIR mir.val do throw .sourceMIRMismatch
    if checked : Structured.check {} mir.val.code = true then
      return ⟨mir.val, mir.property, lowered, checked⟩
    else throw .resourceConflict

theorem Verified.executes {source : Source} (verified : Verified source) :
    ∃ steps final, Structured.Executes Env.empty {} verified.mir.code steps final ∧ final.views = [] :=
  check_executes _ _ _ verified.checked

def Verified.value {source : Source} (verified : Verified source) : Option UInt8 := do
  let (_, final) ← runCode Env.empty {} verified.mir.code
  final.observations.head?

end Aethel.SourceVerification.TwoRecordReturn

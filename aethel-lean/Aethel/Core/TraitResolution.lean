import Std

namespace Aethel.TraitResolution

inductive TypeTerm where
  | variable (id : Nat)
  | constructor (id : Nat) (args : List TypeTerm)
  deriving Repr, BEq

structure Goal where
  trait : Nat
  args : List TypeTerm
  deriving Repr, BEq

structure Rule where
  id : Nat
  head : Goal
  requirements : List Goal
  isDefault : Bool
  deriving Repr, BEq

inductive Evidence where
  | local (index : Nat)
  | project (trait : Nat) (source : Evidence)
  | instanceRule (id : Nat) (children : List Evidence)
  deriving Repr, BEq

abbrev Substitution := List (Nat × TypeTerm)

mutual
def substitute (subst : Substitution) : TypeTerm → TypeTerm
  | .variable id => (subst.lookup id).getD (.variable id)
  | .constructor id args => .constructor id (substituteArgs subst args)
def substituteArgs (subst : Substitution) : List TypeTerm → List TypeTerm
  | [] => []
  | arg :: rest => substitute subst arg :: substituteArgs subst rest
end

def instantiate (subst : Substitution) (goal : Goal) : Goal :=
  ⟨goal.trait, substituteArgs subst goal.args⟩

mutual
def matchTerm (pattern actual : TypeTerm) (subst : Substitution) : Option Substitution :=
  match pattern with
  | .variable id =>
    match subst.lookup id with
    | none => some ((id, actual) :: subst)
    | some prior => if prior == actual then some subst else none
  | .constructor id args =>
    match actual with
    | .constructor other values =>
      if id == other then matchArgs args values subst else none
    | .variable _ => none
def matchArgs (patterns actuals : List TypeTerm) (subst : Substitution) : Option Substitution :=
  match patterns, actuals with
  | [], [] => some subst
  | pattern :: rest, actual :: values => do
    matchArgs rest values (← matchTerm pattern actual subst)
  | _, _ => none
end

abbrev Superclasses := List (Nat × Nat)

inductive Inherits (supers : Superclasses) : Nat → Nat → Prop
  | refl : Inherits supers trait trait
  | step (edge : (source, parent) ∈ supers) (rest : Inherits supers parent target) :
      Inherits supers source target

private def findPath (supers : Superclasses) (target : Nat) :
    Nat → List Nat → (source : Nat) → Option (PLift (Inherits supers source target))
  | depth, visited, source =>
    if h : source = target then some ⟨h ▸ .refl⟩
    else if visited.contains source then none
    else match depth with
      | 0 => none
      | n + 1 => supers.attach.findSome? fun ⟨(child, parent), registered⟩ =>
        if same : child = source then
          (findPath supers target n (source :: visited) parent).map fun rest =>
            ⟨.step (same ▸ registered) rest.down⟩
        else none

private def superclassPath (supers : Superclasses) (source target : Nat) :=
  findPath supers target supers.length [] source

private def hasSuperclassCycle (supers : Superclasses) : Bool :=
  supers.any fun (child, parent) => (superclassPath supers parent child).isSome

mutual
inductive Derives (rules : List Rule) (locals : List Goal) (supers : Superclasses) : Goal → Evidence → Prop
  | local (found : locals[index]? = some goal) : Derives rules locals supers goal (.local index)
  | project (path : Inherits supers source target)
      (evidence : Derives rules locals supers ⟨source, args⟩ dictionary) :
      Derives rules locals supers ⟨target, args⟩ (.project target dictionary)
  | instanceRule (rule : Rule) (subst : Substitution)
      (registered : rule ∈ rules) (head : instantiate subst rule.head = goal)
      (requirements : DerivesList rules locals supers
        (rule.requirements.map (instantiate subst)) children) :
      Derives rules locals supers goal (.instanceRule rule.id children)

inductive DerivesList (rules : List Rule) (locals : List Goal) (supers : Superclasses) :
    List Goal → List Evidence → Prop
  | nil : DerivesList rules locals supers [] []
  | cons : Derives rules locals supers goal evidence → DerivesList rules locals supers goals rest →
      DerivesList rules locals supers (goal :: goals) (evidence :: rest)
end

-- Propositional equality is used to attest the result of executable matching.
mutual
def termEq : (lhs rhs : TypeTerm) → Decidable (lhs = rhs)
  | .variable a, .variable b =>
    if h : a = b then isTrue (by cases h; rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .constructor a xs, .constructor b ys =>
    if h : a = b then
      match argsEq xs ys with
      | isTrue e => isTrue (by cases h; cases e; rfl)
      | isFalse e => isFalse (by intro p; cases p; exact e rfl)
    else isFalse (by intro e; cases e; exact h rfl)
  | .variable _, .constructor .. | .constructor .., .variable _ =>
    isFalse (by intro h; cases h)
def argsEq : (lhs rhs : List TypeTerm) → Decidable (lhs = rhs)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match termEq x y, argsEq xs ys with
    | isTrue h, isTrue t => isTrue (by cases h; cases t; rfl)
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse t => isFalse (by intro e; cases e; exact t rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq Goal := fun ⟨t, xs⟩ ⟨u, ys⟩ =>
  if h : t = u then
    match argsEq xs ys with
    | isTrue e => isTrue (by cases h; cases e; rfl)
    | isFalse e => isFalse (by intro p; cases p; exact e rfl)
  else isFalse (by intro e; cases e; exact h rfl)

private def collect
    (solve : (goal : Goal) → Option { evidence // Derives rules locals supers goal evidence }) :
    (goals : List Goal) → Option { evidence // DerivesList rules locals supers goals evidence }
  | [] => some ⟨[], .nil⟩
  | goal :: rest => do
    let first ← solve goal
    let tail ← collect solve rest
    return ⟨first.val :: tail.val, .cons first.property tail.property⟩

private def findLocal (goal : Goal) :
    (locals : List Goal) → Option { index : Nat // locals[index]? = some goal }
  | [] => none
  | first :: rest =>
    if h : first = goal then some ⟨0, congrArg some h⟩
    else (findLocal goal rest).map fun ⟨i, hi⟩ => ⟨i + 1, hi⟩

private def adapt (goal : Goal) (source : Nat)
    (dictionary : { e // Derives rules locals supers ⟨source, goal.args⟩ e }) :
    Option { e // Derives rules locals supers goal e } :=
  if h : source = goal.trait then
    some ⟨dictionary.val, h ▸ dictionary.property⟩
  else
    (superclassPath supers source goal.trait).map fun path =>
      ⟨.project goal.trait dictionary.val, .project path.down dictionary.property⟩

private def candidates (rules : List Rule) (supers : Superclasses) (goal : Goal) :=
  rules.attach.filterMap fun rule =>
    if (superclassPath supers rule.val.head.trait goal.trait).isSome then
      (matchArgs rule.val.head.args goal.args []).map fun subst => (rule, subst)
    else none

private def preferExact {rules : List Rule} (trait : Nat)
    (hits : List ({ r // r ∈ rules } × Substitution)) :=
  let exactHits := hits.filter fun (rule, _) => rule.val.head.trait == trait
  if exactHits.isEmpty then hits else exactHits

private def scopedCandidates {rules : List Rule} (scopes : List (List Nat))
    (hits : List ({ r // r ∈ rules } × Substitution)) :
    List ({ r // r ∈ rules } × Substitution) :=
  match scopes with
  | [] => []
  | names :: rest =>
    let selected := hits.filter fun (rule, _) => names.contains rule.val.id
    if selected.isEmpty then scopedCandidates rest hits else selected

private def inheritedLocals (rules : List Rule) (locals : List Goal) (supers : Superclasses)
    (goal : Goal) : List { e // Derives rules locals supers goal e } :=
  (supers.map Prod.fst).eraseDups.filterMap fun trait => do
    let ⟨index, proof⟩ ← findLocal ⟨trait, goal.args⟩ locals
    adapt goal trait ⟨.local index, .local proof⟩

mutual
def termSize : TypeTerm → Nat
  | .variable _ => 1
  | .constructor _ args => 1 + argsSize args
def argsSize : List TypeTerm → Nat
  | [] => 0
  | arg :: rest => termSize arg + argsSize rest
end

def solve (rules : List Rule) (locals : List Goal) (scopes : List (List Nat))
    (supers : Superclasses) :
    Nat → List Goal → (goal : Goal) → Option { evidence // Derives rules locals supers goal evidence }
  | 0, _, _ => none
  | depth + 1, active, goal => do
    if active.contains goal then none else
    let hits := candidates rules supers goal
    let explicit := scopedCandidates scopes hits
    if explicit.isEmpty then
      if let some ⟨index, found⟩ := findLocal goal locals then
        return ⟨.local index, .local found⟩
      match inheritedLocals rules locals supers goal with
      | [] => pure ()
      | [dictionary] => return dictionary
      | _ => return ← none
    let selected := if explicit.isEmpty then hits.filter fun (rule, _) => rule.val.isDefault
      else explicit
    let [(rule, subst)] := preferExact goal.trait selected | none
    let source := rule.val.head.trait
    if head : instantiate subst rule.val.head = ⟨source, goal.args⟩ then
      let requirements := rule.val.requirements.map (instantiate subst)
      if requirements.any (fun child => argsSize child.args ≥ argsSize goal.args) then none else
      let children ← collect (solve rules locals scopes supers depth (goal :: active)) requirements
      adapt goal source ⟨.instanceRule rule.val.id children.val,
        .instanceRule rule.val subst rule.property head children.property⟩
    else none

def resolve (rules : List Rule) (locals : List Goal) (scopes : List (List Nat))
    (goal : Goal) (depth : Nat := 128) (superclasses : Superclasses := []) : Option Evidence :=
  if hasSuperclassCycle superclasses then none else
    (solve rules locals scopes superclasses depth [] goal).map Subtype.val

theorem resolve_sound (h : resolve rules locals scopes goal depth supers = some evidence) :
    Derives rules locals supers goal evidence := by
  unfold resolve at h
  split at h
  · contradiction
  · obtain ⟨result, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact result.property

inductive Kind where
  | type
  | arrow (domain codomain : Kind)
  deriving Repr, BEq

structure Kinds where
  constructorKind : Nat → Option Kind
  traitKinds : Nat → Option (List Kind)
  variableKind : Nat → Option Kind := fun _ => none
  ruleVariableKind : Nat → Nat → Option Kind := fun _ _ => none

mutual
def kindOf (constructors variables : Nat → Option Kind) : TypeTerm → Option Kind
  | .variable id => variables id
  | .constructor id args => do
    applyKinds constructors variables args (← constructors id)
def applyKinds (constructors variables : Nat → Option Kind) :
    List TypeTerm → Kind → Option Kind
  | [], kind => some kind
  | arg :: rest, .arrow domain codomain => do
    if (← kindOf constructors variables arg) == domain then
      applyKinds constructors variables rest codomain
    else none
  | _ :: _, .type => none
end

private def goalWellKinded (kinds : Kinds) (variables : Nat → Option Kind)
    (goal : Goal) : Bool :=
  match kinds.traitKinds goal.trait with
  | none => false
  | some expected =>
    goal.args.length == expected.length &&
      (goal.args.zip expected).all fun (ty, kind) =>
        kindOf kinds.constructorKind variables ty == some kind

mutual
private def variablesIn : TypeTerm → List Nat
  | .variable id => [id]
  | .constructor _ args => argumentVariables args
private def argumentVariables : List TypeTerm → List Nat
  | [] => []
  | arg :: rest => variablesIn arg ++ argumentVariables rest
end

private def ruleWellKinded (kinds : Kinds) (rule : Rule) : Bool :=
  let check := goalWellKinded kinds (kinds.ruleVariableKind rule.id)
  let bound := argumentVariables rule.head.args
  check rule.head && rule.requirements.all fun requirement =>
    check requirement && (argumentVariables requirement.args).all bound.contains

private def replaceVariable (id : Nat) (value : TypeTerm)
    (equations : List (TypeTerm × TypeTerm)) : List (TypeTerm × TypeTerm) :=
  equations.map fun (lhs, rhs) => (substitute [(id, value)] lhs, substitute [(id, value)] rhs)

private def unifies : Nat → List (TypeTerm × TypeTerm) → Option Bool
  | _, [] => some true
  | 0, _ :: _ => none
  | budget + 1, (lhs, rhs) :: rest =>
    match lhs, rhs with
    | .variable a, .variable b =>
      if a == b then unifies budget rest
      else unifies budget (replaceVariable a rhs rest)
    | .variable id, value | value, .variable id =>
      if (variablesIn value).contains id then some false
      else unifies budget (replaceVariable id value rest)
    | .constructor a xs, .constructor b ys =>
      if a == b && xs.length == ys.length then unifies budget (xs.zip ys ++ rest)
      else some false

private def definitelyDisjoint (lhs rhs : Goal) : Bool :=
  if lhs.trait != rhs.trait || lhs.args.length != rhs.args.length then true
  else
    let rename := (argumentVariables rhs.args).map fun id =>
      (id, TypeTerm.variable (id + (argumentVariables lhs.args).foldl max 0 + 1))
    unifies 4096 (lhs.args.zip (substituteArgs rename rhs.args)) == some false

private def defaultsDisjoint (rules : List Rule) : Bool :=
  let defaults := rules.filter Rule.isDefault
  defaults.all fun left => defaults.all fun right =>
    left.id == right.id || definitelyDisjoint left.head right.head

def resolveKinded (kinds : Kinds) (rules : List Rule) (locals : List Goal)
    (scopes : List (List Nat)) (goal : Goal)
    (depth : Nat := 128) (superclasses : Superclasses := []) : Option Evidence := do
  let check := goalWellKinded kinds kinds.variableKind
  let ids := rules.map Rule.id
  let validEdges := superclasses.all fun (child, parent) =>
    (kinds.traitKinds child).isSome && kinds.traitKinds child == kinds.traitKinds parent
  if check goal && locals.all check && rules.all (ruleWellKinded kinds) &&
      ids.eraseDups.length == ids.length && validEdges && defaultsDisjoint rules then
    resolve rules locals scopes goal depth superclasses
  else none

theorem resolveKinded_sound
    (h : resolveKinded kinds rules locals scopes goal depth supers = some evidence) :
    Derives rules locals supers goal evidence := by
  unfold resolveKinded at h
  dsimp only at h
  split at h
  · exact resolve_sound h
  · contradiction

end Aethel.TraitResolution

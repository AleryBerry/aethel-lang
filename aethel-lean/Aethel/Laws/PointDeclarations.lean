import Aethel.Laws.PointPackage
import Aethel.Laws.PointScalars

namespace Aethel.PointPackage

open LawAutoProver PointLaws

structure Parameter where
  name : String
  width : Width
  deriving BEq, Repr

def parseWidth : String → Except String Width
  | "u8" => .ok .u8
  | "u16" => .ok .u16
  | "u32" => .ok .u32
  | ty => .error s!"unsupported law parameter type '{ty}'"

private def isParameterName (name : String) : Bool :=
  name.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    name.toList.all (fun c => c.isAlphanum || c == '_')

def parseParameters : Nat → List String → Except String (List Parameter)
  | _, [")"] => .ok []
  | fuel + 1, name :: ":" :: ty :: "," :: tail => do
    unless isParameterName name do throw "invalid law parameter name"
    let width ← parseWidth ty
    return ⟨name, width⟩ :: (← parseParameters fuel tail)
  | _ + 1, [name, ":", ty, ")"] => do
    unless isParameterName name do throw "invalid law parameter name"
    return [⟨name, ← parseWidth ty⟩]
  | _, _ => .error "expected typed scalar law parameters"

private def lookupParameter (params : List Parameter) (name : String) :
    Option (Nat × Width) :=
  (params.zipIdx.find? (fun p => p.1.name == name)).map (fun p => (p.2, p.1.width))

/-- The expected width is inferred from parameter references in the comparison.
    Literal-only comparisons default to u32. -/
def comparisonWidth (params : List Parameter) (tokens : List String) : Except String Width := do
  let widths := tokens.filterMap (fun t => (lookupParameter params t).map Prod.snd)
  let width := widths.headD .u32
  unless widths.all (· == width) do throw "mixed scalar widths in law comparison"
  return width

private def parseAtom (params : List Parameter) (width : Width) (token : String) :
    Except String (Scalar width) := do
  if let some (id, actual) := lookupParameter params token then
    unless actual == width do throw "law operand width mismatch"
    return .local id
  if let some value := token.toNat? then
    unless value < 2 ^ width.bits do throw "law literal exceeds its scalar width"
    return .literal (BitVec.ofNat width.bits value)
  throw s!"unknown law operand '{token}'"

private def parseScalarTail (params : List Parameter) (width : Width) :
    Nat → Scalar width → List String → Except String (Scalar width)
  | _, lhs, [] => .ok lhs
  | fuel + 1, lhs, op :: rhs :: tail => do
    let value ← parseAtom params width rhs
    match op with
    | "-|" => parseScalarTail params width fuel (.subSat lhs value) tail
    | "+" => parseScalarTail params width fuel (.add lhs value) tail
    | _ => throw s!"unsupported law operator '{op}'"
  | _, _, _ => .error "expected scalar law expression"

def parseScalar (params : List Parameter) (width : Width) (tokens : List String) :
    Except String (Scalar width) := do
  let token :: tail := tokens | throw "expected law operand"
  parseScalarTail params width (tail.length + 1) (← parseAtom params width token) tail

private def comparisonOperator (token : String) : Bool :=
  ["==", "!=", "<", "<=", ">", ">="].contains token

def parsePredicate (params : List Parameter) (tokens : List String) :
    Except String (LawProp × List LawProp) := do
  if tokens == ["true"] then return (.tt, [])
  if tokens == ["false"] then return (.ff, [])
  let width ← comparisonWidth params tokens
  let left := tokens.takeWhile (fun t => !comparisonOperator t)
  let op :: right := tokens.dropWhile (fun t => !comparisonOperator t) |
    throw "expected law comparison"
  let lhs ← parseScalar params width left
  let rhs ← parseScalar params width right
  let proposition := match op with
    | "==" => LawProp.eq lhs.symbolic rhs.symbolic
    | "!=" => .ne lhs.symbolic rhs.symbolic
    | "<" => .lt lhs.symbolic rhs.symbolic
    | "<=" => .le lhs.symbolic rhs.symbolic
    | ">" => .lt rhs.symbolic lhs.symbolic
    | _ => .le rhs.symbolic lhs.symbolic
  return (proposition, lhs.obligations ++ rhs.obligations)

structure ElaboratedLaw where
  parameters : List Parameter
  clauses : List Declaration

private def clauseBoundary (token : String) : Bool :=
  [";", "when", "always", "never", "preserves"].contains token

private def elaborateClauses (params : List Parameter) (typeFacts : List LawProp) :
    Nat → List LawProp → List String → Except String (List Declaration)
  | _, _, [] => .ok []
  | 0, _, _ => .error "proof clause budget exhausted"
  | fuel + 1, premises, ";" :: tail => elaborateClauses params typeFacts fuel premises tail
  | _ + 1, _, "preserves" :: _ => .error "preserves requires a before-and-after interval"
  | fuel + 1, premises, tokens@(head :: tail) => do
    let marked := ["when", "always", "never"].contains head
    let input := if marked then tail else tokens
    let expression := input.takeWhile (fun t => !clauseBoundary t)
    let rest := input.dropWhile (fun t => !clauseBoundary t)
    let (predicate, obligations) ← parsePredicate params expression
    let facts := typeFacts ++ premises
    unless obligations.all (provePoint facts) do throw "law arithmetic range obligation unproved"
    if head == "when" then
      elaborateClauses params typeFacts fuel (premises ++ [predicate]) rest
    else
      let conclusion := if head == "never" then .not predicate else predicate
      let clause : Declaration := ⟨facts, conclusion⟩
      return clause :: (← elaborateClauses params typeFacts fuel premises rest)

def LawSource.elaborate (source : LawSource) : Except String ElaboratedLaw := do
  let "(" :: tail := source.parameters | throw "expected law parameter list"
  let parameters ← parseParameters (tail.length + 1) tail
  unless (parameters.map Parameter.name).Nodup do throw "duplicate law parameter"
  let typeFacts := parameters.zipIdx.map fun (p, id) =>
    LawProp.lt (.var id) (.const (2 ^ p.width.bits))
  let clauses ← elaborateClauses parameters typeFacts (source.clauses.length + 1) [] source.clauses
  if clauses.isEmpty then throw "expected at least one law conclusion"
  return ⟨parameters, clauses⟩

def ElaboratedLaw.check (law : ElaboratedLaw) : Bool :=
  law.clauses.all Declaration.check

theorem ElaboratedLaw.check_sound (law : ElaboratedLaw) (accepted : law.check = true) :
    ∀ clause ∈ law.clauses, clause.Valid :=
  fun clause member => clause.check_sound (List.all_eq_true.mp accepted clause member)

structure CheckedLaw where
  source : LawSource
  law : ElaboratedLaw
  elaborates : source.elaborate = .ok law
  valid : ∀ clause ∈ law.clauses, clause.Valid

def CheckedSnapshot.checkLaw (checked : CheckedSnapshot) (caller : String)
    (qualifier : Option String) (name : String) : Except String CheckedLaw := do
  let source ← checked.resolveLaw caller qualifier name
  match elaborates : source.elaborate with
  | .error message => throw s!"law '{name}': {message}"
  | .ok law =>
    if accepted : law.check = true then
      return ⟨source, law, elaborates, law.check_sound accepted⟩
    else throw s!"unproved declaration '{source.moduleKey}.{name}'"

structure Argument where
  width : Width
  expression : Scalar width

def argumentMap (arguments : List Argument) (id : Nat) : LawExpr :=
  match arguments[id]? with
  | some arg => arg.expression.symbolic
  | none => .const 0

def ElaboratedLaw.checkArguments (law : ElaboratedLaw) (arguments : List Argument)
    (facts : List LawProp) : Bool :=
  (law.parameters.map Parameter.width == arguments.map Argument.width) &&
    arguments.all (fun arg => arg.expression.check facts) &&
    law.clauses.all (fun clause => clause.checkApplication (argumentMap arguments) facts)

theorem ElaboratedLaw.checkArguments_sound (law : ElaboratedLaw) (arguments : List Argument)
    (facts : List LawProp) (env : Env)
    (accepted : law.checkArguments arguments facts = true)
    (valid : ∀ fact ∈ facts, fact.Holds env) :
    ∀ clause ∈ law.clauses, (substituteProp (argumentMap arguments) clause.conclusion).Holds env := by
  simp only [checkArguments, Bool.and_eq_true, List.all_eq_true] at accepted
  exact fun clause member =>
    clause.checkApplication_sound (argumentMap arguments) facts env (accepted.2 clause member) valid

/-- The caller supplies its elaborated context, with local index matching position.
    Every exported fact is valid whenever the incoming context holds. -/
structure CheckedSite (incoming : List LawProp) where
  conclusions : List LawProp
  sound : ∀ env, (∀ fact ∈ incoming, fact.Holds env) →
    ∀ conclusion ∈ conclusions, conclusion.Holds env

def checkGoals (incoming goals : List LawProp) : Except String (CheckedSite incoming) :=
  if accepted : goals.all (provePoint incoming) = true then
    .ok ⟨goals, fun env valid goal member =>
      provePoint_sound incoming goal env (List.all_eq_true.mp accepted goal member) valid⟩
  else .error "unproved proof obligation"

private def implication (premises : List LawProp) (goal : LawProp) : LawProp :=
  premises.foldr LawProp.imp goal

private def inlineGoals (locals : List Parameter) :
    Nat → List LawProp → List String → Except String (List LawProp × Bool)
  | _, _, [] => .ok ([], false)
  | 0, _, _ => .error "inline proof clause budget exhausted"
  | fuel + 1, premises, ";" :: tail => inlineGoals locals fuel premises tail
  | _ + 1, _, "preserves" :: _ => .error "preserves requires a before-and-after interval"
  | fuel + 1, premises, tokens@(head :: tail) => do
    let marked := ["when", "always", "never"].contains head
    let input := if marked then tail else tokens
    let expression := input.takeWhile (fun t => !clauseBoundary t)
    let rest := input.dropWhile (fun t => !clauseBoundary t)
    let (predicate, obligations) ← parsePredicate locals expression
    let guards := obligations.map (implication premises)
    if head == "when" then
      let (later, hasConclusion) ← inlineGoals locals fuel (premises ++ [predicate]) rest
      return (guards ++ later, hasConclusion)
    let conclusion := if head == "never" then .not predicate else predicate
    let (later, _) ← inlineGoals locals fuel premises rest
    return (guards ++ (implication premises conclusion :: later), true)

def checkInline (locals : List Parameter) (incoming : List LawProp)
    (tokens : List String) : Except String (CheckedSite incoming) := do
  let (goals, hasConclusion) ← inlineGoals locals (tokens.length + 1) [] tokens
  unless hasConclusion do throw "expected an inline law conclusion"
  if accepted : goals.all (provePoint incoming) = true then
    return ⟨goals, fun env valid goal member =>
      provePoint_sound incoming goal env (List.all_eq_true.mp accepted goal member) valid⟩
  else throw "unproved inline law"

def checkNamed (checked : CheckedSnapshot) (caller : String) (qualifier : Option String)
    (name : String) (arguments : List Argument) (incoming : List LawProp) :
    Except String (CheckedSite incoming) := do
  let declaration ← checked.checkLaw caller qualifier name
  let law := declaration.law
  if accepted : law.checkArguments arguments incoming = true then
    let instantiate := fun clause : Declaration =>
      substituteProp (argumentMap arguments) clause.conclusion
    return ⟨law.clauses.map instantiate, by
      intro env valid conclusion member
      obtain ⟨clause, hClause, rfl⟩ := List.mem_map.mp member
      exact law.checkArguments_sound arguments incoming env accepted valid clause hClause⟩
  else throw s!"unproved premises or invalid arguments for law '{name}'"

private def checksInline (facts : List LawProp) (text : String) : Bool :=
  match checkInline [⟨"hp", .u32⟩, ⟨"dmg", .u32⟩, ⟨"after", .u32⟩]
      facts (SourceVerification.tokens text) with
  | .ok _ => true
  | .error _ => false

#guard checksInline [.eq (.var 2) (.sub (.var 0) (.var 1))] "always after <= hp; never after > hp"
#guard !checksInline [.eq (.var 2) (.var 1)] "always after <= hp"
#guard checksInline [] "when dmg <= hp always dmg <= hp"
#guard !checksInline [] "always dmg <= hp"

private def checksLaw (source : String) : Bool :=
  match (⟨"Combat", source⟩ : Source).laws with
  | .ok [law] =>
    match law.elaborate with
    | .ok elaborated => elaborated.check
    | .error _ => false
  | _ => false

#guard checksLaw "pub law damage(hp: u32, dmg: u32) { always hp -| dmg <= hp }"
#guard !checksLaw "pub law damage(hp: u32, dmg: u32) { always dmg <= hp }"
#guard !checksLaw "pub law damage(hp: u8, dmg: u32) { always hp -| dmg <= hp }"
#guard !checksLaw "law overflow(x: u8) { always x + 1 >= x }"

private def checksApplication (arguments : List Argument) : Bool :=
  match (⟨"Combat", "law damage(hp: u32, dmg: u32) { when dmg <= hp always hp -| dmg <= hp }"⟩ : Source).laws with
  | .ok [law] =>
    match law.elaborate with
    | .ok elaborated => elaborated.checkArguments arguments []
    | .error _ => false
  | _ => false

private def literalArgument (width : Width) (value : Nat) : Argument :=
  ⟨width, .literal (BitVec.ofNat width.bits value)⟩

#guard checksApplication [literalArgument .u32 10, literalArgument .u32 2]
#guard !checksApplication [literalArgument .u32 2, literalArgument .u32 10]
#guard !checksApplication [literalArgument .u32 10, literalArgument .u8 2]
#guard !checksApplication [literalArgument .u32 10]

end Aethel.PointPackage

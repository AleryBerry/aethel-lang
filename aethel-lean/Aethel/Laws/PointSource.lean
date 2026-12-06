import Aethel.Laws.PointFlow

namespace Aethel.PointPackage

open LawAutoProver PointLaws

structure Function where
  name : String
  parameters : List Parameter
  result : Width
  flow : Flow

def Function.entryFacts (fn : Function) : List LawProp :=
  fn.parameters.zipIdx.map fun (p, id) => .lt (.var id) (.const (2 ^ p.width.bits))

private def splitName (tokens : List String) : Except String (Option String × String) := do
  let parts := tokens.filter (· != ".")
  match parts.reverse with
  | [] => throw "expected law name"
  | name :: qualifier =>
    unless tokens == (parts.intersperse ".") do throw "invalid qualified law name"
    return (if qualifier.isEmpty then none else some (String.intercalate "." qualifier.reverse), name)

private def groups : Nat → List String → Except String (List (List String))
  | _, [] => .ok []
  | 0, _ => .error "argument budget exhausted"
  | fuel + 1, tokens => do
    let arg := tokens.takeWhile (· != ",")
    let rest := tokens.dropWhile (· != ",")
    if arg.isEmpty then throw "expected law argument"
    return arg :: (← groups fuel (rest.drop 1))

private def parseArguments (locals : List Parameter) (parameters : List Parameter)
    (tokens : List String) : Except String (List Argument) := do
  let operands ← groups (tokens.length + 1) tokens
  unless operands.length == parameters.length do throw "law argument count mismatch"
  (parameters.zip operands).mapM fun (parameter, operand) => do
    let expression ← parseScalar locals parameter.width operand
    return ⟨parameter.width, expression⟩

private def withObligations (goals : List LawProp) (next : Flow) : Flow :=
  if goals.isEmpty then next else .obligations goals next

private def initializerStart : List String → Except String (Option Width × List String)
  | ":" :: ty :: "=" :: tail => do
    return (some (← parseWidth ty), tail)
  | "=" :: tail => .ok (none, tail)
  | _ => .error "expected scalar let initializer"

/-- A same-width scalar helper with a single expression and no calls. -/
private structure Helper where
  name : String
  width : Width
  arity : Nat
  body : Scalar width

private def operand (helpers : List Helper) (locals : List Parameter) (width : Width)
    (tokens : List String) : Except String (Scalar width) := do
  match tokens with
  | name :: "(" :: tail =>
    let some helper := helpers.find? (·.name == name) | throw s!"unsupported scalar helper '{name}'"
    unless tail.getLast? == some ")" do throw "unterminated helper call"
    let argv ← groups (tail.length + 1) tail.dropLast
    unless argv.length == helper.arity do throw "helper argument count mismatch"
    if h : helper.width = width then
      let args ← argv.mapM fun arg => do
        unless arg.length == 1 do throw "helper arguments must be scalar locals or literals"
        parseScalar locals width arg
      let body : Scalar width := h ▸ helper.body
      return body.instantiate (fun id => args[id]?.getD (.literal 0))
    else throw "helper result width mismatch"
  | _ => parseScalar locals width tokens

private def inferredWidth (helpers : List Helper) (locals : List Parameter)
    (expression : List String) : Except String Width :=
  match expression with
  | name :: "(" :: _ =>
    match helpers.find? (·.name == name) with
    | some helper => .ok helper.width
    | none => .error s!"unsupported scalar helper '{name}'"
  | _ => comparisonWidth locals expression

private def splitFunctions : Nat → List Helper → List String → Except String (List Helper × List String)
  | 0, _, _ => .error "proof function count exceeds parser budget"
  | fuel + 1, helpers, tokens@("fn" :: name :: "(" :: rest) => do
    let parameters := rest.takeWhile (· != ")")
    let ")" :: "->" :: ty :: "{" :: body := rest.dropWhile (· != ")") |
      throw "expected scalar function result and body"
    let content := body.takeWhile (· != "}")
    let tail := (body.dropWhile (· != "}")).drop 1
    if tail.head? != some "fn" then return (helpers, tokens)
    let width ← parseWidth ty
    let params ← parseParameters (parameters.length + 1) (parameters ++ [")"])
    unless (params.map Parameter.name).Nodup do throw "duplicate scalar helper parameter"
    unless params.all (fun p => p.width == width) do throw "unsupported scalar helper parameter width"
    unless !(helpers.any (·.name == name)) do throw "duplicate scalar helper"
    let expression := if content.head? == some "return" then content.drop 1 else content
    let expression := if expression.getLast? == some ";" then expression.dropLast else expression
    let parsed ← parseScalar params width expression
    splitFunctions fuel (helpers ++ [⟨name, width, params.length, parsed⟩]) tail
  | _, _, _ => .error "expected a proof-bearing function"

private def statements (package : CheckedSnapshot) (caller : String) (result : Width) (helpers : List Helper) :
    Nat → List Parameter → List String → Except String Flow
  | 0, _, _ => .error "proof function parser budget exhausted"
  | fuel + 1, locals, ";" :: tail => statements package caller result helpers fuel locals tail
  | fuel + 1, locals, "let" :: name :: rest => do
    if locals.any (·.name == name) then throw "duplicate scalar local"
    let (annotation, initializer) ← initializerStart rest
    let expression := initializer.takeWhile (· != ";")
    let ";" :: tail := initializer.dropWhile (· != ";") |
      throw "expected ';' after scalar let"
    let width ← match annotation with
      | some width => pure width
      | none => inferredWidth helpers locals expression
    let value ← operand helpers locals width expression
    let next ← statements package caller result helpers fuel (locals ++ [⟨name, width⟩]) tail
    return withObligations value.obligations (.bind locals.length value.symbolic next)
  | fuel + 1, locals, "assert" :: "{" :: rest => do
    let clauses := rest.takeWhile (· != "}")
    let "}" :: tail := rest.dropWhile (· != "}") | throw "unterminated assertion"
    return .assertion locals clauses (← statements package caller result helpers fuel locals tail)
  | fuel + 1, locals, "apply" :: rest => do
    let (qualifier, name) ← splitName (rest.takeWhile (· != "("))
    let "(" :: operands := rest.dropWhile (· != "(") | throw "expected law argument list"
    let ")" :: tail := operands.dropWhile (· != ")") | throw "unterminated law argument list"
    let law ← package.checkLaw caller qualifier name
    let args ← parseArguments locals law.law.parameters (operands.takeWhile (· != ")"))
    return .application caller qualifier name args
      (← statements package caller result helpers fuel locals tail)
  | _ + 1, locals, body => do
    let expression := if body.head? == some "return" then body.drop 1 else body
    let expression := if expression.getLast? == some ";" then expression.dropLast else expression
    let value ← operand helpers locals result expression
    return withObligations value.obligations (.ret value.symbolic)

/-- Elaborate the currently supported straight-line proof function directly
    from the entry source. The whole body must be consumed. -/
def elaborateEntry (package : CheckedSnapshot) : Except String Function := do
  let entry := package.snapshot.entry
  let some source := package.snapshot.find entry | throw "unknown entry module"
  let (_, bodyTokens) ← source.imports
  let (helpers, tokens) ← splitFunctions (bodyTokens.length + 1) [] bodyTokens
  let "fn" :: name :: "(" :: rest := tokens | throw "expected a proof-bearing function"
  let ")" :: "->" :: ty :: "{" :: body := rest.dropWhile (· != ")") |
    throw "expected scalar function result and body"
  let parameters ← parseParameters (rest.length + 1) (rest.takeWhile (· != ")") ++ [")"])
  unless (parameters.map Parameter.name).Nodup do throw "duplicate function parameter"
  let result ← parseWidth ty
  unless body.getLast? == some "}" do throw "expected closing function brace"
  let flow ← statements package entry result helpers (body.length + 1) parameters body.dropLast
  return ⟨name, parameters, result, flow⟩

structure Admitted (package : CheckedSnapshot) where
  function : Function
  elaborates : elaborateEntry package = .ok function
  evidence : Accepted package function.entryFacts function.flow

def admitProofSource (package : CheckedSnapshot) : Except String (Admitted package) :=
  match elaborates : elaborateEntry package with
  | .error message => .error message
  | .ok function => do
    return ⟨function, elaborates, ← function.flow.check package function.entryFacts⟩

theorem Admitted.traceSafe {package : CheckedSnapshot} (admitted : Admitted package)
    (env : Env) (parametersFit : FactsHold admitted.function.entryFacts env) :
    admitted.evidence.TraceSafe env :=
  admitted.evidence.traceSafe env parametersFit

private def checksSource (value : String) : Bool :=
  let entry := "import Combat\nfn damage(hp: u32, dmg: u32) -> u32 { let after = " ++ value ++
    "; apply Combat.damage_never_heals(hp,dmg); assert { always after <= hp } after }"
  let package : CheckedSnapshot := ⟨⟨1, "main", [
    ⟨"Combat", "pub law damage_never_heals(hp: u32, dmg: u32) { always hp -| dmg <= hp }"⟩,
    ⟨"main", entry⟩]⟩, rfl, by change (["Combat", "main"] : List String).Nodup; decide,
      by change "main" ∈ (["Combat", "main"] : List String); decide⟩
  match admitProofSource package with
  | .ok _ => true
  | .error _ => false

#guard checksSource "hp -| dmg"
#guard !checksSource "dmg"

end Aethel.PointPackage

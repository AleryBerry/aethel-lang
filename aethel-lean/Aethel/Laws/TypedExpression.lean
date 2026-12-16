import Aethel.Laws.PointDeclarations

/-! Typed expressions accepted from source and interpreted over recursive
logical values. This first source fragment deliberately has a small expression
grammar: names, typed literals, and the recursive Option/Result constructors.
Arrays, slices, records, and floats remain fully usable as parameter/result
types and can be returned by name without erasure. -/
namespace Aethel.Laws.TypedExpression

open Aethel.Laws.TypedValues
open Aethel.PointPackage

structure Binding where
  name : String
  type : Ty
  raw : RawValue

abbrev Environment := List Binding

private def lookup {ty : Ty} (env : Environment) (name : String) : Option (Value ty) :=
  match env.find? (·.name == name) with
  | none => Option.none
  | some binding =>
    if binding.type == ty then
      if valid : validateFuel (ty.depth + 1) ty binding.raw = true then
        Option.some ⟨binding.raw, validateFuel_sound (ty.depth + 1) ty binding.raw valid⟩
      else Option.none
    else Option.none

/-! The indexed expression type prevents a well-typed term from claiming a
different recursive type. The evaluator preserves the `HasType` evidence. -/
inductive Expr : Ty → Type where
  | variable (variableType : Ty) (name : String) : Expr variableType
  | value {ty : Ty} (value : Value ty) : Expr ty
  | none (element : Ty) : Expr (.option element)
  | some {element : Ty} (value : Expr element) : Expr (.option element)
  | ok {success failure : Ty} (value : Expr success) : Expr (.result success failure)
  | error {success failure : Ty} (value : Expr failure) : Expr (.result success failure)
  | boolNot (value : Expr .bool) : Expr .bool
  deriving Repr

def Expr.eval {ty : Ty} (expr : Expr ty) (env : Environment) : Option (Value ty) :=
  match expr with
  | .variable _ name => lookup env name
  | Expr.value val => Option.some val
  | .none _ => Option.some ⟨RawValue.none, HasType.none _⟩
  | .some inner => do
    let result ← inner.eval env
    return ⟨RawValue.some result.val, HasType.some result.property⟩
  | .ok inner => do
    let result ← inner.eval env
    return ⟨RawValue.ok result.val, HasType.ok result.property⟩
  | .error inner => do
    let result ← inner.eval env
    return ⟨RawValue.error result.val, HasType.error result.property⟩
  | .boolNot inner => do
    let result ← inner.eval env
    match result.val with
    | .bool b => return ⟨RawValue.bool (!b), HasType.bool (!b)⟩
    | _ => Option.none

def Expr.EnvironmentValid {ty : Ty} : Expr ty → Environment → Prop
  | .variable variableType name, env =>
      ∃ binding, env.find? (·.name == name) = Option.some binding ∧
        binding.type == variableType ∧
        validateFuel (variableType.depth + 1) variableType binding.raw = true
  | .value _, _ | .none _, _ => True
  | .some inner, env | .ok inner, env | .error inner, env => inner.EnvironmentValid env
  | .boolNot inner, env => inner.EnvironmentValid env

/-- Every expression accepted by the source fragment returns for every
environment that supplies validated values for its referenced variables. -/
theorem Expr.eval_total {ty : Ty} (expr : Expr ty) (env : Environment)
    (valid : expr.EnvironmentValid env) : ∃ value, expr.eval env = Option.some value := by
  induction expr with
  | «variable» variableType name =>
    obtain ⟨binding, found, sameType, checked⟩ := valid
    refine ⟨⟨binding.raw, validateFuel_sound (variableType.depth + 1) variableType binding.raw checked⟩, ?_⟩
    simp [Expr.eval, lookup, found, sameType, checked]
  | value literal => exact ⟨literal, rfl⟩
  | none element => exact ⟨⟨RawValue.none, HasType.none element⟩, rfl⟩
  | some inner ih =>
    obtain ⟨value, evaluates⟩ := ih valid
    exact ⟨⟨RawValue.some value.val, HasType.some value.property⟩,
      by simp [Expr.eval, evaluates]⟩
  | ok inner ih =>
    obtain ⟨value, evaluates⟩ := ih valid
    exact ⟨⟨RawValue.ok value.val, HasType.ok value.property⟩,
      by simp [Expr.eval, evaluates]⟩
  | error inner ih =>
    obtain ⟨value, evaluates⟩ := ih valid
    exact ⟨⟨RawValue.error value.val, HasType.error value.property⟩,
      by simp [Expr.eval, evaluates]⟩
  | boolNot inner ih =>
    obtain ⟨value, evaluates⟩ := ih valid
    cases value with
    | mk raw typed =>
      cases raw with
      | bool b => exact ⟨⟨RawValue.bool (!b), HasType.bool (!b)⟩,
          by simp [Expr.eval, evaluates]⟩
      | integer kind number => cases typed
      | strictFloat kind bits => cases typed
      | record fields => cases typed
      | none => cases typed
      | some nested => cases typed
      | ok nested => cases typed
      | error nested => cases typed
      | array values => cases typed
      | slice values => cases typed

def Expr.evalRaw {ty : Ty} (expr : Expr ty) (env : Environment) : Option RawValue :=
  (expr.eval env).map Subtype.val

theorem Expr.eval_sound {ty : Ty} (expr : Expr ty) (env : Environment)
    (result : Value ty) (_evaluates : expr.eval env = Option.some result) : HasType result.val ty :=
  result.property

private def stripTerminator (tokens : List String) : List String :=
  if tokens.getLast? == some ";" then tokens.dropLast else tokens

private def parseSignedDecimal (token : String) : Option Int :=
  if token.startsWith "-" then
    (token.drop 1).toString.toNat?.map fun n => -(Int.ofNat n)
  else token.toNat?.map Int.ofNat

private def splitAtToken (separator : String) : List String → Option (List String × List String)
  | [] => none
  | token :: rest =>
    if token == separator then some ([], rest)
    else (splitAtToken separator rest).map fun (lhs, rhs) => (token :: lhs, rhs)

private def parseLiteral : (ty : Ty) → List String → Except String (Expr ty)
  | .bool, tokens => do
    match tokens with
    | ["true"] => return Expr.value ⟨RawValue.bool true, HasType.bool true⟩
    | ["false"] => return Expr.value ⟨RawValue.bool false, HasType.bool false⟩
    | _ => throw "expression is not a boolean literal"
  | .integer kind, tokens => do
    match tokens with
    | [token] =>
      let some number := parseSignedDecimal token | throw "invalid integer literal"
      if fits : kind.Fits number then
        return Expr.value ⟨RawValue.integer kind number, HasType.integer kind number fits⟩
      else throw "integer literal is outside its declared integer range"
    | _ => throw "expression is not an integer literal"
  | .strictFloat kind, tokens => do
    match tokens with
    | ["bits", token] =>
      let some bits := token.toNat? | throw "expected decimal IEEE bit encoding"
      unless bits < 2 ^ kind.format.numBits do
        throw "IEEE bit literal exceeds the selected float width"
      let rawBits : StrictFloat.Bits kind := BitVec.ofNat kind.format.numBits bits
      return Expr.value ⟨RawValue.strictFloat kind rawBits, HasType.strictFloat kind rawBits⟩
    | _ => throw "strict-float literals use 'bits <decimal-encoding>'"
  | _, _ => throw "expression is not a literal of the expected type"

/-- Parse an expression against its expected result type. A variable is only
accepted when its declared recursive type exactly matches that expectation. -/
private def splitOuterCall (tokens : List String) : Option (String × List String) :=
  match tokens with
  | name :: "(" :: tail =>
    match tail.reverse with
    | ")" :: reverseArg => some (name, reverseArg.reverse)
    | _ => none
  | _ => none

private def parseExprFuel (parameters : List TypedParameter) : Nat → (ty : Ty) → List String →
    Except String (Expr ty)
  | 0, _, _ => throw "typed expression exceeds parser budget"
  | fuel + 1, .option element, input => do
    let tokens := stripTerminator input
    if tokens == ["None"] then
      return Expr.none element
    else
      match splitOuterCall tokens with
      | some ("Some", inside) => return Expr.some (← parseExprFuel parameters fuel element inside)
      | _ =>
        match tokens with
        | [name] =>
          match parameters.find? (·.name == name) with
          | some parameter =>
            if parameter.type == .option element then return Expr.variable (.option element) name
            else throw s!"expression '{name}' has the wrong recursive type"
          | none => parseLiteral (.option element) tokens
        | _ => parseLiteral (.option element) tokens
  | fuel + 1, .result success failure, input => do
    let tokens := stripTerminator input
    match splitOuterCall tokens with
    | some ("Ok", inside) => return Expr.ok (← parseExprFuel parameters fuel success inside)
    | some ("Err", inside) => return Expr.error (← parseExprFuel parameters fuel failure inside)
    | _ =>
      match tokens with
      | [name] =>
        match parameters.find? (·.name == name) with
        | some parameter =>
          if parameter.type == .result success failure then return Expr.variable (.result success failure) name
          else throw s!"expression '{name}' has the wrong recursive type"
        | none => parseLiteral (.result success failure) tokens
      | _ => parseLiteral (.result success failure) tokens
  | fuel + 1, .integer kind, input => do
    let tokens := stripTerminator input
    if let some (lhs, rhs) := splitAtToken "+" tokens then
      if lhs.isEmpty || rhs.isEmpty then throw "expected operands around integer addition"
      let leftExpr ← parseExprFuel parameters fuel (.integer kind) lhs
      let rightExpr ← parseExprFuel parameters fuel (.integer kind) rhs
      match leftExpr, rightExpr with
      | Expr.value left, Expr.value right =>
        match left.val, right.val with
        | .integer _ leftNumber, .integer _ rightNumber =>
          let sum := leftNumber + rightNumber
          if fits : kind.Fits sum then
            return Expr.value ⟨RawValue.integer kind sum, HasType.integer kind sum fits⟩
          else throw "integer addition overflows its declared result type"
        | _, _ => throw "integer addition requires integer operands"
      | _, _ => throw "source proof fragment only admits addition of constant integer expressions"
    match tokens with
    | [name] =>
      match parameters.find? (·.name == name) with
      | some parameter =>
        if parameter.type == .integer kind then return Expr.variable (.integer kind) name
        else throw s!"expression '{name}' has the wrong recursive type"
      | none => parseLiteral (.integer kind) tokens
    | ["-", digits] =>
      parseLiteral (.integer kind) ["-" ++ digits]
    | _ => parseLiteral (.integer kind) tokens
  | _fuel + 1, .strictFloat kind, input => do
    let tokens := stripTerminator input
    match tokens with
    | [name] =>
      match parameters.find? (·.name == name) with
      | some parameter =>
        if parameter.type == .strictFloat kind then return Expr.variable (.strictFloat kind) name
        else throw s!"expression '{name}' has the wrong recursive type"
      | none => parseLiteral (.strictFloat kind) tokens
    | _ => parseLiteral (.strictFloat kind) tokens
  | _fuel + 1, .bool, input => do
    let tokens := stripTerminator input
    match tokens with
    | ["!", name] =>
      match parameters.find? (·.name == name) with
      | some parameter =>
        if parameter.type == .bool then return Expr.boolNot (.variable .bool name)
        else throw s!"expression '{name}' has the wrong recursive type"
      | none => throw "unknown boolean operand"
    | [name] =>
      match parameters.find? (·.name == name) with
      | some parameter =>
        if parameter.type == .bool then return Expr.variable .bool name
        else throw s!"expression '{name}' has the wrong recursive type"
      | none => parseLiteral .bool tokens
    | _ => parseLiteral .bool tokens
  | _fuel + 1, ty, input => do
    let tokens := stripTerminator input
    match tokens with
    | [name] =>
      match parameters.find? (·.name == name) with
      | some parameter =>
        if parameter.type == ty then return Expr.variable ty name
        else throw s!"expression '{name}' has the wrong recursive type"
      | none => parseLiteral ty tokens
    | _ => parseLiteral ty tokens

def parseExpr (parameters : List TypedParameter) (ty : Ty) (tokens : List String) :
    Except String (Expr ty) := parseExprFuel parameters (tokens.length + 1) ty tokens

structure AdmittedFunction where
  signature : TypedSignature
  body : Expr signature.result
  law : Expr signature.result
  lawMatchesBody : body = law

private def lawExpression (tokens : List String) : Except String (List String) := do
  let tokens := stripTerminator tokens
  match tokens with
  | "always" :: "result" :: "==" :: expression =>
    if expression.isEmpty then throw "expected expression after result equality"
    return expression
  | _ => throw "typed functions require a law of the form 'always result == expression'"

private def normalizeBody (tokens : List String) : List String :=
  match stripTerminator tokens with
  | "return" :: rest => rest
  | tokens => tokens

/-- Admission elaborates both the executable body and the written law. The
law is accepted only when it parses to the same indexed expression as the
body, which gives a universal semantic equality by the kernel's equality
eliminator. No JSON or parser success value can supply this proof. -/
def admitFunction (signature : TypedSignature) : Except String AdmittedFunction := do
  if signature.result.containsStrictFloat then
    throw "numeric equality over float-containing results is not verified in the typed source fragment"
  let bodyTokens := normalizeBody signature.body
  let lawTokens ← lawExpression signature.laws
  if sourceSame : bodyTokens = lawTokens then
    have parsesSame :
        parseExpr signature.parameters signature.result bodyTokens =
          parseExpr signature.parameters signature.result lawTokens := by
      subst lawTokens
      rfl
    match hBody : parseExpr signature.parameters signature.result bodyTokens with
    | .error message => throw s!"function body: {message}"
    | .ok body =>
      match hLaw : parseExpr signature.parameters signature.result lawTokens with
      | .error message => throw s!"function law: {message}"
      | .ok law => do
        have sameExpr : body = law := by
          have parseEq := parsesSame
          rw [hBody, hLaw] at parseEq
          exact Except.ok.inj parseEq
        return ⟨signature, body, law, sameExpr⟩
  else
    throw s!"law for '{signature.name}' does not describe its executable body"

def AdmittedFunction.run (function : AdmittedFunction) (env : Environment) :
    Option (Value function.signature.result) := function.body.eval env

theorem AdmittedFunction.law_holds (function : AdmittedFunction) (env : Environment)
    (envValid : function.body.EnvironmentValid env) :
    ∃ result, function.run env = some result ∧ function.law.eval env = some result := by
  obtain ⟨result, evaluates⟩ := Expr.eval_total function.body env envValid
  refine ⟨result, ?_, ?_⟩
  · exact evaluates
  · rw [← function.lawMatchesBody]
    exact evaluates

/-- Source-level typed admission consumes declarations, bodies, and written
contracts from the same module. -/
def _root_.Aethel.PointPackage.Source.admitTypedFunctions (source : Source) :
    Except String (List AdmittedFunction) := do
  let declarations ← source.typedDeclarations
  let mut admitted := []
  for declaration in declarations do
    match declaration with
    | .record _ => pure ()
    | .function signature => admitted := admitted ++ [← admitFunction signature]
  return admitted

/-- Package admission runs the same source elaborator at the selected entry.
The JSON envelope only carries source text; all expression and law evidence
is reconstructed here in Lean. -/
def _root_.Aethel.PointPackage.CheckedSnapshot.admitTypedEntry (checked : CheckedSnapshot) :
    Except String (List AdmittedFunction) := do
  let some source := checked.snapshot.find checked.snapshot.entry |
    throw "missing typed proof package entry module"
  Aethel.PointPackage.Source.admitTypedFunctions source

end Aethel.Laws.TypedExpression

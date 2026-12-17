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
  | project {fields : List Ty} (index : Nat) (bound : index < fields.length)
      (record : Expr (.record fields)) : Expr fields[index]
  | optionCase {element result : Ty} (scrutinee : Expr (.option element))
      (noneBranch someBranch : Expr result) : Expr result
  | resultCase {success failure result : Ty} (scrutinee : Expr (.result success failure))
      (okBranch errorBranch : Expr result) : Expr result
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
  | @Expr.project fields index bound record => do
    let value ← record.eval env
    match rawEq : value.val with
    | .record values =>
      have typed : HasType (.record values) (.record fields) := by
        simpa [rawEq] using value.property
      have len : fields.length = values.length := by
        cases typed with
        | record len _ => exact len
      have fieldBound : index < values.length := by omega
      let field := values[index]
      have projected : projectRecord? fields values index = Option.some field := by
        simp [projectRecord?, len, field, List.getElem?_eq_getElem fieldBound]
      return ⟨field, projectRecord?_field_sound typed projected⟩
    | _ => Option.none
  | .optionCase scrutinee noneBranch someBranch => do
    let value ← scrutinee.eval env
    match value.val with
    | .none => noneBranch.eval env
    | .some _ => someBranch.eval env
    | _ => Option.none
  | .resultCase scrutinee okBranch errorBranch => do
    let value ← scrutinee.eval env
    match value.val with
    | .ok _ => okBranch.eval env
    | .error _ => errorBranch.eval env
    | _ => Option.none

/-- Boolean negation is involutive for the typed evaluator, including invalid
environments (where both sides return `none`). Companion Lean proofs can use
this kernel checked semantic rule when admitting a source law. -/
theorem Expr.eval_boolNot_involutive (inner : Expr .bool) (env : Environment) :
    (Expr.boolNot (Expr.boolNot inner)).eval env = inner.eval env := by
  cases h : inner.eval env with
  | none => simp [Expr.eval, h]
  | some value =>
    cases value with
    | mk raw typed =>
      cases raw with
      | bool b => simp [Expr.eval, h]
      | integer kind number => cases typed
      | strictFloat kind bits => cases typed
      | record fields => cases typed
      | none => cases typed
      | some payload => cases typed
      | ok payload => cases typed
      | error payload => cases typed
      | array values => cases typed
      | slice values => cases typed

/-- A validated matching binding gives the exact value returned by variable
evaluation. This explicit result lemma lets downstream correspondence proofs
identify the source value, rather than only knowing evaluation terminates. -/
theorem Expr.eval_variable_of_binding {ty : Ty} (env : Environment) (name : String)
    (binding : Binding)
    (found : env.find? (fun entry : Binding => entry.name == name) = Option.some binding)
    (sameType : (binding.type == ty) = true)
    (checked : validateFuel (ty.depth + 1) ty binding.raw = true) :
    (Expr.variable ty name).eval env =
      Option.some (⟨binding.raw,
        validateFuel_sound (ty.depth + 1) ty binding.raw checked⟩ : Value ty) := by
  simp [Expr.eval, lookup, found, sameType, checked]

def Expr.EnvironmentValid {ty : Ty} : Expr ty → Environment → Prop
  | .variable variableType name, env =>
      ∃ binding, env.find? (·.name == name) = Option.some binding ∧
        (binding.type == variableType) = true ∧
        validateFuel (variableType.depth + 1) variableType binding.raw = true
  | .value _, _ | .none _, _ => True
  | .some inner, env | .ok inner, env | .error inner, env => inner.EnvironmentValid env
  | .boolNot inner, env => inner.EnvironmentValid env
  | .project _ _ inner, env => inner.EnvironmentValid env
  | .optionCase scrutinee noneBranch someBranch, env =>
      scrutinee.EnvironmentValid env ∧ noneBranch.EnvironmentValid env ∧ someBranch.EnvironmentValid env
  | .resultCase scrutinee okBranch errorBranch, env =>
      scrutinee.EnvironmentValid env ∧ okBranch.EnvironmentValid env ∧ errorBranch.EnvironmentValid env

/-- Executable check that every variable occurrence has a matching declared
parameter name and type. -/
def Expr.usesOnlyParameters {ty : Ty} : Expr ty → List TypedParameter → Bool
  | .variable variableType name, parameters => parameters.any fun parameter =>
      parameter.name == name && decide (parameter.type = variableType)
  | .value _, _ | .none _, _ => true
  | .some inner, parameters | .ok inner, parameters | .error inner, parameters =>
      inner.usesOnlyParameters parameters
  | .boolNot inner, parameters => inner.usesOnlyParameters parameters
  | .project _ _ inner, parameters => inner.usesOnlyParameters parameters
  | .optionCase scrutinee noneBranch someBranch, parameters =>
      scrutinee.usesOnlyParameters parameters && noneBranch.usesOnlyParameters parameters &&
        someBranch.usesOnlyParameters parameters
  | .resultCase scrutinee okBranch errorBranch, parameters =>
      scrutinee.usesOnlyParameters parameters && okBranch.usesOnlyParameters parameters &&
        errorBranch.usesOnlyParameters parameters

def TypedParameters.EnvironmentValid (parameters : List TypedParameter) (env : Environment) : Prop :=
  ∀ parameter, parameter ∈ parameters →
    ∃ binding, env.find? (fun entry : Binding => entry.name == parameter.name) = some binding ∧
      (binding.type == parameter.type) = true ∧
      validateFuel (parameter.type.depth + 1) parameter.type binding.raw = true

theorem Expr.EnvironmentValid_of_usesOnlyParameters {ty : Ty} (expr : Expr ty)
    (parameters : List TypedParameter) (env : Environment)
    (referencesValid : expr.usesOnlyParameters parameters = true)
    (environmentValid : TypedParameters.EnvironmentValid parameters env) : expr.EnvironmentValid env := by
  induction expr with
  | «variable» variableType name =>
    simp only [usesOnlyParameters] at referencesValid
    obtain ⟨parameter, member, matched⟩ := List.any_eq_true.mp referencesValid
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at matched
    obtain ⟨nameMatches, typeMatches⟩ := matched
    obtain ⟨binding, found, sameType, checked⟩ := environmentValid parameter member
    cases typeMatches
    exact ⟨binding, by simpa [nameMatches] using found, sameType, checked⟩
  | «value» => simp [EnvironmentValid]
  | none => simp [EnvironmentValid]
  | some inner ih =>
    simp only [usesOnlyParameters] at referencesValid
    exact ih referencesValid
  | ok inner ih =>
    simp only [usesOnlyParameters] at referencesValid
    exact ih referencesValid
  | error inner ih =>
    simp only [usesOnlyParameters] at referencesValid
    exact ih referencesValid
  | boolNot inner ih =>
    simp only [usesOnlyParameters] at referencesValid
    exact ih referencesValid
  | project index bound record ih =>
    simp only [usesOnlyParameters] at referencesValid
    exact ih referencesValid
  | optionCase scrutinee noneBranch someBranch ihScrutinee ihNone ihSome =>
    simp only [usesOnlyParameters, Bool.and_eq_true] at referencesValid
    exact ⟨ihScrutinee referencesValid.1.1,
      ihNone referencesValid.1.2, ihSome referencesValid.2⟩
  | resultCase scrutinee okBranch errorBranch ihScrutinee ihOk ihError =>
    simp only [usesOnlyParameters, Bool.and_eq_true] at referencesValid
    exact ⟨ihScrutinee referencesValid.1.1,
      ihOk referencesValid.1.2, ihError referencesValid.2⟩

private theorem projectExpressionTotal {fields : List Ty} (index : Nat)
    (bound : index < fields.length) (inner : Expr (.record fields)) (env : Environment)
    (_innerValid : inner.EnvironmentValid env)
    (innerTotal : ∃ value, inner.eval env = Option.some value) :
    ∃ value, (Expr.project index bound inner).eval env = Option.some value := by
  obtain ⟨value, evaluates⟩ := innerTotal
  cases value with
  | mk raw typed =>
    cases raw with
    | record values =>
      have typedRec : HasType (.record values) (.record fields) := by simpa using typed
      cases typedRec with
      | record length fieldTyping =>
      have fieldBound : index < values.length := by omega
      let field := values[index]
      have projected : projectRecord? fields values index = Option.some field := by
        simp [projectRecord?, length, field, List.getElem?_eq_getElem fieldBound]
      refine ⟨⟨field, ?_⟩, ?_⟩
      · exact projectRecord?_field_sound (.record length fieldTyping) projected
      · simp [Expr.eval, evaluates, field]
    | bool _ => cases typed
    | integer _ _ => cases typed
    | strictFloat _ _ => cases typed
    | none => cases typed
    | some _ => cases typed
    | ok _ => cases typed
    | error _ => cases typed
    | array _ => cases typed
    | slice _ => cases typed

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
  | project index bound inner ih =>
    exact projectExpressionTotal index bound inner env valid (ih valid)
  | optionCase scrutinee noneBranch someBranch ihScrutinee ihNone ihSome =>
    obtain ⟨value, evaluates⟩ := ihScrutinee valid.1
    cases value with
    | mk raw typed =>
      cases raw with
      | none =>
        obtain ⟨result, branchEval⟩ := ihNone valid.2.1
        exact ⟨result, by simp [Expr.eval, evaluates, branchEval]⟩
      | some payload =>
        obtain ⟨result, branchEval⟩ := ihSome valid.2.2
        exact ⟨result, by simp [Expr.eval, evaluates, branchEval]⟩
      | bool b => cases typed
      | integer kind number => cases typed
      | strictFloat kind bits => cases typed
      | record fields => cases typed
      | ok payload => cases typed
      | error payload => cases typed
      | array values => cases typed
      | slice values => cases typed
  | resultCase scrutinee okBranch errorBranch ihScrutinee ihOk ihError =>
    obtain ⟨value, evaluates⟩ := ihScrutinee valid.1
    cases value with
    | mk raw typed =>
      cases raw with
      | ok payload =>
        obtain ⟨result, branchEval⟩ := ihOk valid.2.1
        exact ⟨result, by simp [Expr.eval, evaluates, branchEval]⟩
      | error payload =>
        obtain ⟨result, branchEval⟩ := ihError valid.2.2
        exact ⟨result, by simp [Expr.eval, evaluates, branchEval]⟩
      | bool b => cases typed
      | integer kind number => cases typed
      | strictFloat kind bits => cases typed
      | record fields => cases typed
      | none => cases typed
      | some payload => cases typed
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

private def splitTopCommaTyped : Nat → Nat → Nat → Nat → List String →
    Option (List String × List String)
  | 0, _, _, _, _ => none
  | _, _, _, _, [] => some ([], [])
  | fuel + 1, parens, brackets, braces, token :: rest =>
    let update := fun p b c =>
      (splitTopCommaTyped fuel p b c rest).map fun (left, right) => (token :: left, right)
    if token == "," && parens == 0 && brackets == 0 && braces == 0 then
      some ([], rest)
    else if token == "(" then update (parens + 1) brackets braces
    else if token == ")" then update (parens - 1) brackets braces
    else if token == "[" then update parens (brackets + 1) braces
    else if token == "]" then update parens (brackets - 1) braces
    else if token == "{" then update parens brackets (braces + 1)
    else if token == "}" then update parens brackets (braces - 1)
    else update parens brackets braces

private def splitCommaListFuel : Nat → List String → List (List String)
  | 0, tokens => [tokens]
  | _fuel + 1, [] => []
  | fuel + 1, tokens =>
    match splitTopCommaTyped (tokens.length + 1) 0 0 0 tokens with
    | none => [tokens]
    | some (left, right) => left :: splitCommaListFuel fuel right

private def splitCommaList (tokens : List String) : List (List String) :=
  splitCommaListFuel (tokens.length + 1) tokens

private def optionPatternHeader : List String → Option (String × List String)
  | "Some" :: "(" :: "_" :: ")" :: "->" :: rest => some ("Some", rest)
  | "None" :: "->" :: rest => some ("None", rest)
  | _ => none

private def resultPatternHeader : List String → Option (String × List String)
  | "Ok" :: "(" :: "_" :: ")" :: "->" :: rest => some ("Ok", rest)
  | "Err" :: "(" :: "_" :: ")" :: "->" :: rest => some ("Err", rest)
  | _ => none

/-- Find the next branch header without treating constructor expressions inside
parentheses, arrays, or nested records as a new arm. -/
private def splitBeforePattern (isHeader : List String → Option (String × List String)) :
    Nat → Nat → Nat → List String → List String × List String
  | _, _, _, [] => ([], [])
  | parens, brackets, braces, tokens@(_ :: rest) =>
    if parens == 0 && brackets == 0 && braces == 0 && (isHeader tokens).isSome then
      ([], tokens)
    else
      let token := tokens.head!
      let (left, right) := splitBeforePattern isHeader
        (if token == "(" then parens + 1 else if token == ")" then parens - 1 else parens)
        (if token == "[" then brackets + 1 else if token == "]" then brackets - 1 else brackets)
        (if token == "{" then braces + 1 else if token == "}" then braces - 1 else braces)
        rest
      (token :: left, right)

private def trimTrailingComma (tokens : List String) : List String :=
  if tokens.getLast? == some "," then tokens.dropLast else tokens

private def parseCaseArmsFuel (isHeader : List String → Option (String × List String)) :
    Nat → List String → Option (List (String × List String))
  | 0, _ => none
  | fuel + 1, tokens => do
    let (pattern, afterHeader) ← isHeader tokens
    let (body, nextHeader) := splitBeforePattern isHeader 0 0 0 afterHeader
    let body := trimTrailingComma body
    if nextHeader.isEmpty then
      some [(pattern, body)]
    else
      let rest ← parseCaseArmsFuel isHeader fuel nextHeader
      some ((pattern, body) :: rest)

/-- The typed source subset accepts only a variable scrutinee and the exact
exhaustive wildcard patterns represented by the existing evaluator nodes. -/
private def parseCaseEnvelope (tokens : List String) : Except String (String × List String) := do
  match tokens with
  | "case" :: name :: "{" :: rest =>
    match rest.reverse with
    | "}" :: revInside => return (name, revInside.reverse)
    | _ => throw "case expression is missing its closing brace"
  | _ => throw "case expressions use 'case name { ... }'"

private def uniqueRecordForFields (records : List TypedRecordDecl) (fields : List Ty) :
    Option TypedRecordDecl :=
  let candidates := records.filter fun declaration =>
    declaration.fields.map Prod.snd == fields
  if candidates.length == 1 then candidates.head? else none

private structure NamedFieldMatch (fields : List (String × Ty)) (wanted : String) where
  index : Nat
  type : Ty
  bound : index < fields.length
  selected : fields[index]?.map (fun item => (item.1, item.2)) = some (wanted, type)

private def findNamedField (wanted : String) :
    (fields : List (String × Ty)) → Option (NamedFieldMatch fields wanted)
  | [] => none
  | (name, type) :: rest =>
    if same : name = wanted then
      some ⟨0, type, by simp, by simp [same]⟩
    else
      match findNamedField wanted rest with
      | none => none
      | some found =>
        some ⟨found.index + 1, found.type, by simp [found.bound], by
          simpa using found.selected⟩

private def parseNamedProjection (records : List TypedRecordDecl)
    (parameters : List TypedParameter) (ty : Ty) (tokens : List String) :
    Except String (Expr ty) := do
  match tokens with
  | [name, ".", field] =>
    match parameters.find? (·.name == name) with
    | some parameter =>
      match parameter.type with
      | .record fields =>
        let some declaration := uniqueRecordForFields records fields |
          throw "named projection requires a unique declared record shape"
        let some selected := findNamedField field declaration.fields |
          throw s!"record has no field named '{field}'"
        if shape : declaration.fields.map Prod.snd = fields then
          have fieldBound : selected.index < fields.length := by
            calc
              selected.index < (declaration.fields.map Prod.snd).length := by simpa using selected.bound
              _ = fields.length := congrArg List.length shape
          have selectedType : fields[selected.index]? = some selected.type := by
            have mapped := congrArg (fun types : List Ty => types[selected.index]?) shape
            have selectedSnd : (declaration.fields.map Prod.snd)[selected.index]? =
                some selected.type := by
              simpa [List.getElem?_map] using congrArg (Option.map Prod.snd) selected.selected
            calc
              fields[selected.index]? = (declaration.fields.map Prod.snd)[selected.index]? := mapped.symm
              _ = some selected.type := selectedSnd
          have fieldType : fields[selected.index] = selected.type := by
            simpa [List.getElem?_eq_getElem fieldBound] using selectedType
          if same : selected.type = ty then
            return (fieldType.trans same) ▸
              Expr.project selected.index fieldBound (Expr.variable (.record fields) name)
          else throw s!"field '{field}' has the wrong type for this expression"
        else throw "named projection requires the declared record shape to match"
      | _ => throw s!"'{name}' is not a record parameter"
    | none => throw s!"unknown record parameter '{name}'"
  | _ => throw "expected named record projection"

private def parseExprFuel (records : List TypedRecordDecl) (parameters : List TypedParameter) :
    Nat → (ty : Ty) → List String →
    Except String (Expr ty)
  | 0, _, _ => throw "typed expression exceeds parser budget"
  | fuel + 1, .option element, input => do
    let tokens := stripTerminator input
    if tokens.head? == some "case" then
      let (name, armsTokens) ← parseCaseEnvelope tokens
      let some parameter := parameters.find? (·.name == name) |
        throw s!"unknown case parameter '{name}'"
      if parameter.type != .option element then
        throw s!"case scrutinee '{name}' does not have the expected Option type"
      let some arms := parseCaseArmsFuel optionPatternHeader (armsTokens.length + 1) armsTokens |
        throw "Option case requires Some(_) and None branches"
      match arms with
      | [("None", noneTokens), ("Some", someTokens)] =>
        let noneBranch ← parseExprFuel records parameters fuel (.option element) noneTokens
        let someBranch ← parseExprFuel records parameters fuel (.option element) someTokens
        return Expr.optionCase (Expr.variable (.option element) name) noneBranch someBranch
      | [("Some", someTokens), ("None", noneTokens)] =>
        let someBranch ← parseExprFuel records parameters fuel (.option element) someTokens
        let noneBranch ← parseExprFuel records parameters fuel (.option element) noneTokens
        return Expr.optionCase (Expr.variable (.option element) name) noneBranch someBranch
      | _ => throw "Option case requires exactly one Some(_) branch and one None branch"
    else if tokens == ["None"] then
      return Expr.none element
    else
      match splitOuterCall tokens with
      | some ("Some", inside) => return Expr.some (← parseExprFuel records parameters fuel element inside)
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
    if tokens.head? == some "case" then
      let (name, armsTokens) ← parseCaseEnvelope tokens
      let some parameter := parameters.find? (·.name == name) |
        throw s!"unknown case parameter '{name}'"
      if parameter.type != .result success failure then
        throw s!"case scrutinee '{name}' does not have the expected Result type"
      let some arms := parseCaseArmsFuel resultPatternHeader (armsTokens.length + 1) armsTokens |
        throw "Result case requires Ok(_) and Err(_) branches"
      match arms with
      | [("Ok", okTokens), ("Err", errTokens)] =>
        let okBranch ← parseExprFuel records parameters fuel (.result success failure) okTokens
        let errBranch ← parseExprFuel records parameters fuel (.result success failure) errTokens
        return Expr.resultCase (Expr.variable (.result success failure) name) okBranch errBranch
      | [("Err", errTokens), ("Ok", okTokens)] =>
        let errBranch ← parseExprFuel records parameters fuel (.result success failure) errTokens
        let okBranch ← parseExprFuel records parameters fuel (.result success failure) okTokens
        return Expr.resultCase (Expr.variable (.result success failure) name) okBranch errBranch
      | _ => throw "Result case requires exactly one Ok(_) branch and one Err(_) branch"
    else
      match splitOuterCall tokens with
      | some ("Ok", inside) => return Expr.ok (← parseExprFuel records parameters fuel success inside)
      | some ("Err", inside) => return Expr.error (← parseExprFuel records parameters fuel failure inside)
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
    if tokens.length == 3 && tokens[1]! == "." then
      return ← parseNamedProjection records parameters (.integer kind) tokens
    else
      if let some (lhs, rhs) := splitAtToken "+" tokens then
        if lhs.isEmpty || rhs.isEmpty then throw "expected operands around integer addition"
        let leftExpr ← parseExprFuel records parameters fuel (.integer kind) lhs
        let rightExpr ← parseExprFuel records parameters fuel (.integer kind) rhs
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
      | ["-", digits] => parseLiteral (.integer kind) ["-" ++ digits]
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
    if tokens.head? == some "case" then
      let (name, armsTokens) ← parseCaseEnvelope tokens
      let some parameter := parameters.find? (·.name == name) |
        throw s!"unknown case parameter '{name}'"
      match parameter.type with
      | .option element =>
        let some arms := parseCaseArmsFuel optionPatternHeader (armsTokens.length + 1) armsTokens |
          throw "Option case requires Some(_) and None branches"
        match arms with
        | [("None", noneTokens), ("Some", someTokens)] =>
          let noneBranch ← parseExprFuel records parameters _fuel .bool noneTokens
          let someBranch ← parseExprFuel records parameters _fuel .bool someTokens
          return Expr.optionCase (Expr.variable (.option element) name) noneBranch someBranch
        | [("Some", someTokens), ("None", noneTokens)] =>
          let someBranch ← parseExprFuel records parameters _fuel .bool someTokens
          let noneBranch ← parseExprFuel records parameters _fuel .bool noneTokens
          return Expr.optionCase (Expr.variable (.option element) name) noneBranch someBranch
        | _ => throw "Option case requires exactly one Some(_) branch and one None branch"
      | .result success failure =>
        let some arms := parseCaseArmsFuel resultPatternHeader (armsTokens.length + 1) armsTokens |
          throw "Result case requires Ok(_) and Err(_) branches"
        match arms with
        | [("Ok", okTokens), ("Err", errTokens)] =>
          let okBranch ← parseExprFuel records parameters _fuel .bool okTokens
          let errBranch ← parseExprFuel records parameters _fuel .bool errTokens
          return Expr.resultCase (Expr.variable (.result success failure) name) okBranch errBranch
        | [("Err", errTokens), ("Ok", okTokens)] =>
          let errBranch ← parseExprFuel records parameters _fuel .bool errTokens
          let okBranch ← parseExprFuel records parameters _fuel .bool okTokens
          return Expr.resultCase (Expr.variable (.result success failure) name) okBranch errBranch
        | _ => throw "Result case requires exactly one Ok(_) branch and one Err(_) branch"
      | _ => throw "case scrutinee must have an Option or Result type"
    else
      match tokens with
      | "!" :: rest =>
        if rest.isEmpty then throw "expected a boolean expression after bang"
        let inner ← parseExprFuel records parameters _fuel .bool rest
        return Expr.boolNot inner
      | [name] =>
        match parameters.find? (·.name == name) with
        | some parameter =>
          if parameter.type == .bool then return Expr.variable .bool name
          else throw s!"expression '{name}' has the wrong recursive type"
        | none => parseLiteral .bool tokens
      | _ => parseLiteral .bool tokens
  | fuel + 1, .record fields, input => do
    let tokens := stripTerminator input
    if let [name] := tokens then
      match parameters.find? (·.name == name) with
      | some parameter =>
        if parameter.type == .record fields then return Expr.variable (.record fields) name
        else throw s!"expression '{name}' has the wrong recursive type"
      | none => pure ()
    let some declaration := uniqueRecordForFields records fields |
      throw "record literal requires a unique declared record shape"
    let assignments := match tokens with
      | "{" :: rest =>
        match rest.reverse with
        | "}" :: revInside => splitCommaList revInside.reverse
        | _ => []
      | _ => []
    unless assignments.length > 0 || tokens == ["{", "}"] do
      throw "record literals use '{ field: value, ... }'"
    let mut parsed : List (String × List String) := []
    for assignment in assignments do
      match assignment with
      | name :: ":" :: valueTokens =>
        unless !valueTokens.isEmpty do throw s!"missing value for record field '{name}'"
        parsed := parsed ++ [(name, valueTokens)]
      | _ => throw "record literal fields use 'name: expression'"
    unless (parsed.map Prod.fst).Nodup do throw "duplicate field in record literal"
    unless parsed.length == declaration.fields.length do throw "record literal has missing or extra fields"
    for (name, _) in parsed do
      unless declaration.fields.any (fun field => field.1 == name) do
        throw s!"unknown field '{name}' in record literal"
    let mut rawFields : List RawValue := []
    for (name, fieldType) in declaration.fields do
      let some valueTokens := (parsed.find? (fun field => field.1 == name)).map Prod.snd |
        throw s!"missing field '{name}' in record literal"
      let fieldExpr ← parseExprFuel records parameters fuel fieldType valueTokens
      let some fieldValue := fieldExpr.eval [] |
        throw "record literal fields in this source proof fragment must be closed expressions"
      rawFields := rawFields ++ [fieldValue.val]
    let raw := RawValue.record rawFields
    if checked : validateFuel ((Ty.record fields).depth + 1) (.record fields) raw = true then
      return Expr.value ⟨raw, validateFuel_sound _ _ _ checked⟩
    else throw "record literal does not match the declared field types"
  | fuel + 1, .array element, input => do
    let tokens := stripTerminator input
    if let [name] := tokens then
      match parameters.find? (·.name == name) with
      | some parameter =>
        if parameter.type == .array element then return Expr.variable (.array element) name
        else throw s!"expression '{name}' has the wrong recursive type"
      | none => pure ()
    let items := match tokens with
      | "[" :: rest =>
        match rest.reverse with
        | "]" :: revInside => splitCommaList revInside.reverse
        | _ => []
      | _ => []
    unless tokens == ["[", "]"] || !items.isEmpty do throw "array literals use '[value, ...]'"
    let mut rawValues : List RawValue := []
    for item in items do
      let elementExpr ← parseExprFuel records parameters fuel element item
      let some elementValue := elementExpr.eval [] |
        throw "array literal elements in this source proof fragment must be closed expressions"
      rawValues := rawValues ++ [elementValue.val]
    let raw := RawValue.array rawValues
    if checked : validateFuel ((Ty.array element).depth + 1) (.array element) raw = true then
      return Expr.value ⟨raw, validateFuel_sound _ _ _ checked⟩
    else throw "array literal contains an element of the wrong type"
  | fuel + 1, ty, input => do
    let tokens := stripTerminator input
    match tokens with
    | [name, ".", field] =>
      match parameters.find? (·.name == name) with
      | some parameter =>
        match parameter.type with
        | .record fields =>
          let some declaration := uniqueRecordForFields records fields |
            throw "named projection requires a unique declared record shape"
          let some selected := findNamedField field declaration.fields |
            throw s!"record has no field named '{field}'"
          if shape : declaration.fields.map Prod.snd = fields then
            have fieldBound : selected.index < fields.length := by
              calc
                selected.index < (declaration.fields.map Prod.snd).length := by simpa using selected.bound
                _ = fields.length := congrArg List.length shape
            have selectedType : fields[selected.index]? = some selected.type := by
              have mapped := congrArg (fun types : List Ty => types[selected.index]?) shape
              have selectedSnd : (declaration.fields.map Prod.snd)[selected.index]? =
                  some selected.type := by
                simpa [List.getElem?_map] using congrArg (Option.map Prod.snd) selected.selected
              calc
                fields[selected.index]? = (declaration.fields.map Prod.snd)[selected.index]? := mapped.symm
                _ = some selected.type := selectedSnd
            have fieldType : fields[selected.index] = selected.type := by
              simpa [List.getElem?_eq_getElem fieldBound] using selectedType
            if same : selected.type = ty then
              return (fieldType.trans same) ▸
                Expr.project selected.index fieldBound (Expr.variable (.record fields) name)
            else throw s!"field '{field}' has the wrong type for this expression"
          else throw "named projection requires the declared record shape to match"
        | _ => throw s!"'{name}' is not a record parameter"
      | none => throw s!"unknown record parameter '{name}'"
    | [name] =>
      match parameters.find? (·.name == name) with
      | some parameter =>
        if parameter.type == ty then return Expr.variable ty name
        else throw s!"expression '{name}' has the wrong recursive type"
      | none => parseLiteral ty tokens
    | _ => parseLiteral ty tokens

def parseExpr (parameters : List TypedParameter) (ty : Ty) (tokens : List String) :
    Except String (Expr ty) := parseExprFuel [] parameters (tokens.length + 1) ty tokens

def _root_.Aethel.PointPackage.TypedSignature.EnvironmentValid
    (signature : TypedSignature) (env : Environment) : Prop :=
  TypedParameters.EnvironmentValid signature.parameters env

structure TypedLawGoal where
  signature : TypedSignature
  body : Expr signature.result
  law : Expr signature.result
  bodyUsesParameters : body.usesOnlyParameters signature.parameters = true
  lawUsesParameters : law.usesOnlyParameters signature.parameters = true

def TypedLawGoal.Proof (goal : TypedLawGoal) : Prop :=
  ∀ env, goal.signature.EnvironmentValid env → goal.body.eval env = goal.law.eval env

structure AdmittedFunction where
  signature : TypedSignature
  body : Expr signature.result
  law : Expr signature.result
  bodyValidFromSignature : ∀ env, signature.EnvironmentValid env → body.EnvironmentValid env
  lawEquivalent : ∀ env, signature.EnvironmentValid env → body.eval env = law.eval env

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

private def canonicalRecordFields (records : List TypedRecordDecl) :
    Nat → Ty → List String → List String
  | 0, _, tokens => tokens
  | fuel + 1, .option element, tokens =>
    match splitOuterCall tokens with
    | some ("Some", inside) => ["Some", "("] ++ canonicalRecordFields records fuel element inside ++ [")"]
    | _ => tokens
  | fuel + 1, .result success failure, tokens =>
    match splitOuterCall tokens with
    | some ("Ok", inside) => ["Ok", "("] ++ canonicalRecordFields records fuel success inside ++ [")"]
    | some ("Err", inside) => ["Err", "("] ++ canonicalRecordFields records fuel failure inside ++ [")"]
    | _ => tokens
  | fuel + 1, .array element, tokens =>
    match tokens with
    | "[" :: rest =>
      match rest.reverse with
      | "]" :: revInside =>
        let items := splitCommaList revInside.reverse
        ["["] ++ List.intercalate [","]
          (items.map (canonicalRecordFields records fuel element)) ++ ["]"]
      | _ => tokens
    | _ => tokens
  | fuel + 1, .record fields, tokens =>
    match tokens with
    | "{" :: rest =>
      match rest.reverse with
      | "}" :: revInside =>
        match uniqueRecordForFields records fields with
        | none => tokens
        | some declaration =>
          let assignments := splitCommaList revInside.reverse
          let parsed := assignments.filterMap fun assignment =>
            match assignment with
            | name :: ":" :: value => some (name, value)
            | _ => none
          let everyAssignmentParsed := parsed.length == assignments.length
          let namesUnique := (parsed.map Prod.fst).Nodup
          let namesDeclared := parsed.all fun field =>
            declaration.fields.any fun declared => declared.1 == field.1
          let exactFieldCount := parsed.length == declaration.fields.length
          if everyAssignmentParsed && namesUnique && namesDeclared && exactFieldCount then
            let ordered := declaration.fields.map fun (name, fieldType) =>
              match (parsed.find? (fun field => field.1 == name)).map Prod.snd with
              | some value => [name, ":"] ++ canonicalRecordFields records fuel fieldType value
              | none => [name, ":"]
            ["{"] ++ List.intercalate [","] ordered ++ ["}"]
          else tokens
      | _ => tokens
    | _ => tokens
  | _, _, tokens => tokens

/-- Elaborate the executable body and written proposition independently. This
preserves a mismatch as a typed goal for a companion proof, instead of
confusing parser success with evidence. -/
def elaborateFunctionWithRecords (records : List TypedRecordDecl)
    (signature : TypedSignature) : Except String TypedLawGoal := do
  if signature.result.containsStrictFloat then
    throw "numeric equality over float-containing results is not verified in the typed source fragment"
  let bodyTokens := canonicalRecordFields records (signature.body.length + 1)
    signature.result (normalizeBody signature.body)
  let rawLawTokens ← lawExpression signature.laws
  let lawTokens := canonicalRecordFields records (rawLawTokens.length + 1)
    signature.result rawLawTokens
  let body ← (parseExprFuel records signature.parameters (bodyTokens.length + 1)
      signature.result bodyTokens).mapError fun error => s!"function body: {error}"
  let law ← (parseExprFuel records signature.parameters (lawTokens.length + 1)
      signature.result lawTokens).mapError fun error => s!"function law: {error}"
  if bodyUsesParameters : body.usesOnlyParameters signature.parameters = true then
    if lawUsesParameters : law.usesOnlyParameters signature.parameters = true then
      return ⟨signature, body, law, bodyUsesParameters, lawUsesParameters⟩
    else throw s!"law for '{signature.name}' references a non-parameter variable"
  else throw s!"body for '{signature.name}' references a non-parameter variable"

def admitTypedLaw (goal : TypedLawGoal) (proof : goal.Proof) : AdmittedFunction :=
  ⟨goal.signature, goal.body, goal.law,
    fun env valid => Expr.EnvironmentValid_of_usesOnlyParameters goal.body
      goal.signature.parameters env goal.bodyUsesParameters valid,
    proof⟩

/-- Automatically admit identical parsed expressions. Other well-typed
differences remain available through `elaborateFunctionWithRecords` for a
companion Lean proof. -/
def admitFunctionWithRecords (records : List TypedRecordDecl)
    (signature : TypedSignature) : Except String AdmittedFunction := do
  if signature.result.containsStrictFloat then
    throw "numeric equality over float-containing results is not verified in the typed source fragment"
  let bodyTokens := canonicalRecordFields records (signature.body.length + 1)
    signature.result (normalizeBody signature.body)
  let rawLawTokens ← lawExpression signature.laws
  let lawTokens := canonicalRecordFields records (rawLawTokens.length + 1)
    signature.result rawLawTokens
  if sourceSame : bodyTokens = lawTokens then
    have parsesSame :
        parseExprFuel records signature.parameters (bodyTokens.length + 1)
            signature.result bodyTokens =
          parseExprFuel records signature.parameters (lawTokens.length + 1)
            signature.result lawTokens := by
      rw [sourceSame]
    match hBody : parseExprFuel records signature.parameters (bodyTokens.length + 1)
        signature.result bodyTokens with
    | .error message => throw s!"function body: {message}"
    | .ok body =>
      match hLaw : parseExprFuel records signature.parameters (lawTokens.length + 1)
          signature.result lawTokens with
      | .error message => throw s!"function law: {message}"
      | .ok law => do
        have sameExpr : body = law := by
          have parseEq := parsesSame
          rw [hBody, hLaw] at parseEq
          exact Except.ok.inj parseEq
        if bodyUsesParameters : body.usesOnlyParameters signature.parameters = true then
          if lawUsesParameters : law.usesOnlyParameters signature.parameters = true then
            let goal : TypedLawGoal := ⟨signature, body, law, bodyUsesParameters, lawUsesParameters⟩
            return admitTypedLaw goal (fun env _ => congrArg (fun expr => expr.eval env) sameExpr)
          else throw s!"law for '{signature.name}' references a non-parameter variable"
        else throw s!"body for '{signature.name}' references a non-parameter variable"
  else
    throw s!"law for '{signature.name}' requires a semantic proof"

def admitFunction (signature : TypedSignature) : Except String AdmittedFunction :=
  admitFunctionWithRecords [] signature

def AdmittedFunction.run (function : AdmittedFunction) (env : Environment) :
    Option (Value function.signature.result) := function.body.eval env

theorem AdmittedFunction.law_holds (function : AdmittedFunction) (env : Environment)
    (signatureValid : function.signature.EnvironmentValid env) :
    ∃ result, function.run env = some result ∧ function.law.eval env = some result := by
  have envValid := function.bodyValidFromSignature env signatureValid
  obtain ⟨result, evaluates⟩ := Expr.eval_total function.body env envValid
  refine ⟨result, ?_, ?_⟩
  · exact evaluates
  · exact (function.lawEquivalent env signatureValid).symm.trans evaluates

/-- Source-level typed admission consumes declarations, bodies, and written
contracts from the same module. -/
def _root_.Aethel.PointPackage.Source.admitTypedFunctions (source : Source) :
    Except String (List AdmittedFunction) := do
  let declarations ← source.typedDeclarations
  let records := declarations.filterMap fun declaration =>
    match declaration with
    | .record record => some record
    | .function _ => none
  let mut admitted := []
  for declaration in declarations do
    match declaration with
    | .record _ => pure ()
    | .function signature => admitted := admitted ++ [← admitFunctionWithRecords records signature]
  return admitted

/-- Enumerate every parsed source law as a typed Lean goal. The goal retains
the function signature and both expression trees so proof generation and
evidence consumption refer to the same declaration. -/
def _root_.Aethel.PointPackage.Source.elaborateTypedLawGoals (source : Source) :
    Except String (List TypedLawGoal) := do
  let declarations ← source.typedDeclarations
  let records := declarations.filterMap fun declaration =>
    match declaration with
    | .record record => some record
    | .function _ => none
  let mut goals := []
  for declaration in declarations do
    match declaration with
    | .record _ => pure ()
    | .function signature => goals := goals ++ [← elaborateFunctionWithRecords records signature]
  return goals

/-- Enumerate only well-typed law goals that the executable admission path
cannot already prove. Filtering uses `admitFunctionWithRecords`, so source
token heuristics cannot silently classify a goal as solved. -/
def _root_.Aethel.PointPackage.Source.unresolvedTypedLawGoals (source : Source) :
    Except String (List TypedLawGoal) := do
  let declarations ← source.typedDeclarations
  let records := declarations.filterMap fun declaration =>
    match declaration with
    | .record record => some record
    | .function _ => none
  let mut goals := []
  for declaration in declarations do
    match declaration with
    | .record _ => pure ()
    | .function signature =>
      match admitFunctionWithRecords records signature with
      | .ok _ => pure ()
      | .error error =>
        if error == s!"law for '{signature.name}' requires a semantic proof" then
          goals := goals ++ [← elaborateFunctionWithRecords records signature]
        else throw error
  return goals

/-- Package admission runs the same source elaborator at the selected entry.
The JSON envelope only carries source text; all expression and law evidence
is reconstructed here in Lean. -/
def _root_.Aethel.PointPackage.CheckedSnapshot.admitTypedEntry (checked : CheckedSnapshot) :
    Except String (List AdmittedFunction) := do
  let some source := checked.snapshot.find checked.snapshot.entry |
    throw "missing typed proof package entry module"
  Aethel.PointPackage.Source.admitTypedFunctions source

end Aethel.Laws.TypedExpression

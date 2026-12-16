import Aethel.Laws.LawEvidence
import Aethel.Laws.PointScalars
import Aethel.Laws.TypedValues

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
  | "u64" => .ok .u64
  | "f32" => .ok .f32
  | "f64" => .ok .f64
  | ty => match IntegerType.parse? ty with
      | some kind => .ok (.integer kind)
      | none => .error s!"unsupported law parameter type '{ty}'"

private def isParameterName (name : String) : Bool :=
  name.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    name.toList.all (fun c => c.isAlphanum || c == '_')

structure RecordType where
  name : String
  fields : List Parameter
  deriving BEq, Repr

def parseParametersWithRecords (records : List RecordType) :
    Nat → List String → Except String (List Parameter)
  | _, [")"] => .ok []
  | fuel + 1, name :: ":" :: ty :: "," :: tail => do
    unless isParameterName name do throw "invalid law parameter name"
    match parseWidth ty with
    | .ok width =>
      return ⟨name, width⟩ :: (← parseParametersWithRecords records fuel tail)
    | .error err =>
      if let some recTy := records.find? (·.name == ty) then
        let flat := recTy.fields.map fun f => ⟨s!"{name}.{f.name}", f.width⟩
        return flat ++ (← parseParametersWithRecords records fuel tail)
      else
        throw err
  | _ + 1, [name, ":", ty, ")"] => do
    unless isParameterName name do throw "invalid law parameter name"
    match parseWidth ty with
    | .ok width => return [⟨name, width⟩]
    | .error err =>
      if let some recTy := records.find? (·.name == ty) then
        return recTy.fields.map fun f => ⟨s!"{name}.{f.name}", f.width⟩
      else
        throw err
  | _, _ => .error "expected typed scalar law parameters"

def parseParameters : Nat → List String → Except String (List Parameter) :=
  parseParametersWithRecords []

private def lookupParameter (params : List Parameter) (name : String) :
    Option (Nat × Width) :=
  (params.zipIdx.find? (fun p => p.1.name == name)).map (fun p => (p.2, p.1.width))

private def normalizeFieldAndOldTokens (params : List Parameter) : List String → List String
  | [] => []
  | "old" :: "(" :: r :: "." :: f :: ")" :: rest =>
    let oldName := s!"__old_{r}.{f}"
    let tok := if (lookupParameter params oldName).isSome then oldName else s!"{r}.{f}"
    tok :: normalizeFieldAndOldTokens params rest
  | "old" :: "(" :: x :: ")" :: rest =>
    let oldName := s!"__old_{x}"
    let tok := if (lookupParameter params oldName).isSome then oldName else x
    tok :: normalizeFieldAndOldTokens params rest
  | r :: "." :: f :: rest =>
    if (lookupParameter params s!"{r}.{f}").isSome then
      s!"{r}.{f}" :: normalizeFieldAndOldTokens params rest
    else
      r :: "." :: normalizeFieldAndOldTokens params (f :: rest)
  | tok :: rest => tok :: normalizeFieldAndOldTokens params rest

/-- The expected width is inferred from parameter references in the comparison.
    Literal-only comparisons default to u32. -/
def comparisonWidth (params : List Parameter) (tokens : List String) : Except String Width := do
  let tokens := normalizeFieldAndOldTokens params tokens
  let widths := tokens.filterMap (fun t => (lookupParameter params t).map Prod.snd)
  let width := widths.headD .u32
  unless widths.all (· == width) do throw "mixed scalar widths in law comparison"
  return width

def signedComparisonExpr (width : Width) (e : LawExpr) : LawExpr :=
  if width.isSigned then
    .wrap width.bits (.add e (.const (2 ^ (width.bits - 1))))
  else e

private def findMatchingParen (fuel : Nat) (depth : Nat) : List String → Option (List String × List String)
  | [] => none
  | "(" :: rest =>
    match fuel with
    | 0 => none
    | f + 1 =>
      (findMatchingParen f (depth + 1) rest).map fun (inside, after) => ("(" :: inside, after)
  | ")" :: rest =>
    if depth == 0 then some ([], rest)
    else match fuel with
      | 0 => none
      | f + 1 =>
        (findMatchingParen f (depth - 1) rest).map fun (inside, after) => (")" :: inside, after)
  | tok :: rest =>
    match fuel with
    | 0 => none
    | f + 1 =>
      (findMatchingParen f depth rest).map fun (inside, after) => (tok :: inside, after)

private def splitTopComma (fuel depth : Nat) : List String → Option (List String × List String)
  | [] => none
  | "(" :: rest =>
    match fuel with
    | 0 => none
    | f + 1 => (splitTopComma f (depth + 1) rest).map fun (l, r) => ("(" :: l, r)
  | ")" :: rest =>
    match fuel with
    | 0 => none
    | f + 1 => (splitTopComma f (depth - 1) rest).map fun (l, r) => (")" :: l, r)
  | "," :: rest =>
    if depth == 0 then some ([], rest)
    else match fuel with
      | 0 => none
      | f + 1 => (splitTopComma f depth rest).map fun (l, r) => ("," :: l, r)
  | tok :: rest =>
    match fuel with
    | 0 => none
    | f + 1 => (splitTopComma f depth rest).map fun (l, r) => (tok :: l, r)

private def parseScalarFuel (params : List Parameter) (width : Width) :
    Nat → List String → Except String (Scalar width)
  | 0, _ => .error "scalar expression exceeds parser budget"
  | fuel + 1, tokens => do
    let parseAtomAndRest : List String → Except String (Scalar width × List String)
      | [] => throw "expected law operand"
      | "(" :: rest => do
        let some (inside, after) := findMatchingParen (rest.length + 1) 0 rest |
          throw "unterminated '(' in scalar expression"
        let inner ← parseScalarFuel params width fuel inside
        return (inner, after)
      | name :: "(" :: rest => do
        unless name == "min" || name == "max" do
          throw s!"unknown scalar function '{name}'"
        let some (inside, after) := findMatchingParen (rest.length + 1) 0 rest |
          throw s!"unterminated '(' in {name}"
        let some (lhsTokens, rhsTokens) := splitTopComma (inside.length + 1) 0 inside |
          throw s!"{name} expects two arguments"
        let lhs ← parseScalarFuel params width fuel lhsTokens
        let rhs ← parseScalarFuel params width fuel rhsTokens
        let val := if name == "min" then Scalar.minVal lhs rhs else Scalar.maxVal lhs rhs
        return (val, after)
      | "-" :: digits :: rest => do
        unless width.isSigned do throw "negative law literal requires a signed integer type"
        let some value := digits.toNat? | throw s!"invalid signed literal '-{digits}'"
        let number : Int := -(Int.ofNat value)
        let .integer kind := width | throw "internal signed width error"
        let some encoded := kind.checkedLiteral number | throw "signed law literal exceeds its scalar width"
        return (.literal (BitVec.ofNat width.bits (kind.toBits encoded).toNat), rest)
      | tok :: rest => do
        if let some (id, actual) := lookupParameter params tok then
          unless actual == width do throw "law operand width mismatch"
          return (.local id, rest)
        if let some value := tok.toNat? then
          unless value < 2 ^ width.bits do throw "law literal exceeds its scalar width"
          return (.literal (BitVec.ofNat width.bits value), rest)
        throw s!"unknown law operand '{tok}'"
    let operatorPrecedence : String → Option Nat
      | "|" => some 6
      | "^" => some 7
      | "&" => some 8
      | "<<" | ">>" => some 9
      | "+" | "-" | "+%" | "-%" | "+|" | "-|" => some 10
      | "*" | "*%" | "*|" | "/" | "%" => some 11
      | _ => none
    let combine (op : String) (lhs rhs : Scalar width) : Except String (Scalar width) := do
      if width.isSigned then throw "signed arithmetic in point laws is not yet supported; use signed comparisons"
      match op with
      | "-|" => pure (.subSat lhs rhs)
      | "-" => pure (.sub lhs rhs)
      | "+" => pure (.add lhs rhs)
      | "+|" => pure (.addSat lhs rhs)
      | "+%" => pure (.addWrap lhs rhs)
      | "-%" => pure (.subWrap lhs rhs)
      | "*" => pure (.mul lhs rhs)
      | "*%" => pure (.mulWrap lhs rhs)
      | "*|" => pure (.mulSat lhs rhs)
      | "/" => pure (.div lhs rhs)
      | "%" => pure (.rem lhs rhs)
      | "&" => pure (.bitAnd lhs rhs)
      | "|" => pure (.bitOr lhs rhs)
      | "^" => pure (.bitXor lhs rhs)
      | "<<" => pure (.shiftLeft lhs rhs)
      | ">>" => pure (.shiftRight lhs rhs)
      | _ => throw s!"unsupported law operator '{op}'"
    let rec parsePrec : Nat → Nat → List String → Except String (Scalar width × List String)
      | 0, _, _ => throw "scalar expression exceeds parser budget"
      | fuel + 1, minPrec, input => do
        let (first, rest) ← parseAtomAndRest input
        let rec parseTail : Nat → Scalar width → List String → Except String (Scalar width × List String)
          | 0, _, _ => throw "scalar expression exceeds parser budget"
          | f + 1, lhs, op :: tail =>
            match operatorPrecedence op with
            | some prec =>
              if prec < minPrec then pure (lhs, op :: tail)
              else do
                let (rhs, rest) ← parsePrec f (prec + 1) tail
                parseTail f (← combine op lhs rhs) rest
            | none => pure (lhs, op :: tail)
          | _, lhs, [] => pure (lhs, [])
        parseTail fuel first rest
    let (result, tail) ← parsePrec (tokens.length + 1) 0 tokens
    if tail.isEmpty then pure result else throw s!"unexpected scalar token '{tail.head!}'"

def parseScalar (params : List Parameter) (width : Width) (tokens : List String) :
    Except String (Scalar width) :=
  let norm := normalizeFieldAndOldTokens params tokens
  parseScalarFuel params width (norm.length + 1) norm

private def comparisonOperator (token : String) : Bool :=
  ["==", "!=", "<", "<=", ">", ">="].contains token

private def splitTopBinary (op : String) (fuel depth : Nat) :
    List String → Option (List String × List String)
  | [] => none
  | "(" :: rest =>
    match fuel with
    | 0 => none
    | f + 1 => (splitTopBinary op f (depth + 1) rest).map fun (l, r) => ("(" :: l, r)
  | ")" :: rest =>
    match fuel with
    | 0 => none
    | f + 1 => (splitTopBinary op f (depth - 1) rest).map fun (l, r) => (")" :: l, r)
  | tok :: rest =>
    if depth == 0 && tok == op then some ([], rest)
    else match fuel with
      | 0 => none
      | f + 1 => (splitTopBinary op f depth rest).map fun (l, r) => (tok :: l, r)

private def splitTopComparison (fuel depth : Nat) :
    List String → Option (List String × String × List String)
  | [] => none
  | "(" :: rest =>
    match fuel with
    | 0 => none
    | f + 1 => (splitTopComparison f (depth + 1) rest).map fun (l, op, r) => ("(" :: l, op, r)
  | ")" :: rest =>
    match fuel with
    | 0 => none
    | f + 1 => (splitTopComparison f (depth - 1) rest).map fun (l, op, r) => (")" :: l, op, r)
  | tok :: rest =>
    if depth == 0 && comparisonOperator tok then some ([], tok, rest)
    else match fuel with
      | 0 => none
      | f + 1 => (splitTopComparison f depth rest).map fun (l, op, r) => (tok :: l, op, r)

private def floatBits (width : Width) (value : LawExpr) : LawExpr :=
  .wrap width.bits value

private def floatMask (width : Width) (mask : Nat) (value : LawExpr) : LawExpr :=
  .bitAnd (floatBits width value) (.const mask)

private def floatHasBits (width : Width) (mask : Nat) (value : LawExpr) : LawProp :=
  .ne (floatMask width mask value) (.const 0)

private def floatIsNaN (width : Width) (value : LawExpr) : LawProp :=
  let (exponentMask, fractionMask) := if width.bits == 32 then
    (0x7f800000, 0x007fffff) else (0x7ff0000000000000, 0x000fffffffffffff)
  .and (.eq (floatMask width exponentMask value) (.const exponentMask))
    (floatHasBits width fractionMask value)

private def floatIsZero (width : Width) (value : LawExpr) : LawProp :=
  let magnitudeMask := if width.bits == 32 then 0x7fffffff else 0x7fffffffffffffff
  .eq (floatMask width magnitudeMask value) (.const 0)

/-- Build IEEE comparisons using only raw-bit integer predicates. This keeps
    NaN unordered and makes the two signed zero encodings compare equal. -/
private def floatComparison (width : Width) (op : String) (lhs rhs : LawExpr) : LawProp := Id.run do
  let signMask := if width.bits == 32 then 0x80000000 else 0x8000000000000000
  let bothZero := .and (floatIsZero width lhs) (floatIsZero width rhs)
  let notNaN := .and (.not (floatIsNaN width lhs)) (.not (floatIsNaN width rhs))
  let rawEq := .eq (floatBits width lhs) (floatBits width rhs)
  let equal := .or rawEq bothZero
  let lessThan := fun (a b : LawExpr) => Id.run do
    let aNeg := floatHasBits width signMask a
    let bNeg := floatHasBits width signMask b
    let zeros := .and (floatIsZero width a) (floatIsZero width b)
    let ordered := .and (.not (floatIsNaN width a)) (.not (floatIsNaN width b))
    return .and ordered <| .and (.not zeros) <|
      .or (.and aNeg (.not bNeg)) <|
        .or (.and (.and aNeg bNeg) (.lt (floatBits width b) (floatBits width a)))
          (.and (.and (.not aNeg) (.not bNeg)) (.lt (floatBits width a) (floatBits width b)))
  let less := lessThan lhs rhs
  match op with
  | "==" => return .and notNaN equal
  | "!=" => return .not (.and notNaN equal)
  | "<" => return less
  | "<=" => return .or (.and notNaN equal) less
  | ">" => return lessThan rhs lhs
  | _ => return .or (.and notNaN equal) (lessThan rhs lhs)

private def parsePredicateFuel (params : List Parameter) :
    Nat → List String → Except String (LawProp × List LawProp)
  | 0, _ => .error "predicate exceeds parser budget"
  | fuel + 1, tokens => do
    if let some (lhsTokens, rhsTokens) := splitTopBinary "||" (tokens.length + 1) 0 tokens then
      let (l, lObls) ← parsePredicateFuel params fuel lhsTokens
      let (r, rObls) ← parsePredicateFuel params fuel rhsTokens
      return (.or l r, lObls ++ rObls)
    if let some (lhsTokens, rhsTokens) := splitTopBinary "&&" (tokens.length + 1) 0 tokens then
      let (l, lObls) ← parsePredicateFuel params fuel lhsTokens
      let (r, rObls) ← parsePredicateFuel params fuel rhsTokens
      return (.and l r, lObls ++ rObls)
    match tokens with
    | ["true"] => return (.tt, [])
    | ["false"] => return (.ff, [])
    | "!" :: rest => do
      let (inner, obls) ← parsePredicateFuel params fuel rest
      return (.not inner, obls)
    | "(" :: rest =>
      if let some (inside, []) := findMatchingParen (rest.length + 1) 0 rest then
        if (splitTopComparison (inside.length + 1) 0 inside).isSome ||
           (splitTopBinary "&&" (inside.length + 1) 0 inside).isSome ||
           (splitTopBinary "||" (inside.length + 1) 0 inside).isSome ||
           inside == ["true"] || inside == ["false"] || inside.head? == some "!" then
          parsePredicateFuel params fuel inside
        else
          throw "expected law comparison"
      else
        let some (left, op, right) := splitTopComparison (tokens.length + 1) 0 tokens |
          throw "expected law comparison"
        let width ← comparisonWidth params tokens
        if width.isFloat && (left.length != 1 || right.length != 1) then
          throw "strict float comparisons currently require local or raw scalar operands"
        let lhs ← parseScalar params width left
        let rhs ← parseScalar params width right
        let proposition := if width.isFloat then
          floatComparison width op lhs.symbolic rhs.symbolic
        else match op with
          | "==" => LawProp.eq (signedComparisonExpr width lhs.symbolic) (signedComparisonExpr width rhs.symbolic)
          | "!=" => .ne (signedComparisonExpr width lhs.symbolic) (signedComparisonExpr width rhs.symbolic)
          | "<" => .lt (signedComparisonExpr width lhs.symbolic) (signedComparisonExpr width rhs.symbolic)
          | "<=" => .le (signedComparisonExpr width lhs.symbolic) (signedComparisonExpr width rhs.symbolic)
          | ">" => .lt (signedComparisonExpr width rhs.symbolic) (signedComparisonExpr width lhs.symbolic)
          | _ => .le (signedComparisonExpr width rhs.symbolic) (signedComparisonExpr width lhs.symbolic)
        return (proposition, lhs.obligations ++ rhs.obligations)
    | _ =>
      let some (left, op, right) := splitTopComparison (tokens.length + 1) 0 tokens |
        throw "expected law comparison"
      let width ← comparisonWidth params tokens
      if width.isFloat && (left.length != 1 || right.length != 1) then
        throw "strict float comparisons currently require local or raw scalar operands"
      let lhs ← parseScalar params width left
      let rhs ← parseScalar params width right
      let proposition := if width.isFloat then
        floatComparison width op lhs.symbolic rhs.symbolic
      else match op with
        | "==" => LawProp.eq (signedComparisonExpr width lhs.symbolic) (signedComparisonExpr width rhs.symbolic)
        | "!=" => .ne (signedComparisonExpr width lhs.symbolic) (signedComparisonExpr width rhs.symbolic)
        | "<" => .lt (signedComparisonExpr width lhs.symbolic) (signedComparisonExpr width rhs.symbolic)
        | "<=" => .le (signedComparisonExpr width lhs.symbolic) (signedComparisonExpr width rhs.symbolic)
        | ">" => .lt (signedComparisonExpr width rhs.symbolic) (signedComparisonExpr width lhs.symbolic)
        | _ => .le (signedComparisonExpr width rhs.symbolic) (signedComparisonExpr width lhs.symbolic)
      return (proposition, lhs.obligations ++ rhs.obligations)

def parsePredicate (params : List Parameter) (tokens : List String) :
    Except String (LawProp × List LawProp) :=
  let norm := normalizeFieldAndOldTokens params tokens
  parsePredicateFuel params (norm.length + 1) norm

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

private def parseRecordFields : Nat → List String → Except String (List Parameter)
  | _, [] => .ok []
  | 0, _ => .error "record field budget exhausted"
  | fuel + 1, "," :: tail => parseRecordFields fuel tail
  | fuel + 1, name :: ":" :: ty :: tail => do
    unless isParameterName name do throw "invalid record field name"
    let width ← parseWidth ty
    return ⟨name, width⟩ :: (← parseRecordFields fuel tail)
  | _, _ => .error "expected record field declaration"

private def collectRecordTypes : Nat → Nat → List String → Except String (List RecordType)
  | _, _, [] => .ok []
  | 0, _, _ => .error "record type scan exceeds parser budget"
  | fuel + 1, 0, "pub" :: "type" :: name :: "{" :: rest => do
    let fieldsTokens := rest.takeWhile (· != "}")
    let "}" :: tail := rest.dropWhile (· != "}") | throw "unterminated record type"
    let fields ← parseRecordFields (fieldsTokens.length + 1) fieldsTokens
    return ⟨name, fields⟩ :: (← collectRecordTypes fuel 0 tail)
  | fuel + 1, 0, "type" :: name :: "{" :: rest => do
    let fieldsTokens := rest.takeWhile (· != "}")
    let "}" :: tail := rest.dropWhile (· != "}") | throw "unterminated record type"
    let fields ← parseRecordFields (fieldsTokens.length + 1) fieldsTokens
    return ⟨name, fields⟩ :: (← collectRecordTypes fuel 0 tail)
  | fuel + 1, depth, "{" :: rest => collectRecordTypes fuel (depth + 1) rest
  | fuel + 1, depth, "}" :: rest => collectRecordTypes fuel (depth - 1) rest
  | fuel + 1, depth, _ :: rest => collectRecordTypes fuel depth rest

def Source.recordTypes (src : Source) : Except String (List RecordType) := do
  let (_, body) ← src.imports
  collectRecordTypes (body.length + 1) 0 body

def CheckedSnapshot.visibleRecordTypes (checked : CheckedSnapshot) (moduleKey : String) :
    Except String (List RecordType) := do
  let some src := checked.snapshot.find moduleKey | throw s!"unknown module '{moduleKey}'"
  let (imps, _) ← src.imports
  let mut acc ← src.recordTypes
  for imp in imps do
    let key := match imp with | .qualified k _ => k | .selective k _ => k
    if let some impSrc := checked.snapshot.find key then
      acc := acc ++ (← impSrc.recordTypes)
  return acc

def LawSource.elaborateWithRecords (records : List RecordType) (source : LawSource) :
    Except String ElaboratedLaw := do
  let "(" :: tail := source.parameters | throw "expected law parameter list"
  let parameters ← parseParametersWithRecords records (tail.length + 1) tail
  unless (parameters.map Parameter.name).Nodup do throw "duplicate law parameter"
  let typeFacts := parameters.zipIdx.map fun (p, id) =>
    LawProp.lt (.var id) (.const (2 ^ p.width.bits))
  let clauses ← elaborateClauses parameters typeFacts (source.clauses.length + 1) [] source.clauses
  if clauses.isEmpty then throw "expected at least one law conclusion"
  return ⟨parameters, clauses⟩

def LawSource.elaborate (source : LawSource) : Except String ElaboratedLaw :=
  source.elaborateWithRecords []

def ElaboratedLaw.check (law : ElaboratedLaw) : Bool :=
  law.clauses.all Declaration.check

theorem ElaboratedLaw.check_sound (law : ElaboratedLaw) (accepted : law.check = true) :
    ∀ clause ∈ law.clauses, clause.Valid :=
  fun clause member => clause.check_sound (List.all_eq_true.mp accepted clause member)

structure CheckedLaw where
  source : LawSource
  law : ElaboratedLaw
  records : List RecordType
  elaborates : source.elaborateWithRecords records = .ok law
  valid : ∀ clause ∈ law.clauses, clause.Valid

def CheckedSnapshot.checkLaw (checked : CheckedSnapshot) (caller : String)
    (qualifier : Option String) (name : String) : Except String CheckedLaw := do
  let source ← checked.resolveLaw caller qualifier name
  let records ← checked.visibleRecordTypes source.moduleKey
  match elaborates : source.elaborateWithRecords records with
  | .error message => throw s!"law '{name}': {message}"
  | .ok law =>
    if let some proof := checkClauses checked.evidence (law.parameters.map (·.width.bits)) law.clauses then
      return ⟨source, law, records, elaborates, proof.down⟩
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
structure LawGoal where
  name : String
  context : List LawProp
  conclusion : LawProp
  deriving DecidableEq, Repr

def LawGoal.Valid (goal : LawGoal) : Prop :=
  ∀ env, (∀ fact ∈ goal.context, fact.Holds env) → goal.conclusion.Holds env

/-- Match a local obligation by exact context and conclusion. The diagnostic
    name is intentionally excluded from proposition identity. -/
def LawGoal.discharge (goal : LawGoal) :
    List { g : LawGoal // g.Valid } → Option (PLift goal.Valid)
  | [] => none
  | ⟨candidate, valid⟩ :: rest =>
    if hContext : candidate.context = goal.context then
      if hConclusion : candidate.conclusion = goal.conclusion then
        some ⟨fun env hFacts => by
          have hCandidateFacts : ∀ fact ∈ candidate.context, fact.Holds env := by
            intro fact hMem
            exact hFacts fact (by simpa [hContext] using hMem)
          have hHolds := valid env hCandidateFacts
          simpa [hConclusion] using hHolds⟩
      else LawGoal.discharge goal rest
    else LawGoal.discharge goal rest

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

def inlineGoals (locals : List Parameter) :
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

/-- Use the checked declaration, including companion proofs, while still
    discharging all substituted premises in the caller's context. -/
def CheckedLaw.applyAt (decl : CheckedLaw) (arguments : List Argument) (facts : List LawProp) :
    Option (CheckedSite facts) := do
  guard (decl.law.parameters.map Parameter.width == arguments.map Argument.width)
  guard (arguments.all (fun arg => arg.expression.check facts))
  let subst := substituteProp (argumentMap arguments)
  if ok : decl.law.clauses.all (fun d => d.premises.all (fun p => provePoint facts (subst p))) then
    return ⟨decl.law.clauses.map (fun d => subst d.conclusion), by
      intro env valid conclusion member
      obtain ⟨clause, hClause, rfl⟩ := List.mem_map.mp member
      apply (substituteProp_holds _ _ _).mpr
      apply decl.valid clause hClause
      intro p hp
      exact (substituteProp_holds _ _ _).mp (provePoint_sound _ _ env
        (List.all_eq_true.mp (List.all_eq_true.mp ok clause hClause) p hp) valid)⟩
  none

def checkNamed (checked : CheckedSnapshot) (caller : String) (qualifier : Option String)
    (name : String) (arguments : List Argument) (incoming : List LawProp) :
    Except String (CheckedSite incoming) := do
  let declaration ← checked.checkLaw caller qualifier name
  if let some site := declaration.applyAt arguments incoming then return site
  else throw s!"unproved premises or invalid arguments for law '{name}'"

private def checksInline (facts : List LawProp) (text : String) : Bool :=
  match checkInline [⟨"hp", .u32⟩, ⟨"dmg", .u32⟩, ⟨"after", .u32⟩]
      facts (proofTokens text) with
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

/-! ### Typed declarations from source

The scalar point-law admission above intentionally keeps its historical
surface.  This independent declaration reader provides a reusable bridge from
actual Aethel source type syntax to `TypedValues.Ty`; unsupported type forms
are errors instead of being flattened or guessed.
-/

open Aethel.Laws.TypedValues

structure TypedRecordDecl where
  name : String
  fields : List (String × Ty)
  deriving BEq, Repr

structure TypedParameter where
  name : String
  type : Ty
  deriving BEq, DecidableEq, Repr

structure TypedSignature where
  name : String
  parameters : List TypedParameter
  result : Ty
  /-- The executable body is retained verbatim after source tokenization. -/
  body : List String := []
  /-- Source law clauses attached to the function, when present. -/
  laws : List String := []
  deriving BEq, DecidableEq, Repr

inductive TypedDeclaration where
  | record (declaration : TypedRecordDecl)
  | function (signature : TypedSignature)
  deriving BEq, Repr

private def typedFloat : String → Option Aethel.StrictFloat.Kind
  | "f32" => some .f32
  | "f64" => some .f64
  | _ => none

/-- Parse one source type and return its unconsumed suffix. Type constructors
    follow Aethel's source spelling, for example `Result(Option(i24), f32)`. -/
def parseTypedType (records : List TypedRecordDecl) : Nat → List String →
    Except String (Ty × List String)
  | 0, _ => .error "source type exceeds parser budget"
  | _fuel + 1, "bool" :: tail => .ok (.bool, tail)
  | fuel + 1, name :: "(" :: tail => do
    if name == "Option" then
      let (element, afterElement) ← parseTypedType records fuel tail
      let ")" :: rest := afterElement | throw "expected ')' after Option element type"
      return (.option element, rest)
    else if name == "Array" then
      let (element, afterElement) ← parseTypedType records fuel tail
      let ")" :: rest := afterElement | throw "expected ')' after Array element type"
      return (.array element, rest)
    else if name == "Slice" then
      let (element, afterElement) ← parseTypedType records fuel tail
      let ")" :: rest := afterElement | throw "expected ')' after Slice element type"
      return (.slice element, rest)
    else if name == "Result" then
      let (okType, afterOk) ← parseTypedType records fuel tail
      let "," :: afterComma := afterOk | throw "expected ',' between Result types"
      let (errorType, afterError) ← parseTypedType records fuel afterComma
      let ")" :: rest := afterError | throw "expected ')' after Result types"
      return (.result okType errorType, rest)
    else
      throw s!"unsupported type constructor '{name}'"
  | fuel + 1, "[" :: tail => do
    -- Mutability is an access contract, not part of the recursive logical value type.
    let tail := if tail.head? == some "mut" then tail.drop 1 else tail
    let (element, afterElement) ← parseTypedType records fuel tail
    let "]" :: rest := afterElement | throw "expected ']' after slice element type"
    return (.slice element, rest)
  | _fuel + 1, name :: tail => do
    if let some kind := IntegerType.parse? name then
      return (.integer kind, tail)
    if let some kind := typedFloat name then
      return (.strictFloat kind, tail)
    if let some declaration := records.find? (·.name == name) then
      return (.record (declaration.fields.map Prod.snd), tail)
    throw s!"unknown or unsupported source type '{name}'"
  | _, [] => .error "expected source type"

private def parseTypedFields (records : List TypedRecordDecl) : Nat → List String →
    Except String (List (String × Ty))
  | _, [] => .ok []
  | 0, _ => .error "record field list exceeds parser budget"
  | fuel + 1, name :: ":" :: typeTokens => do
    unless isParameterName name do throw "invalid record field name"
    let (fieldType, rest) ← parseTypedType records fuel typeTokens
    match rest with
    | "," :: tail => return (name, fieldType) :: (← parseTypedFields records fuel tail)
    | [] => return [(name, fieldType)]
    | _ => throw s!"unexpected tokens after record field '{name}'"
  | _, _ => .error "expected a named record field and type"

private def parseTypedParameters (records : List TypedRecordDecl) : Nat → List String →
    Except String (List TypedParameter)
  | _, [")"] => .ok []
  | 0, _ => .error "function parameter list exceeds parser budget"
  | fuel + 1, name :: ":" :: typeTokens => do
    unless isParameterName name do throw "invalid function parameter name"
    let (parameterType, rest) ← parseTypedType records fuel typeTokens
    match rest with
    | "," :: tail => return ⟨name, parameterType⟩ :: (← parseTypedParameters records fuel tail)
    | ")" :: tail =>
      unless tail.isEmpty do throw "unexpected tokens after function parameters"
      return [⟨name, parameterType⟩]
    | _ => throw s!"expected ',' or ')' after parameter '{name}'"
  | _, _ => .error "expected typed source function parameters"

private def takeTypedBraceBlock : Nat → Nat → List String →
    Option (List String × List String)
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, depth, "{" :: rest =>
    (takeTypedBraceBlock fuel (depth + 1) rest).map fun (inside, tail) => ("{" :: inside, tail)
  | fuel + 1, depth, "}" :: rest =>
    if depth == 0 then some ([], rest)
    else (takeTypedBraceBlock fuel (depth - 1) rest).map fun (inside, tail) => ("}" :: inside, tail)
  | fuel + 1, depth, token :: rest =>
    (takeTypedBraceBlock fuel depth rest).map fun (inside, tail) => (token :: inside, tail)

private def parseTypedDeclarationsAux : Nat → List TypedRecordDecl → List TypedDeclaration →
    List String → Except String (List TypedDeclaration)
  | 0, _, _, _ => .error "source declaration scan exceeds parser budget"
  | _, _, declarations, [] => .ok declarations.reverse
  | fuel + 1, records, declarations, "pub" :: ("fn" :: rest) =>
    parseTypedDeclarationsAux fuel records declarations ("fn" :: rest)
  | fuel + 1, records, declarations, "pub" :: ("type" :: rest) =>
    parseTypedDeclarationsAux fuel records declarations ("type" :: rest)
  | _, _, _, "pub" :: _ => .error "'pub' must directly precede a supported type or function declaration"
  | fuel + 1, records, declarations, "type" :: name :: "{" :: rest => do
    unless isParameterName name do throw "invalid record type name"
    if records.any (·.name == name) then throw s!"duplicate record type '{name}'"
    let fieldsTokens := rest.takeWhile (· != "}")
    let "}" :: tail := rest.dropWhile (· != "}") | throw s!"unterminated record type '{name}'"
    let fields ← parseTypedFields records (fieldsTokens.length + 1) fieldsTokens
    unless (fields.map Prod.fst).Nodup do throw s!"duplicate field in record type '{name}'"
    let declaration : TypedRecordDecl := ⟨name, fields⟩
    parseTypedDeclarationsAux fuel (records ++ [declaration])
      (.record declaration :: declarations) tail
  | fuel + 1, records, declarations, "fn" :: name :: "(" :: rest => do
    unless isParameterName name do throw "invalid function name"
    if declarations.any (fun declaration => match declaration with
      | .function signature => signature.name == name
      | .record _ => false) then
      throw s!"duplicate function declaration '{name}'"
    let some (parameterTokens, afterParams) := findMatchingParen (rest.length + 1) 0 rest |
      throw s!"unterminated parameters for function '{name}'"
    let parameters ← parseTypedParameters records (parameterTokens.length + 1) (parameterTokens ++ [")"])
    unless (parameters.map TypedParameter.name).Nodup do
      throw s!"duplicate parameter in function '{name}'"
    let "->" :: resultTokens := afterParams | throw s!"expected result type for function '{name}'"
    let (resultType, afterResult) ← parseTypedType records (resultTokens.length + 1) resultTokens
    let (laws, beforeBody) ← match afterResult with
      | "law" :: "{" :: lawBody => do
        let some (inside, tail) := takeTypedBraceBlock (lawBody.length + 1) 0 lawBody |
          throw s!"unterminated law block for function '{name}'"
        pure (inside, tail)
      | _ => pure ([], afterResult)
    let "{" :: bodyTokens := beforeBody | throw s!"expected body for function '{name}'"
    let some (body, tail) := takeTypedBraceBlock (bodyTokens.length + 1) 0 bodyTokens |
      throw s!"unterminated body for function '{name}'"
    let signature : TypedSignature := ⟨name, parameters, resultType, body, laws⟩
    parseTypedDeclarationsAux fuel records (.function signature :: declarations) tail
  | _, _, _, "type" :: _ => .error "unsupported or malformed source type declaration"
  | _, _, _, "fn" :: _ => .error "unsupported or malformed source function declaration"
  | _, _, _, token :: _ => .error s!"unsupported top-level typed declaration near '{token}'"

/-- Read record and function type declarations from an actual source module.
    Named record types must be declared before use; recursive/forward record
    references and unsupported generic forms are rejected. -/
def Source.typedDeclarations (src : Source) : Except String (List TypedDeclaration) := do
  let (_, body) ← src.imports
  parseTypedDeclarationsAux (body.length + 1) [] [] body

private def parsesTypedFixture (source : String) : Bool :=
  match (⟨"typed", source⟩ : Source).typedDeclarations with
  | .ok declarations =>
    declarations == [
      .record ⟨"Inner", [("code", .integer (.unsigned ⟨257, by decide, by decide⟩))]⟩,
      .record ⟨"Envelope", [("inner", .record [.integer (.unsigned ⟨257, by decide, by decide⟩)]),
        ("maybe", .option (.result (.strictFloat .f32) (.integer (.signed ⟨129, by decide, by decide⟩))))]⟩,
      .function ⟨"decode", [⟨"input", .result (.option (.record [.integer (.unsigned ⟨257, by decide, by decide⟩)]))
        (.strictFloat .f64)⟩], .option (.result (.record [.integer (.unsigned ⟨257, by decide, by decide⟩)])
        (.strictFloat .f32)), ["input"], []⟩]
  | .error _ => false

#guard parsesTypedFixture "type Inner { code: u257, } type Envelope { inner: Inner, maybe: Option(Result(f32, i129)), } fn decode(input: Result(Option(Inner), f64)) -> Option(Result(Inner, f32)) { input }"

private def parsesCollectionSignatures : Bool :=
  match (⟨"typed", "fn consume(values: Array(Option(u24)), view: [mut Result(u8, f32)]) -> Slice(i129) { view }"⟩ : Source).typedDeclarations with
  | .ok [.function signature] =>
    signature.name == "consume" &&
      signature.parameters == [
        ⟨"values", .array (.option (.integer (.unsigned ⟨24, by decide, by decide⟩)))⟩,
        ⟨"view", .slice (.result (.integer (.unsigned ⟨8, by decide, by decide⟩)) (.strictFloat .f32))⟩] &&
      signature.result == .slice (.integer (.signed ⟨129, by decide, by decide⟩))
  | _ => false

#guard parsesCollectionSignatures

private def rejectsTypedFixture (source : String) : Bool :=
  match (⟨"typed", source⟩ : Source).typedDeclarations with
  | .error _ => true
  | .ok _ => false

#guard rejectsTypedFixture "fn bad(value: Vec(u8)) -> u8 { 0 }"
#guard rejectsTypedFixture "type Missing { field: Later, } type Later { value: u8, }"
#guard rejectsTypedFixture "type Bad { , field: u8, }"
#guard rejectsTypedFixture "struct Bad { field: u8 } fn id(x: u8) -> u8 { x }"
#guard rejectsTypedFixture "pub unsupported_item"

end Aethel.PointPackage

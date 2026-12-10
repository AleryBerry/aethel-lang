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

private structure LocalBinding where
  name : String
  width : Width
  slot : Nat
  entrySlot : Nat
  mutable : Bool
  recordType : Option String := none

private def toParameters (locals : List LocalBinding) (nextSlot : Nat) : List Parameter :=
  (List.range nextSlot).map fun s =>
    match locals.find? (·.slot == s) with
    | some b => ⟨b.name, b.width⟩
    | none => ⟨s!"_tmp_{s}", .u32⟩

private def toParseParameters (locals : List LocalBinding) (nextSlot : Nat) : List Parameter :=
  (List.range nextSlot).map fun s =>
    match locals.find? (·.slot == s) with
    | some b => ⟨b.name, b.width⟩
    | none =>
      match locals.find? (fun b => b.entrySlot == s && b.slot != s) with
      | some b => ⟨s!"__old_{b.name}", b.width⟩
      | none => ⟨s!"_tmp_{s}", .u32⟩

private def rewriteOldForUnmutated (locals : List LocalBinding) : List String → List String
  | [] => []
  | "old" :: "(" :: r :: "." :: f :: ")" :: rest =>
    let name := s!"{r}.{f}"
    match locals.find? (·.name == name) with
    | some b =>
      if b.slot == b.entrySlot then r :: "." :: f :: rewriteOldForUnmutated locals rest
      else "old" :: "(" :: r :: "." :: f :: ")" :: rewriteOldForUnmutated locals rest
    | none => "old" :: "(" :: r :: "." :: f :: ")" :: rewriteOldForUnmutated locals rest
  | "old" :: "(" :: x :: ")" :: rest =>
    match locals.find? (·.name == x) with
    | some b =>
      if b.slot == b.entrySlot then x :: rewriteOldForUnmutated locals rest
      else "old" :: "(" :: x :: ")" :: rewriteOldForUnmutated locals rest
    | none => "old" :: "(" :: x :: ")" :: rewriteOldForUnmutated locals rest
  | tok :: rest => tok :: rewriteOldForUnmutated locals rest

private def groups : Nat → List String → Except String (List (List String))
  | _, [] => .ok []
  | 0, _ => .error "argument budget exhausted"
  | fuel + 1, tokens => do
    let arg := tokens.takeWhile (· != ",")
    let rest := tokens.dropWhile (· != ",")
    if arg.isEmpty then throw "expected law argument"
    return arg :: (← groups fuel (rest.drop 1))

private def splitRecordComma (fuel depth : Nat) : List String → Option (List String × List String)
  | [] => none
  | "(" :: rest =>
    match fuel with | 0 => none | f + 1 => (splitRecordComma f (depth + 1) rest).map fun (l, r) => ("(" :: l, r)
  | ")" :: rest =>
    match fuel with | 0 => none | f + 1 => (splitRecordComma f (depth - 1) rest).map fun (l, r) => (")" :: l, r)
  | "," :: rest =>
    if depth == 0 then some ([], rest)
    else match fuel with | 0 => none | f + 1 => (splitRecordComma f depth rest).map fun (l, r) => ("," :: l, r)
  | tok :: rest =>
    match fuel with | 0 => none | f + 1 => (splitRecordComma f depth rest).map fun (l, r) => (tok :: l, r)

private def parseRecordInitFields (recName : String) :
    Nat → List String → Except String (List (String × List String))
  | _, [] => .ok []
  | 0, _ => .error "record initializer budget exhausted"
  | fuel + 1, "," :: tail => parseRecordInitFields recName fuel tail
  | fuel + 1, fname :: ":" :: tail => do
    match splitRecordComma (tail.length + 1) 0 tail with
    | none => return [(fname, tail)]
    | some (valTokens, rest) =>
      return (fname, valTokens) :: (← parseRecordInitFields recName fuel rest)
  | _, _ => .error s!"expected field initializer in {recName}"

private def expandRecordApplyArgs (locals : List LocalBinding) (records : List RecordType)
    (tokens : List String) : List String :=
  match tokens with
  | [] => []
  | tok :: rest =>
    match locals.find? (fun b => b.name.startsWith s!"{tok}." && b.recordType.isSome) with
    | some b =>
      let recName := b.recordType.getD ""
      match records.find? (·.name == recName) with
      | some recTy =>
        let expanded := (recTy.fields.map fun f => [tok, ".", f.name]).intersperse [","]
        expanded.flatten ++ expandRecordApplyArgs locals records rest
      | none => tok :: expandRecordApplyArgs locals records rest
    | none => tok :: expandRecordApplyArgs locals records rest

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

private def splitCallArgs : Nat → Nat → List String → Option (List (List String) × List String)
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, depth, "(" :: rest =>
    (splitCallArgs fuel (depth + 1) rest).map fun (args, tail) =>
      match args with
      | [] => ([["("]], tail)
      | head :: restArgs => (("(" :: head) :: restArgs, tail)
  | fuel + 1, depth, ")" :: rest =>
    if depth == 0 then some ([], rest)
    else
      (splitCallArgs fuel (depth - 1) rest).map fun (args, tail) =>
        match args with
        | [] => ([[")"]], tail)
        | head :: restArgs => ((")" :: head) :: restArgs, tail)
  | fuel + 1, depth, "," :: rest =>
    if depth == 0 then
      (splitCallArgs fuel 0 rest).map fun (args, tail) => ([] :: args, tail)
    else
      (splitCallArgs fuel depth rest).map fun (args, tail) =>
        match args with
        | [] => ([[","]], tail)
        | head :: restArgs => (("," :: head) :: restArgs, tail)
  | fuel + 1, depth, tok :: rest =>
    (splitCallArgs fuel depth rest).map fun (args, tail) =>
      match args with
      | [] => ([[tok]], tail)
      | head :: restArgs => ((tok :: head) :: restArgs, tail)

private def isHelperCall (helpers : List Helper) : List String → Bool
  | name :: "(" :: _ => helpers.any (·.name == name)
  | _ => false

private def operand (helpers : List Helper) (locals : List Parameter) (width : Width)
    (tokens : List String) : Except String (Scalar width) := do
  match tokens with
  | name :: "(" :: tail =>
    if let some helper := helpers.find? (·.name == name) then
      let some (argvRaw, []) := splitCallArgs (tail.length + 1) 0 tail |
        throw "unterminated helper call"
      let argv := if argvRaw == [[]] then [] else argvRaw
      unless argv.length == helper.arity do throw "helper argument count mismatch"
      if h : helper.width = width then
        let args ← argv.mapM fun arg => do
          unless arg.length == 1 do throw "helper arguments must be scalar locals or literals"
          parseScalar locals width arg
        let body : Scalar width := h ▸ helper.body
        return body.instantiate (fun id => args[id]?.getD (.literal 0))
      else throw "helper result width mismatch"
    else
      parseScalar locals width tokens
  | _ => parseScalar locals width tokens

private structure VerifiedSig where
  name : String
  paramWidths : List Width
  resultWidth : Width
  measure : Option LawExpr := none

private partial def operandLifted (helpers : List Helper) (sigs : List VerifiedSig) (selfArity : Nat)
    (locals : List Parameter) (width : Width) (nextSlot : Nat) (tokens : List String) :
    Except String (Scalar width × Nat × (Flow → Flow)) := do
  match tokens with
  | name :: "(" :: tail =>
    if let some sig := sigs.find? (·.name == name) then
      if let some (argvRaw, []) := splitCallArgs (tail.length + 1) 0 tail then
        let argv := if argvRaw == [[]] then [] else argvRaw
        unless argv.length == sig.paramWidths.length do throw s!"argument count mismatch in call to '{name}'"
        unless sig.resultWidth == width do throw s!"result width mismatch in call to '{name}'"
        let mut curSlot := nextSlot
        let mut argExprs : List LawExpr := []
        let mut prefixFn : Flow → Flow := id
        for (argToks, pWidth) in argv.zip sig.paramWidths do
          let (argVal, slotAfter, argPref) ← operandLifted helpers sigs selfArity locals pWidth curSlot argToks
          curSlot := slotAfter
          argExprs := argExprs ++ [argVal.symbolic]
          prefixFn := fun rest => prefixFn (argPref (withObligations argVal.obligations rest))
        let callSlot := curSlot
        let decObls := match sig.measure with
          | some m => [.lt (substituteCallExpr argExprs m) (.var (selfArity + 1))]
          | none => []
        let callPrefix : Flow → Flow := fun rest =>
          prefixFn (withObligations decObls (.callBind callSlot name argExprs rest))
        return (.local callSlot, curSlot + 1, callPrefix)
  | _ => pure ()
  let val ← operand helpers locals width tokens
  return (val, nextSlot, id)

private def inferredWidth (helpers : List Helper) (sigs : List VerifiedSig) (locals : List Parameter)
    (expression : List String) : Except String Width :=
  match expression with
  | name :: "(" :: _ =>
    match helpers.find? (·.name == name) with
    | some helper => .ok helper.width
    | none =>
      match sigs.find? (·.name == name) with
      | some sig => .ok sig.resultWidth
      | none => comparisonWidth locals expression
  | _ => comparisonWidth locals expression

private def findBraceBlock (fuel : Nat) (depth : Nat) :
    List String → Option (List String × List String)
  | [] => none
  | "{" :: rest =>
    match fuel with
    | 0 => none
    | f + 1 => (findBraceBlock f (depth + 1) rest).map fun (b, t) => ("{" :: b, t)
  | "}" :: rest =>
    if depth == 0 then some ([], rest)
    else match fuel with
      | 0 => none
      | f + 1 => (findBraceBlock f (depth - 1) rest).map fun (b, t) => ("}" :: b, t)
  | tok :: rest =>
    match fuel with
    | 0 => none
    | f + 1 => (findBraceBlock f depth rest).map fun (b, t) => (tok :: b, t)

private def splitFunctions : Nat → List Helper → List String → Except String (List Helper × List String)
  | 0, _, _ => .error "proof function count exceeds parser budget"
  | fuel + 1, helpers, "pub" :: "type" :: _ :: "{" :: rest => do
    let some (_, tail) := findBraceBlock (rest.length + 1) 0 rest | throw "unterminated record type"
    splitFunctions fuel helpers tail
  | fuel + 1, helpers, "type" :: _ :: "{" :: rest => do
    let some (_, tail) := findBraceBlock (rest.length + 1) 0 rest | throw "unterminated record type"
    splitFunctions fuel helpers tail
  | fuel + 1, helpers, "pub" :: "law" :: _ :: rest => do
    let "{" :: body := rest.dropWhile (· != "{") | throw "expected law clause block"
    let some (_, tail) := findBraceBlock (body.length + 1) 0 body | throw "unterminated law block"
    splitFunctions fuel helpers tail
  | fuel + 1, helpers, "law" :: _ :: rest => do
    let "{" :: body := rest.dropWhile (· != "{") | throw "expected law clause block"
    let some (_, tail) := findBraceBlock (body.length + 1) 0 body | throw "unterminated law block"
    splitFunctions fuel helpers tail
  | fuel + 1, helpers, tokens@("fn" :: name :: "(" :: rest) => do
    let parameters := rest.takeWhile (· != ")")
    let ")" :: "->" :: ty :: "{" :: body := rest.dropWhile (· != ")") |
      throw "expected scalar function result and body"
    let some (content, tail) := findBraceBlock (body.length + 1) 0 body |
      throw "unterminated function body"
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

private def Flow.hasCont : Flow → Bool
  | .ret _ | .unreachable _ => false
  | .cont => true
  | .bind _ _ next | .callBind _ _ _ next | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next =>
    next.hasCont
  | .branch _ yes no => yes.hasCont || no.hasCont
  | .ifJoin _ yes no next => (yes.hasCont || no.hasCont) && next.hasCont
  | .whileLoop _ _ _ _ _ _ next | .forRange _ _ _ _ _ _ _ next => next.hasCont

private def Flow.appendCont (flow suffix : Flow) : Flow :=
  match flow with
  | .cont => suffix
  | .ret v => .ret v
  | .unreachable l => .unreachable l
  | .bind id v next => .bind id v (next.appendCont suffix)
  | .callBind id callee args next => .callBind id callee args (next.appendCont suffix)
  | .branch g y n => .branch g (y.appendCont suffix) (n.appendCont suffix)
  | .ifJoin g y n next => .ifJoin g y n (next.appendCont suffix)
  | .whileLoop g m inv meas b upds next => .whileLoop g m inv meas b upds (next.appendCont suffix)
  | .forRange idx lo hi m inv b upds next => .forRange idx lo hi m inv b upds (next.appendCont suffix)
  | .obligations gs next => .obligations gs (next.appendCont suffix)
  | .assertion ls cs next => .assertion ls cs (next.appendCont suffix)
  | .application c q n a next => .application c q n a (next.appendCont suffix)

private def mergeMutables (base yesLocals noLocals : List LocalBinding) (nextSlot : Nat)
    (yesFlow noFlow : Flow) : (Flow × Flow × List LocalBinding × Nat) :=
  base.foldl (fun (yf, nf, accLocals, slot) b =>
    if !b.mutable then (yf, nf, accLocals ++ [b], slot)
    else
      let ySlot := (yesLocals.find? (·.name == b.name)).map (·.slot) |>.getD b.slot
      let nSlot := (noLocals.find? (·.name == b.name)).map (·.slot) |>.getD b.slot
      if ySlot == b.slot && nSlot == b.slot then
        (yf, nf, accLocals ++ [b], slot)
      else
        let yf' := yf.appendCont (.bind slot (.var ySlot) .cont)
        let nf' := nf.appendCont (.bind slot (.var nSlot) .cont)
        (yf', nf', accLocals ++ [{ b with slot := slot }], slot + 1)
  ) (yesFlow, noFlow, [], nextSlot)

private def updateSlot (locals : List LocalBinding) (name : String) (newSlot : Nat) :
    List LocalBinding :=
  locals.map fun b => if b.name == name then { b with slot := newSlot } else b

private def splitTopSemi (fuel depth : Nat) : List String → Option (List String × List String)
  | [] => none
  | "{" :: rest =>
    match fuel with | 0 => none | f + 1 => (splitTopSemi f (depth + 1) rest).map fun (l, r) => ("{" :: l, r)
  | "}" :: rest =>
    match fuel with | 0 => none | f + 1 => (splitTopSemi f (depth - 1) rest).map fun (l, r) => ("}" :: l, r)
  | ";" :: rest =>
    if depth == 0 then some ([], rest)
    else match fuel with | 0 => none | f + 1 => (splitTopSemi f depth rest).map fun (l, r) => (";" :: l, r)
  | tok :: rest =>
    match fuel with | 0 => none | f + 1 => (splitTopSemi f depth rest).map fun (l, r) => (tok :: l, r)

private partial def parseLoopClauses (params : List Parameter) : List String → Except String (List LawProp)
  | [] => .ok []
  | ";" :: rest => parseLoopClauses params rest
  | tokens => do
    let some (clause, rest) := splitTopSemi (tokens.length + 1) 0 tokens |
      let clause := if tokens.head? == some "always" then tokens.drop 1 else tokens
      let (p, _) ← parsePredicate params clause
      return [p]
    let clause := if clause.head? == some "always" then clause.drop 1 else clause
    let (p, _) ← parsePredicate params clause
    let tail ← parseLoopClauses params rest
    return p :: tail

private def collectLoopUpdates (preLocals postLocals : List LocalBinding) : List (Nat × LawExpr) :=
  preLocals.filterMap fun b =>
    if !b.mutable then none
    else
      let postSlot := (postLocals.find? (·.name == b.name)).map (·.slot) |>.getD b.slot
      if postSlot == b.slot then none else some (b.slot, .var postSlot)

mutual
  private partial def parseIf (package : CheckedSnapshot) (caller : String) (result : Width)
      (records : List RecordType) (helpers : List Helper) (sigs : List VerifiedSig) (selfArity : Nat)
      (fuel : Nat) (locals : List LocalBinding) (nextSlot : Nat)
      (rest : List String) : Except String (Flow × List LocalBinding × Nat × List String) := do
    let condTokens := rest.takeWhile (· != "{")
    let "{" :: afterOpen := rest.dropWhile (· != "{") | throw "expected '{' after if condition"
    let some (yesTokens, afterYes) := findBraceBlock (afterOpen.length + 1) 0 afterOpen |
      throw "unterminated if branch"
    let parseParams := toParseParameters locals nextSlot
    let (guard, condObls) ← parsePredicate parseParams condTokens
    let (yesFlow, yesLocals, slot1) ← parseBlock package caller result records helpers sigs selfArity fuel locals nextSlot yesTokens
    match afterYes with
    | "else" :: "if" :: elseIfRest =>
      let (noFlow, noLocals, slot2, tail) ←
        parseIf package caller result records helpers sigs selfArity fuel locals slot1 elseIfRest
      finishIf guard condObls locals yesFlow yesLocals noFlow noLocals slot2 tail
    | "else" :: "{" :: elseOpen =>
      let some (noTokens, afterNo) := findBraceBlock (elseOpen.length + 1) 0 elseOpen |
        throw "unterminated else branch"
      let (noFlow, noLocals, slot2) ← parseBlock package caller result records helpers sigs selfArity fuel locals slot1 noTokens
      finishIf guard condObls locals yesFlow yesLocals noFlow noLocals slot2 afterNo
    | _ =>
      let tail := if afterYes.head? == some ";" then afterYes.drop 1 else afterYes
      if tail.isEmpty then throw "if expression at return position requires an else branch"
      finishIf guard condObls locals yesFlow yesLocals .cont locals slot1 afterYes

  private partial def finishIf (guard : LawProp) (condObls : List LawProp) (baseLocals : List LocalBinding)
      (yesFlow : Flow) (yesLocals : List LocalBinding)
      (noFlow : Flow) (noLocals : List LocalBinding) (nextSlot : Nat)
      (after : List String) : Except String (Flow × List LocalBinding × Nat × List String) := do
    let tail := if after.head? == some ";" then after.drop 1 else after
    if tail.isEmpty then
      return (withObligations condObls (.branch guard yesFlow noFlow), baseLocals, nextSlot, [])
    else
      match yesFlow.hasCont, noFlow.hasCont with
      | true, true =>
        let (yf, nf, mergedLocals, slotAfter) :=
          mergeMutables baseLocals yesLocals noLocals nextSlot yesFlow noFlow
        return (withObligations condObls (.ifJoin guard yf nf .cont), mergedLocals, slotAfter, tail)
      | true, false =>
        return (withObligations condObls (.ifJoin guard yesFlow noFlow .cont), yesLocals, nextSlot, tail)
      | false, true =>
        return (withObligations condObls (.ifJoin guard yesFlow noFlow .cont), noLocals, nextSlot, tail)
      | false, false =>
        return (withObligations condObls (.branch guard yesFlow noFlow), baseLocals, nextSlot, [])

  private partial def parseBlock (package : CheckedSnapshot) (caller : String) (result : Width)
      (records : List RecordType) (helpers : List Helper) (sigs : List VerifiedSig) (selfArity : Nat) :
      Nat → List LocalBinding → Nat → List String →
      Except String (Flow × List LocalBinding × Nat)
    | 0, _, _, _ => .error "proof function parser budget exhausted"
    | _, locals, nextSlot, [] => .ok (.cont, locals, nextSlot)
    | fuel + 1, locals, nextSlot, ";" :: tail =>
      parseBlock package caller result records helpers sigs selfArity fuel locals nextSlot tail
    | _ + 1, locals, nextSlot, "unreachable" :: rest => do
      let tail := if rest.head? == some ";" then rest.drop 1 else rest
      unless tail.isEmpty do throw "statements after unreachable are unsupported"
      return (.unreachable (toParseParameters locals nextSlot), locals, nextSlot)
    | fuel + 1, locals, nextSlot, "while" :: rest => do
      let condTokens := rest.takeWhile (fun t => t != "invariant" && t != "decreases" && t != "{")
      let mut afterCond := rest.dropWhile (fun t => t != "invariant" && t != "decreases" && t != "{")
      let preParams := toParseParameters locals nextSlot
      let (guard, condObls) ← parsePredicate preParams condTokens
      let mut invariants : List LawProp := []
      let mut measureOpt : Option LawExpr := none
      while afterCond.head? == some "invariant" || afterCond.head? == some "decreases" do
        match afterCond with
        | "invariant" :: "{" :: invRest =>
          let some (invBody, afterInv) := findBraceBlock (invRest.length + 1) 0 invRest |
            throw "unterminated while invariant block"
          invariants ← parseLoopClauses preParams invBody
          afterCond := afterInv
        | "decreases" :: decRest =>
          let decTokens := decRest.takeWhile (fun t => t != "invariant" && t != "{")
          let decWidth := (preParams.find? (fun p => decTokens.contains p.name)).map (·.width) |>.getD .u32
          let decOp ← operand helpers preParams decWidth decTokens
          measureOpt := some decOp.symbolic
          afterCond := decRest.dropWhile (fun t => t != "invariant" && t != "{")
        | _ => throw "expected invariant or decreases clause in while loop"
      let some measure := measureOpt | throw "while loop requires a decreases measure"
      let "{" :: afterOpen := afterCond | throw "expected '{' after while header"
      let some (bodyTokens, tail) := findBraceBlock (afterOpen.length + 1) 0 afterOpen |
        throw "unterminated while loop body"
      let (bodyFlow, bodyLocals, slotAfterBody) ←
        parseBlock package caller result records helpers sigs selfArity fuel locals nextSlot bodyTokens
      let updates := collectLoopUpdates locals bodyLocals
      let modified := (updates.map Prod.fst ++ bodyFlow.assignedVars).eraseDups
      let (nextFlow, finalLocals, finalSlot) ←
        parseBlock package caller result records helpers sigs selfArity fuel locals slotAfterBody tail
      return (withObligations condObls (.whileLoop guard modified invariants measure bodyFlow updates nextFlow), finalLocals, finalSlot)
    | fuel + 1, locals, nextSlot, "for" :: idxName :: "in" :: rest => do
      let rangeTokens := rest.takeWhile (fun t => t != "invariant" && t != "{")
      let mut afterRange := rest.dropWhile (fun t => t != "invariant" && t != "{")
      let loTokens := rangeTokens.takeWhile (· != "..")
      let ".." :: hiTokens := rangeTokens.dropWhile (· != "..") | throw "expected '..' in for range"
      let preParams := toParseParameters locals nextSlot
      let rangeWidth := (preParams.find? (fun p => loTokens.contains p.name || hiTokens.contains p.name)).map (·.width) |>.getD .u32
      let loOp ← operand helpers preParams rangeWidth loTokens
      let hiOp ← operand helpers preParams rangeWidth hiTokens
      let idxSlot := nextSlot
      let idxLocal : LocalBinding := { name := idxName, width := rangeWidth, slot := idxSlot, entrySlot := idxSlot, mutable := false }
      let bodyLocalsIn := locals ++ [idxLocal]
      let bodyParams := toParseParameters bodyLocalsIn (nextSlot + 1)
      let mut invariants : List LawProp := []
      if afterRange.head? == some "invariant" then
        let "invariant" :: "{" :: invRest := afterRange | throw "expected '{' after invariant"
        let some (invBody, afterInv) := findBraceBlock (invRest.length + 1) 0 invRest |
          throw "unterminated for invariant block"
        invariants ← parseLoopClauses bodyParams invBody
        afterRange := afterInv
      let "{" :: afterOpen := afterRange | throw "expected '{' after for header"
      let some (bodyTokens, tail) := findBraceBlock (afterOpen.length + 1) 0 afterOpen |
        throw "unterminated for loop body"
      let (bodyFlow, bodyLocalsOut, slotAfterBody) ←
        parseBlock package caller result records helpers sigs selfArity fuel bodyLocalsIn (nextSlot + 1) bodyTokens
      let updates := collectLoopUpdates locals bodyLocalsOut
      let modified := (updates.map Prod.fst ++ bodyFlow.assignedVars).eraseDups
      let (nextFlow, finalLocals, finalSlot) ←
        parseBlock package caller result records helpers sigs selfArity fuel locals slotAfterBody tail
      return (withObligations (loOp.obligations ++ hiOp.obligations)
        (.forRange idxSlot loOp.symbolic hiOp.symbolic modified invariants bodyFlow updates nextFlow), finalLocals, finalSlot)
    | fuel + 1, locals, nextSlot, "let" :: rest => do
      let (mutable, name, afterName) := match rest with
        | "mut" :: n :: r => (true, n, r)
        | n :: r => (false, n, r)
        | [] => (false, "", [])
      if name.isEmpty then throw "expected local name"
      if locals.any (·.name == name) then throw "duplicate scalar local"
      let (annotation, initializer) ← initializerStart afterName
      let some (expression, tail) := splitTopSemi (initializer.length + 1) 0 initializer |
        throw "expected ';' after scalar let"
      match annotation, expression with
      | none, recName :: "{" :: recRest =>
        let some recTy := records.find? (·.name == recName) |
          throw s!"unknown record type '{recName}'"
        let some (recBody, []) := findBraceBlock (recRest.length + 1) 0 recRest |
          throw "unterminated record literal"
        let fieldInits ← parseRecordInitFields recName (recBody.length + 1) recBody
        let mut curLocals := locals
        let mut curSlot := nextSlot
        let mut prefixSteps : List (Nat × LawExpr × List LawProp) := []
        for field in recTy.fields do
          let some (_, fExprTokens) := fieldInits.find? (·.1 == field.name) |
            throw s!"missing field '{field.name}' in '{recName}'"
          let params := toParseParameters curLocals curSlot
          let value ← operand helpers params field.width fExprTokens
          let fName := s!"{name}.{field.name}"
          curLocals := curLocals ++ [⟨fName, field.width, curSlot, curSlot, mutable, some recName⟩]
          prefixSteps := prefixSteps ++ [(curSlot, value.symbolic, value.obligations)]
          curSlot := curSlot + 1
        let (restFlow, finalLocals, finalSlot) ←
          parseBlock package caller result records helpers sigs selfArity fuel curLocals curSlot tail
        let flow := prefixSteps.foldr (fun (s, sym, obls) acc => withObligations obls (.bind s sym acc)) restFlow
        return (flow, finalLocals, finalSlot)
      | _, _ =>
        let params := toParseParameters locals nextSlot
        let width ← match annotation with
          | some width => pure width
          | none => inferredWidth helpers sigs params expression
        let (value, slotAfterCall, prefixFn) ← operandLifted helpers sigs selfArity params width nextSlot expression
        let slot := slotAfterCall
        let nextLocals := locals ++ [⟨name, width, slot, slot, mutable, none⟩]
        let (restFlow, finalLocals, finalSlot) ←
          parseBlock package caller result records helpers sigs selfArity fuel nextLocals (slotAfterCall + 1) tail
        return (prefixFn (withObligations value.obligations (.bind slot value.symbolic restFlow)), finalLocals, finalSlot)
    | fuel + 1, locals, nextSlot, "assert" :: "{" :: rest => do
      let some (clauses, tail) := findBraceBlock (rest.length + 1) 0 rest |
        throw "unterminated assertion"
      let (restFlow, finalLocals, finalSlot) ←
        parseBlock package caller result records helpers sigs selfArity fuel locals nextSlot tail
      return (.assertion (toParseParameters locals nextSlot) clauses restFlow, finalLocals, finalSlot)
    | fuel + 1, locals, nextSlot, "apply" :: rest => do
      let (qualifier, name) ← splitName (rest.takeWhile (· != "("))
      let "(" :: operands := rest.dropWhile (· != "(") | throw "expected law argument list"
      let ")" :: tail := operands.dropWhile (· != ")") | throw "unterminated law argument list"
      let law ← package.checkLaw caller qualifier name
      let rawArgs := expandRecordApplyArgs locals records (operands.takeWhile (· != ")"))
      let args ← parseArguments (toParseParameters locals nextSlot) law.law.parameters rawArgs
      let (restFlow, finalLocals, finalSlot) ←
        parseBlock package caller result records helpers sigs selfArity fuel locals nextSlot tail
      return (.application caller qualifier name args restFlow, finalLocals, finalSlot)
    | fuel + 1, locals, nextSlot, "if" :: rest => do
      let (ifFlow, afterLocals, afterSlot, tail) ←
        parseIf package caller result records helpers sigs selfArity fuel locals nextSlot rest
      if tail.isEmpty then
        return (ifFlow, afterLocals, afterSlot)
      else
        let (restFlow, finalLocals, finalSlot) ←
          parseBlock package caller result records helpers sigs selfArity fuel afterLocals afterSlot tail
        match ifFlow with
        | .obligations obls (.ifJoin g y n .cont) =>
          return (.obligations obls (.ifJoin g y n restFlow), finalLocals, finalSlot)
        | .ifJoin g y n .cont =>
          return (.ifJoin g y n restFlow, finalLocals, finalSlot)
        | _ => return (ifFlow, finalLocals, finalSlot)
    | fuel + 1, locals, nextSlot, recName :: "." :: fieldName :: "=" :: initializer => do
      let fullName := s!"{recName}.{fieldName}"
      let some binding := locals.find? (·.name == fullName) |
        throw s!"unknown record field '{fullName}' in assignment"
      unless binding.mutable do throw s!"cannot assign to immutable record '{recName}'"
      let some (expression, tail) := splitTopSemi (initializer.length + 1) 0 initializer |
        throw "expected ';' after assignment"
      let params := toParseParameters locals nextSlot
      let (value, slotAfterCall, prefixFn) ← operandLifted helpers sigs selfArity params binding.width nextSlot expression
      let slot := slotAfterCall
      let nextLocals := updateSlot locals fullName slot
      let (restFlow, finalLocals, finalSlot) ←
        parseBlock package caller result records helpers sigs selfArity fuel nextLocals (slotAfterCall + 1) tail
      return (prefixFn (withObligations value.obligations (.bind slot value.symbolic restFlow)), finalLocals, finalSlot)
    | fuel + 1, locals, nextSlot, name :: "=" :: initializer => do
      let some binding := locals.find? (·.name == name) |
        throw s!"unknown local '{name}' in assignment"
      unless binding.mutable do throw s!"cannot assign to immutable local '{name}'"
      let some (expression, tail) := splitTopSemi (initializer.length + 1) 0 initializer |
        throw "expected ';' after assignment"
      let params := toParseParameters locals nextSlot
      let (value, slotAfterCall, prefixFn) ← operandLifted helpers sigs selfArity params binding.width nextSlot expression
      let slot := slotAfterCall
      let nextLocals := updateSlot locals name slot
      let (restFlow, finalLocals, finalSlot) ←
        parseBlock package caller result records helpers sigs selfArity fuel nextLocals (slotAfterCall + 1) tail
      return (prefixFn (withObligations value.obligations (.bind slot value.symbolic restFlow)), finalLocals, finalSlot)
    | _ + 1, locals, nextSlot, body => do
      let expression := if body.head? == some "return" then body.drop 1 else body
      let expression := if expression.getLast? == some ";" then expression.dropLast else expression
      let (value, _, prefixFn) ← operandLifted helpers sigs selfArity (toParseParameters locals nextSlot) result nextSlot expression
      return (prefixFn (withObligations value.obligations (.ret value.symbolic)), locals, nextSlot)
end

private def parseFnContracts (params : List Parameter) (result : Width) :
    Nat → List String → Except String (List LawProp × List LawProp)
  | _, [] => .ok ([], [])
  | 0, _ => .error "function law clause budget exhausted"
  | fuel + 1, ";" :: tail => parseFnContracts params result fuel tail
  | fuel + 1, "when" :: rest => do
    let exprTokens := rest.takeWhile (fun t => t != ";" && t != "when" && t != "always" && t != "never")
    let tail := rest.dropWhile (fun t => t != ";" && t != "when" && t != "always" && t != "never")
    let (pred, obls) ← parsePredicate params exprTokens
    let (pres, posts) ← parseFnContracts params result fuel tail
    return (obls ++ [pred] ++ pres, posts)
  | fuel + 1, head :: rest => do
    unless head == "always" || head == "never" do
      throw s!"expected 'when', 'always', or 'never' in function law, got '{head}'"
    let exprTokens := rest.takeWhile (fun t => t != ";" && t != "when" && t != "always" && t != "never")
    let tail := rest.dropWhile (fun t => t != ";" && t != "when" && t != "always" && t != "never")
    let postParams := params ++ [⟨"result", result⟩]
    let (pred, obls) ← parsePredicate postParams exprTokens
    let goal := if head == "never" then LawProp.not pred else pred
    let (pres, posts) ← parseFnContracts params result fuel tail
    return (pres, obls ++ [goal] ++ posts)

private def splitFnHeader (tokens : List String) :
    Except String (Option (List String) × Option (List String) × List String × List String) := do
  let mut rest := tokens
  let mut decTokens : Option (List String) := none
  let mut lawTokens : Option (List String) := none
  if rest.head? == some "decreases" then
    let dt := (rest.drop 1).takeWhile (fun t => t != "law" && t != "{")
    rest := (rest.drop 1).dropWhile (fun t => t != "law" && t != "{")
    decTokens := some dt
  if rest.head? == some "law" && (rest.drop 1).head? == some "{" then
    let some (lt, afterLaw) := findBraceBlock (rest.length + 1) 0 (rest.drop 2) |
      throw "unterminated function law block"
    lawTokens := some lt
    rest := afterLaw
  let "{" :: body := rest | throw "expected '{' for function body"
  let some (content, tail) := findBraceBlock (body.length + 1) 0 body |
    throw "unterminated function body"
  return (decTokens, lawTokens, content, tail)

private def elaborateModuleAux (package : CheckedSnapshot) (entry : String) (records : List RecordType) :
    Nat → List Helper → List VerifiedFn → List VerifiedSig → List String →
    Except String (Function × List VerifiedFn)
  | 0, _, _, _, _ => .error "proof function count exceeds parser budget"
  | fuel + 1, helpers, vfns, sigs, "pub" :: "type" :: _ :: "{" :: rest => do
    let some (_, tail) := findBraceBlock (rest.length + 1) 0 rest | throw "unterminated record type"
    elaborateModuleAux package entry records fuel helpers vfns sigs tail
  | fuel + 1, helpers, vfns, sigs, "type" :: _ :: "{" :: rest => do
    let some (_, tail) := findBraceBlock (rest.length + 1) 0 rest | throw "unterminated record type"
    elaborateModuleAux package entry records fuel helpers vfns sigs tail
  | fuel + 1, helpers, vfns, sigs, "pub" :: "law" :: _ :: rest => do
    let "{" :: body := rest.dropWhile (· != "{") | throw "expected law clause block"
    let some (_, tail) := findBraceBlock (body.length + 1) 0 body | throw "unterminated law block"
    elaborateModuleAux package entry records fuel helpers vfns sigs tail
  | fuel + 1, helpers, vfns, sigs, "law" :: _ :: rest => do
    let "{" :: body := rest.dropWhile (· != "{") | throw "expected law clause block"
    let some (_, tail) := findBraceBlock (body.length + 1) 0 body | throw "unterminated law block"
    elaborateModuleAux package entry records fuel helpers vfns sigs tail
  | fuel + 1, helpers, vfns, sigs, "fn" :: name :: "(" :: rest => do
    let paramTokens := rest.takeWhile (· != ")")
    let ")" :: "->" :: ty :: afterTy := rest.dropWhile (· != ")") |
      throw "expected scalar function result and body"
    let result ← parseWidth ty
    let parameters ← parseParametersWithRecords records (paramTokens.length + 1) (paramTokens ++ [")"])
    unless (parameters.map Parameter.name).Nodup do throw "duplicate function parameter"
    let (decTokens?, lawTokens?, content, tail) ← splitFnHeader afterTy
    if tail.isEmpty then
      unless decTokens?.isNone && lawTokens?.isNone do
        throw "entry function cannot have decreases or law contract"
      let initialLocals := parameters.zipIdx.map fun (p, i) => ⟨p.name, p.width, i, i, false, none⟩
      let (flow, _, _) ←
        parseBlock package entry result records helpers sigs parameters.length (content.length + 1) initialLocals parameters.length content
      return (⟨name, parameters, result, flow⟩, vfns)
    else
      let isSimpleHelper := decTokens?.isNone && lawTokens?.isNone &&
        parameters.all (fun p => p.width == result) &&
        !(helpers.any (·.name == name)) && !(vfns.any (·.name == name))
      let simpleExpr := if content.head? == some "return" then content.drop 1 else content
      let simpleExpr := if simpleExpr.getLast? == some ";" then simpleExpr.dropLast else simpleExpr
      if isSimpleHelper then
        if let .ok parsed := parseScalar parameters result simpleExpr then
          return ← elaborateModuleAux package entry records fuel
            (helpers ++ [⟨name, result, parameters.length, parsed⟩]) vfns sigs tail
      let paramBounds := parameters.zipIdx.map fun (p, id) =>
        LawProp.lt (.var id) (.const (2 ^ p.width.bits))
      let (userPres, posts) ← match lawTokens? with
        | some lt => parseFnContracts parameters result (lt.length + 1) lt
        | none => pure ([], [])
      let measure? ← match decTokens? with
        | some dt =>
          let mw ← comparisonWidth parameters dt
          let ms ← parseScalar parameters mw dt
          pure (some ms.symbolic)
        | none => pure none
      let sig : VerifiedSig := ⟨name, parameters.map (·.width), result, measure?⟩
      let bodySigs := if measure?.isSome then sigs ++ [sig] else sigs
      let startSlot := if measure?.isSome then parameters.length + 2 else parameters.length
      let initialLocals := parameters.zipIdx.map fun (p, i) => ⟨p.name, p.width, i, i, false, none⟩
      let (innerFlow, _, _) ←
        parseBlock package entry result records helpers bodySigs parameters.length (content.length + 1) initialLocals startSlot content
      let flow := match measure? with
        | some m => .bind (parameters.length + 1) m innerFlow
        | none => innerFlow
      let vfn : VerifiedFn := ⟨name, parameters, result, paramBounds ++ userPres, posts, measure?, flow⟩
      elaborateModuleAux package entry records fuel helpers (vfns ++ [vfn]) (sigs ++ [{ sig with measure := none }]) tail
  | _, _, _, _, _ => .error "expected a proof-bearing function"

def elaborateModule (package : CheckedSnapshot) : Except String (Function × List VerifiedFn) := do
  let entry := package.snapshot.entry
  let some source := package.snapshot.find entry | throw "unknown entry module"
  let (_, bodyTokens) ← source.imports
  let records ← package.visibleRecordTypes entry
  elaborateModuleAux package entry records (bodyTokens.length + 1) [] [] [] bodyTokens

/-- Elaborate the currently supported proof function directly from the entry source.
    The whole body must be consumed. -/
def elaborateEntry (package : CheckedSnapshot) : Except String Function :=
  (elaborateModule package).map Prod.fst

structure CheckedFunctions (package : CheckedSnapshot) (prior : List CalleeSummary) (fns : List VerifiedFn) where
  fnEnv : FnEnv
  fits : FnFits fnEnv (fns.reverse.map (·.summary) ++ prior)

private def checkVerifiedFunctionsAux (package : CheckedSnapshot) :
    (prior : List CalleeSummary) → (baseFnEnv : FnEnv) → FnFits baseFnEnv prior →
    (fns : List VerifiedFn) → Except String (CheckedFunctions package prior fns)
  | _, baseFnEnv, hPrior, [] => .ok ⟨baseFnEnv, hPrior⟩
  | prior, baseFnEnv, hPrior, f :: rest => do
    if hDup : f.name ∈ prior.map (·.name) then
      throw s!"duplicate verified function '{f.name}'"
    else
      match hMeas : f.measure with
      | none =>
        if hPres : f.flow.preservesBelow f.params.length then
          match ← f.flow.checkBlockWith package prior (fnRetEnsures f.params.length f.resultWidth f.postconditions) f.preconditions
              f.params (f.params.map (·.width.bits) ++ List.replicate 16 32) with
          | ⟨none, ev⟩ =>
            have hFitsNext := VerifiedFn.nonrec_fits hPrior f hMeas hDup hPres ev
            let ⟨fnEnv', hFits'⟩ ← checkVerifiedFunctionsAux package (f.summary :: prior) (extendFnEnv baseFnEnv f) hFitsNext rest
            return ⟨fnEnv', by simpa [List.reverse_cons, List.append_assoc] using hFits'⟩
          | ⟨some _, _⟩ => throw s!"function '{f.name}' reaches end without returning"
        else throw s!"function '{f.name}' mutates parameter slots"
      | some m =>
        match hFlow : f.flow with
        | .bind m0 val inner =>
          if hVal : val == m then
            have hVal' : val = m := beq_iff_eq.mp hVal
            if hM0 : m0 == f.params.length + 1 then
              have hM0' : m0 = f.params.length + 1 := beq_iff_eq.mp hM0
              if hPres : inner.preservesBelow (f.params.length + 2) then
                if hSelf : inner.selfCallsGuarded f.name (f.params.length + 1) m then
                  match ← inner.checkBlockWith package (f.summary :: prior)
                      (fnRetEnsures f.params.length f.resultWidth f.postconditions)
                      (bindingFacts (f.params.length + 1) m ++ f.preconditions.map (filterAvoids (f.params.length + 1)))
                      f.params (f.params.map (·.width.bits) ++ List.replicate 16 32) with
                  | ⟨none, ev⟩ =>
                    have hFitsNext := VerifiedFn.rec_fits hPrior f m inner hMeas (hVal' ▸ hM0' ▸ hFlow) hDup hPres hSelf ev
                    let ⟨fnEnv', hFits'⟩ ← checkVerifiedFunctionsAux package (f.summary :: prior) (extendFnEnv baseFnEnv f) hFitsNext rest
                    return ⟨fnEnv', by simpa [List.reverse_cons, List.append_assoc] using hFits'⟩
                  | ⟨some _, _⟩ => throw s!"recursive function '{f.name}' reaches end without returning"
                else throw s!"unverified recursive call in '{f.name}'"
              else throw s!"recursive function '{f.name}' mutates measure slot"
            else throw s!"invalid measure slot in '{f.name}'"
          else throw s!"invalid measure expression in '{f.name}'"
        | _ => throw s!"invalid recursive flow in '{f.name}'"

structure Admitted (package : CheckedSnapshot) where
  function : Function
  functions : List VerifiedFn := []
  fnEnv : FnEnv
  fnFits : FnFits fnEnv (functions.reverse.map (·.summary))
  elaborates : elaborateModule package = .ok (function, functions)
  evidence : AcceptedBlock package (functions.reverse.map (·.summary)) (fun _ => []) function.entryFacts function.flow none

def admitProofSource (package : CheckedSnapshot) : Except String (Admitted package) :=
  match elaborates : elaborateModule package with
  | .error message => .error message
  | .ok (function, functions) => do
    let ⟨fnEnv, hFits⟩ ← checkVerifiedFunctionsAux package [] (fun _ _ => 0) (fun _ h => by cases h) functions
    have hFits' : FnFits fnEnv (functions.reverse.map (·.summary)) := by simpa using hFits
    match ← function.flow.checkBlockWith package (functions.reverse.map (·.summary)) (fun _ => []) function.entryFacts
        function.parameters (function.parameters.map (·.width.bits) ++ List.replicate 16 32) with
    | ⟨none, ev⟩ => return ⟨function, functions, fnEnv, hFits', elaborates, ev⟩
    | ⟨some _, _⟩ => throw "control flow reaches end of function without returning a value"

theorem Admitted.traceSafe {package : CheckedSnapshot} (admitted : Admitted package)
    (env : Env) (parametersFit : FactsHold admitted.function.entryFacts env) :
    admitted.evidence.TraceSafeWith admitted.fnEnv env :=
  (admitted.evidence.traceSafe_and_cont_with admitted.fnFits env parametersFit).1

theorem Admitted.unreachable_never_reached {package : CheckedSnapshot} (admitted : Admitted package)
    (env : Env) (parametersFit : FactsHold admitted.function.entryFacts env) :
    admitted.function.flow.visitsUnreachableWith admitted.fnEnv env = false :=
  admitted.evidence.unreachable_never_reached_with admitted.fnFits env parametersFit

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

import Aethel.Laws.PointPermutation.PermCore

namespace Aethel.PointCollections

open LawAutoProver PointLaws CacheLayout Core

namespace CollSource

inductive Tok where
  | ident (s : String)
  | num (n : Nat)
  | sym (s : String)
  | eof
  deriving BEq, DecidableEq

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private partial def tokenizeAux : List Char → List Tok
  | [] => [.eof]
  | '/' :: '/' :: rest => tokenizeAux (rest.dropWhile (· != '\n'))
  | c :: rest =>
    if c.isWhitespace then tokenizeAux rest
    else if c.isDigit then
      let ds := (c :: rest).takeWhile Char.isDigit
      let tail := (c :: rest).dropWhile Char.isDigit
      .num (String.ofList ds).toNat! :: tokenizeAux tail
    else if c.isAlpha || c == '_' then
      let cs := (c :: rest).takeWhile isIdentChar
      let tail := (c :: rest).dropWhile isIdentChar
      .ident (String.ofList cs) :: tokenizeAux tail
    else match c, rest with
      | '=', '=' :: r => .sym "==" :: tokenizeAux r
      | '=', '>' :: r => .sym "=>" :: tokenizeAux r
      | '!', '=' :: r => .sym "!=" :: tokenizeAux r
      | '<', '=' :: r => .sym "<=" :: tokenizeAux r
      | '>', '=' :: r => .sym ">=" :: tokenizeAux r
      | '&', '&' :: r => .sym "&&" :: tokenizeAux r
      | '|', '|' :: r => .sym "||" :: tokenizeAux r
      | '+', '|' :: r => .sym "+|" :: tokenizeAux r
      | '-', '|' :: r => .sym "-|" :: tokenizeAux r
      | '.', '.' :: r => .sym ".." :: tokenizeAux r
      | '-', '>' :: r => .sym "->" :: tokenizeAux r
      | _, _ => .sym (String.singleton c) :: tokenizeAux rest

def tokenize (src : String) : List Tok :=
  tokenizeAux src.toList

structure Ctx where
  scalars : List (String × Nat × Nat) := [] -- (name, current id, function-entry id)
  scalarWidths : List (Nat × Nat) := []
  scalarCopies : List (Nat × Nat) := []
  arrays : List (String × Nat × Nat) := [] -- (name, curId, origId)
  arrayWidths : List (Nat × Nat) := []
  arrayCopies : List (Nat × Nat) := []
  nextVar : Nat := 0
  nextArr : Nat := 0

def Ctx.lookupScalar (ctx : Ctx) (name : String) : Option Nat :=
  (ctx.scalars.find? (·.1 == name)).map (·.2.1)

def Ctx.lookupScalarOrig (ctx : Ctx) (name : String) : Option Nat :=
  (ctx.scalars.find? (·.1 == name)).map (·.2.2)

def Ctx.lookupArr (ctx : Ctx) (name : String) : Option (Nat × Nat) :=
  (ctx.arrays.find? (·.1 == name)).map Prod.snd

def Ctx.lookupScalarBits (ctx : Ctx) (name : String) : Option Nat :=
  ctx.lookupScalar name >>= fun id => (ctx.scalarWidths.find? (·.1 == id)).map Prod.snd

def Ctx.bindScalar (ctx : Ctx) (name : String) (bits : Nat := 0) : Nat × Ctx :=
  let id := ctx.nextVar
  (id, { ctx with
    scalars := (name, id, id) :: ctx.scalars.filter (·.1 != name),
    scalarWidths := if bits == 0 then ctx.scalarWidths else (id, bits) :: ctx.scalarWidths,
    nextVar := id + 1 })

def Ctx.updateScalar (ctx : Ctx) (name : String) : Nat × Nat × Ctx :=
  match ctx.lookupScalar name, ctx.lookupScalarOrig name with
  | some curId, some origId =>
    let newId := ctx.nextVar
    let bits := (ctx.scalarWidths.find? (·.1 == curId)).map Prod.snd
    (newId, curId, { ctx with
      scalars := (name, newId, origId) :: ctx.scalars.filter (·.1 != name),
      scalarWidths := match bits with
        | some b => (newId, b) :: ctx.scalarWidths
        | none => ctx.scalarWidths,
      nextVar := newId + 1 })
  | _, _ => (0, 0, ctx)

def Ctx.lookupArrBits (ctx : Ctx) (name : String) : Option Nat :=
  (ctx.lookupArr name).map Prod.fst >>= fun id =>
    (ctx.arrayWidths.find? (·.1 == id)).map Prod.snd

def Ctx.bindArr (ctx : Ctx) (name : String) (bits : Nat := 0) : Nat × Ctx :=
  let id := ctx.nextArr
  (id, { ctx with
    arrays := (name, id, id) :: ctx.arrays.filter (·.1 != name),
    arrayWidths := if bits == 0 then ctx.arrayWidths else (id, bits) :: ctx.arrayWidths,
    nextArr := id + 1 })

private def fitsWidth (bits value : Nat) : Bool :=
  value < 2 ^ bits

private def minUnsignedWidth (value : Nat) : Nat :=
  if value == 0 then 1 else Nat.log2 value + 1

private partial def inferExprWidth (ctx : Ctx) : ArrExpr → Option Nat
  | .const n => if fitsWidth 32 n then some (minUnsignedWidth n) else none
  | .var id => (ctx.scalarWidths.find? (·.1 == id)).map Prod.snd
  | .select (.var id) _ => (ctx.arrayWidths.find? (·.1 == id)).map Prod.snd
  | .add a b =>
    let wa := inferExprWidth ctx a
    let wb := inferExprWidth ctx b
    match wa, wb with
    | some a, some b =>
      let resultBits := max a b + 1
      some (min 32 resultBits)
    | _, _ => none
  | .sub a b | .min a b | .max a b =>
    let wa := inferExprWidth ctx a
    let wb := inferExprWidth ctx b
    match wa, wb with
    | some a, some b => some (max a b)
    | _, _ => none
  | .mulConst factor e =>
    match inferExprWidth ctx e with
    | none => none
    | some width =>
      let extra := if factor ≤ 1 then 0 else Nat.log2 (factor - 1) + 1
      let resultBits := if factor == 0 then 1 else width + extra
      some (min 32 resultBits)
  | .arrLen _ | .select _ _ => none

private def widthFitGoal (bits : Nat) (e : ArrExpr) : ArrProp :=
  .lt e (.const (2 ^ bits))

def inferLiteralWidth (ctx : Ctx) : List ArrExpr → Option Nat
  | e :: _ =>
    (inferExprWidth ctx e).map fun w =>
      if w ≤ 8 then 8 else if w ≤ 16 then 16 else 32
  | [] => none

def Ctx.updateArr (ctx : Ctx) (name : String) : Nat × Nat × Ctx :=
  match ctx.lookupArr name with
  | some (curId, origId) =>
    let newId := ctx.nextArr
    let bits := (ctx.arrayWidths.find? (·.1 == curId)).map Prod.snd
    (newId, curId, { ctx with
      arrays := (name, newId, origId) :: ctx.arrays.filter (·.1 != name),
      arrayWidths := match bits with
        | some b => (newId, b) :: ctx.arrayWidths
        | none => ctx.arrayWidths,
      arrayCopies := (newId, curId) :: ctx.arrayCopies,
      nextArr := newId + 1 })
  | none => (0, 0, ctx)

private def widthBits : String → Option Nat
  | "u8" => some 8
  | "u16" => some 16
  | "u32" => some 32
  | _ => none

partial def parseExpr (ctx : Ctx) (toks : List Tok) : Except String (ArrExpr × List Tok) := do
  let (lhs, r1) ← parseMul ctx toks
  parseAddTail ctx lhs r1
where
  parseAddTail (ctx : Ctx) (lhs : ArrExpr) (toks : List Tok) : Except String (ArrExpr × List Tok) := do
    match toks with
    | .sym "+" :: r | .sym "+|" :: r =>
      let (rhs, r1) ← parseMul ctx r
      parseAddTail ctx (.add lhs rhs) r1
    | .sym "-" :: r | .sym "-|" :: r =>
      let (rhs, r1) ← parseMul ctx r
      parseAddTail ctx (.sub lhs rhs) r1
    | _ => return (lhs, toks)
  parseMul (ctx : Ctx) (toks : List Tok) : Except String (ArrExpr × List Tok) := do
    let (lhs, r1) ← parsePrimary ctx toks
    parseMulTail lhs r1
  parseMulTail (lhs : ArrExpr) (toks : List Tok) : Except String (ArrExpr × List Tok) := do
    match toks with
    | .sym "*" :: .num c :: r => parseMulTail (.mulConst c lhs) r
    | _ => return (lhs, toks)
  parsePrimary (ctx : Ctx) (toks : List Tok) : Except String (ArrExpr × List Tok) := do
    match toks with
    | .num n :: r => return (.const n, r)
    | .ident "old" :: .sym "(" :: .ident nm :: .sym ")" :: .sym "[" :: r =>
      match ctx.lookupArr nm with
      | some (_, origId) =>
        let (idx, r1) ← parseExpr ctx r
        match r1 with
        | .sym "]" :: r2 => return (.select (.var origId) idx, r2)
        | _ => throw s!"expected ']' after old({nm}) index"
      | none => throw s!"unknown array '{nm}' in old(...)"
    | .ident "old" :: .sym "(" :: .ident nm :: .sym ")" :: r =>
      match ctx.lookupScalarOrig nm with
      | some id => return (.var id, r)
      | none => throw s!"unknown variable '{nm}' in old(...)"
    | .ident "min" :: .sym "(" :: r =>
      let (a, r1) ← parseExpr ctx r
      match r1 with
      | .sym "," :: r2 =>
        let (b, r3) ← parseExpr ctx r2
        match r3 with
        | .sym ")" :: r4 => return (.min a b, r4)
        | _ => throw "expected ')' after min arguments"
      | _ => throw "expected ',' between min arguments"
    | .ident "max" :: .sym "(" :: r =>
      let (a, r1) ← parseExpr ctx r
      match r1 with
      | .sym "," :: r2 =>
        let (b, r3) ← parseExpr ctx r2
        match r3 with
        | .sym ")" :: r4 => return (.max a b, r4)
        | _ => throw "expected ')' after max arguments"
      | _ => throw "expected ',' between max arguments"
    | .ident "result" :: r =>
      match ctx.lookupScalar "result" with
      | some id => return (.var id, r)
      | none => throw "unknown 'result'"
    | .ident nm :: .sym "." :: .ident "len" :: r =>
      match ctx.lookupArr nm with
      | some (curId, _) => return (.arrLen curId, r)
      | none => throw s!"unknown array '{nm}' for .len"
    | .ident nm :: .sym "[" :: r =>
      match ctx.lookupArr nm with
      | some (curId, _) =>
        let (idx, r1) ← parseExpr ctx r
        match r1 with
        | .sym "]" :: r2 => return (.select (.var curId) idx, r2)
        | _ => throw s!"expected ']' after index on '{nm}'"
      | none => throw s!"unknown array '{nm}'"
    | .ident nm :: r =>
      match ctx.lookupScalar nm with
      | some id => return (.var id, r)
      | none => throw s!"unknown identifier '{nm}'"
    | .sym "(" :: r =>
      let (e, r1) ← parseExpr ctx r
      match r1 with
      | .sym ")" :: r2 => return (e, r2)
      | _ => throw "expected ')'"
    | _ => throw "unexpected token in expression"

private partial def parseProp (ctx : Ctx) (toks : List Tok) : Except String (ArrProp × List Tok) :=
  parseOr ctx toks
where
  parseOr (ctx : Ctx) (toks : List Tok) : Except String (ArrProp × List Tok) := do
    let (lhs, r1) ← parseAnd ctx toks
    match r1 with
    | .sym "||" :: r2 =>
      let (rhs, r3) ← parseOr ctx r2
      return (.or lhs rhs, r3)
    | _ => return (lhs, r1)
  parseAnd (ctx : Ctx) (toks : List Tok) : Except String (ArrProp × List Tok) := do
    let (lhs, r1) ← parseAtom ctx toks
    match r1 with
    | .sym "&&" :: r2 =>
      let (rhs, r3) ← parseAnd ctx r2
      return (.and lhs rhs, r3)
    | _ => return (lhs, r1)
  parseAtom (ctx : Ctx) (toks : List Tok) : Except String (ArrProp × List Tok) := do
    match toks with
    | .ident "true" :: r => return (.tt, r)
    | .ident "false" :: r => return (.ff, r)
    | .sym "!" :: r =>
      let (p, r1) ← parseAtom ctx r
      return (.not p, r1)
    | .ident "forall" :: .ident kName :: .ident "in" :: r =>
      let (lo, r1) ← parseExpr ctx r
      match r1 with
      | .sym ".." :: r2 =>
        let (hi, r3) ← parseExpr ctx r2
        match r3 with
        | .sym "=>" :: r4 =>
          let (kId, ctx') := ctx.bindScalar kName
          let (body, r5) ← parseProp ctx' r4
          return (.forallRange kId lo hi body, r5)
        | _ => throw "expected '=>' in forall"
      | _ => throw "expected '..' in forall"
    | .ident "perm" :: .sym "(" :: .ident a :: .sym "," :: .ident "old" :: .sym "(" :: .ident b :: .sym ")" :: .sym ")" :: r =>
      match ctx.lookupArr a, ctx.lookupArr b with
      | some (curA, _), some (_, origB) => return (.perm curA origB, r)
      | _, _ => throw s!"unknown array in perm({a}, old({b}))"
    | .sym "(" :: r =>
      let (p, r1) ← parseProp ctx r
      match r1 with
      | .sym ")" :: r2 => return (p, r2)
      | _ => throw "expected ')'"
    | _ =>
      let (lhs, r1) ← parseExpr ctx toks
      match r1 with
      | .sym "==" :: r2 => let (rhs, r3) ← parseExpr ctx r2; return (.eq lhs rhs, r3)
      | .sym "!=" :: r2 => let (rhs, r3) ← parseExpr ctx r2; return (.ne lhs rhs, r3)
      | .sym "<=" :: r2 => let (rhs, r3) ← parseExpr ctx r2; return (.le lhs rhs, r3)
      | .sym "<" :: r2 => let (rhs, r3) ← parseExpr ctx r2; return (.lt lhs rhs, r3)
      | .sym ">=" :: r2 => let (rhs, r3) ← parseExpr ctx r2; return (.le rhs lhs, r3)
      | .sym ">" :: r2 => let (rhs, r3) ← parseExpr ctx r2; return (.lt rhs lhs, r3)
      | _ => throw "expected comparison operator in proposition"

private def skipBalancedAt (c : String) (stopDepth depth : Nat) : List Tok → List Tok
  | [] => []
  | .eof :: r => .eof :: r
  | .sym "{" :: r =>
    if c == "{" then skipBalancedAt c stopDepth (depth + 1) r
    else skipBalancedAt c stopDepth depth r
  | .sym "}" :: r =>
    if c == "{" then
      if depth == stopDepth then r else skipBalancedAt c stopDepth (depth - 1) r
    else skipBalancedAt c stopDepth depth r
  | .sym "[" :: r =>
    if c == "[" then skipBalancedAt c stopDepth (depth + 1) r
    else skipBalancedAt c stopDepth depth r
  | .sym "]" :: r =>
    if c == "[" then
      if depth == stopDepth then r else skipBalancedAt c stopDepth (depth - 1) r
    else skipBalancedAt c stopDepth depth r
  | .sym "(" :: r =>
    if c == "(" then skipBalancedAt c stopDepth (depth + 1) r
    else skipBalancedAt c stopDepth depth r
  | .sym ")" :: r =>
    if c == "(" then
      if depth == stopDepth then r else skipBalancedAt c stopDepth (depth - 1) r
    else skipBalancedAt c stopDepth depth r
  | _ :: r => skipBalancedAt c stopDepth depth r

private def skipBalanced (c : String) (depth : Nat) (toks : List Tok) : List Tok :=
  skipBalancedAt c depth depth toks

private def exprBounds : ArrExpr → List ArrProp
  | .var _ | .const _ | .arrLen _ => []
  | .select (.var a) idx => .lt idx (.arrLen a) :: exprBounds idx
  | .select _ idx => exprBounds idx
  | .add a b | .sub a b | .min a b | .max a b => exprBounds a ++ exprBounds b
  | .mulConst _ e => exprBounds e

private def propBounds : ArrProp → List ArrProp
  | .tt | .ff | .perm _ _ => []
  | .eq a b | .ne a b | .le a b | .lt a b => exprBounds a ++ exprBounds b
  | .not a => propBounds a
  | .and a b | .or a b | .imp a b => propBounds a ++ propBounds b
  | .forallRange _ lo hi _ => exprBounds lo ++ exprBounds hi

private def withBounds (bounds : List ArrProp) (next : ArrFlow) : ArrFlow :=
  if bounds.isEmpty then next else .obligations bounds next

private partial def takeBraceBody (depth : Nat) (acc : List Tok) : List Tok → List Tok × List Tok
  | [] => (acc.reverse, [])
  | .sym "{" :: r => takeBraceBody (depth + 1) (.sym "{" :: acc) r
  | .sym "}" :: r =>
    if depth == 0 then (acc.reverse, r)
    else takeBraceBody (depth - 1) (.sym "}" :: acc) r
  | t :: r => takeBraceBody depth (t :: acc) r

/- Writes to immutable slices are rejected upstream by aethel-zig/src/sema/borrow.zig,
   so this elaborator deliberately does not re-check isMut. -/
private partial def scanMutations (ctx : Ctx) (previous : Option Tok) :
    List Tok → List String × List String
  | [] => ([], [])
  | .ident nm :: .sym "=" :: r =>
    let isDeclaration := previous == some (.ident "let") || previous == some (.ident "mut")
    let scalarHere := if !isDeclaration && (ctx.lookupScalar nm).isSome then [nm] else []
    let (scalars, arrays) := scanMutations ctx (some (.sym "=")) r
    ((scalarHere ++ scalars).eraseDups, arrays)
  | .ident nm :: .sym "[" :: r =>
    /- A write occurs only when [ has a matching ] at the same depth followed by an
       assignment. skipBalanced "[" 1 r skips through the matching ]. -/
    let remaining := skipBalanced "[" 1 r
    let (scalars, arrays) := scanMutations ctx (some (.sym "]")) remaining
    match remaining with
    | .sym "=" :: _ | .sym "+=" :: _ | .sym "-=" :: _ | .sym "*=" :: _ | .sym "/=" :: _ | .sym "%=" :: _ =>
      let arrayHere := if (ctx.lookupArr nm).isSome then [nm] else []
      (scalars, (arrayHere ++ arrays).eraseDups)
    | _ => (scalars, arrays)
  | .ident "swap" :: .sym "(" :: .ident nm :: r =>
    let (scalars, arrays) := scanMutations ctx (some (.ident nm)) r
    let arrayHere := if (ctx.lookupArr nm).isSome then [nm] else []
    (scalars, (arrayHere ++ arrays).eraseDups)
  | t :: r => scanMutations ctx (some t) r

private def takeCallArgumentAux (depth : Nat) (acc : List Tok) :
    List Tok → List Tok × List Tok
  | [] => (acc.reverse, [])
  | .sym "(" :: r => takeCallArgumentAux (depth + 1) (.sym "(" :: acc) r
  | .sym ")" :: r =>
    if depth == 0 then (acc.reverse, .sym ")" :: r)
    else takeCallArgumentAux (depth - 1) (.sym ")" :: acc) r
  | .sym "," :: r =>
    if depth == 0 then (acc.reverse, r)
    else takeCallArgumentAux depth (.sym "," :: acc) r
  | t :: r => takeCallArgumentAux depth (t :: acc) r

private def mutatedArrayArguments (params : List ArrParam) (toks : List Tok) :
    List String :=
  match params, toks with
  | [], _ | _, .sym ")" :: _ | _, [] => []
  | param :: remainingParams, _ =>
    let (argToks, afterArg) := takeCallArgumentAux 0 [] toks
    let mutatedName := match param.isArray, param.isMut, argToks with
      | true, true, .ident name :: _ => [name]
      | _, _, _ => []
    let afterComma := match afterArg with
      | .sym "," :: rest => rest
      | _ => afterArg
    mutatedName ++ mutatedArrayArguments remainingParams afterComma

private def getMutatedArrayNamesFromCalls (knownFns : List ArrFn) :
    List Tok → List String
  | .ident fnName :: .sym "(" :: args =>
    let mutatedArgs := match knownFns.find? (·.name == fnName) with
      | some fn => mutatedArrayArguments fn.params args
      | none => []
    mutatedArgs ++ getMutatedArrayNamesFromCalls knownFns args
  | _ :: rest => getMutatedArrayNamesFromCalls knownFns rest
  | [] => []

private def allocateLoopCarriers (ctx : Ctx) (scalarNames arrayNames : List String) :
    Ctx × List (String × Nat × Nat) × List (String × Nat × Nat) := Id.run do
  let mut current := ctx
  let mut scalars := []
  for name in scalarNames do
    if let some oldId := current.lookupScalar name then
      let (newId, _, next) := Ctx.updateScalar current name
      scalars := scalars ++ [(name, newId, oldId)]
      current := { next with scalarCopies := (newId, oldId) :: next.scalarCopies }
  let mut arrays := []
  for name in arrayNames do
    if let some (oldId, _) := current.lookupArr name then
      let (newId, _, next) := Ctx.updateArr current name
      arrays := arrays ++ [(name, newId, oldId)]
      current := next
  return (current, scalars, arrays)

private def loopCarrierPrefix (scalars arrays : List (String × Nat × Nat)) : ArrFlow :=
  let arrayCopies := arrays.foldr (fun (_, dst, src) next => ArrFlow.arrayCopy dst src next) .cont
  scalars.foldr (fun (_, dst, src) next => ArrFlow.bind dst (.var src) next) arrayCopies

private def loopScalarUpdates (carriers : List (String × Nat × Nat)) (bodyCtx : Ctx) :
    List (Nat × ArrExpr) :=
  carriers.filterMap fun (name, carrierId, _) =>
    match bodyCtx.lookupScalar name with
    | some bodyId => if bodyId == carrierId then none else some (carrierId, .var bodyId)
    | none => none

private def loopArrayUpdates (carriers : List (String × Nat × Nat)) (bodyCtx : Ctx) :
    List (Nat × Nat) :=
  carriers.filterMap fun (name, carrierId, _) =>
    match bodyCtx.lookupArr name with
    | some (bodyId, _) => if bodyId == carrierId then none else some (carrierId, bodyId)
    | none => none

private def loopArrayCarrierMismatches (entryArrays : List (String × Nat × Nat))
    (carrierCtx bodyCtx : Ctx) (arrayCarriers : List (String × Nat × Nat)) : List String :=
  let allocatedNames := arrayCarriers.map Prod.fst
  entryArrays.filterMap fun (name, _, _) =>
    let bodyDiffers := bodyCtx.lookupArr name != carrierCtx.lookupArr name
    let hasCarrier := name ∈ allocatedNames
    if bodyDiffers != hasCarrier then some name else none

private partial def attachAtCont (flow : ArrFlow) (tail : ArrFlow) : ArrFlow :=
  match flow with
  | .ret value => .ret value
  | .cont => tail
  | .unreachable => .unreachable
  | .bind id value next => .bind id value (attachAtCont next tail)
  | .branch guard yes no => .branch guard (attachAtCont yes tail) (attachAtCont no tail)
  | .ifJoin guard yes no next => .ifJoin guard yes no (attachAtCont next tail)
  | .whileLoop guard invs measure body updates arrUpdates next =>
    .whileLoop guard invs measure body updates arrUpdates (attachAtCont next tail)
  | .forRange idx lo hi invs body updates arrUpdates next =>
    .forRange idx lo hi invs body updates arrUpdates (attachAtCont next tail)
  | .obligations goals next => .obligations goals (attachAtCont next tail)
  | .assert clauses next => .assert clauses (attachAtCont next tail)
  | .arrayInit id elems next => .arrayInit id elems (attachAtCont next tail)
  | .arrayRead dst arr idx next => .arrayRead dst arr idx (attachAtCont next tail)
  | .arrayWrite dst src idx val next => .arrayWrite dst src idx val (attachAtCont next tail)
  | .arraySwap dst src i j next => .arraySwap dst src i j (attachAtCont next tail)
  | .arrayCopy dst src next => .arrayCopy dst src (attachAtCont next tail)
  | .call callee scalarArgs arrayArgs resultId outputs pres posts body next =>
    .call callee scalarArgs arrayArgs resultId outputs pres posts body (attachAtCont next tail)

private def scalarMergeFlow (merges : List (Nat × Nat)) (tail : ArrFlow) : ArrFlow :=
  merges.foldr (fun (dst, src) next => .bind dst (.var src) next) tail

private def arrayMergeFlow (merges : List (Nat × Nat)) (tail : ArrFlow) : ArrFlow :=
  merges.foldr (fun (dst, src) next => .arrayCopy dst src next) tail

private partial def attachAtRet (flow : ArrFlow) (scalarMerges : List (Nat × Nat))
    (arrayMerges : List (Nat × Nat)) : ArrFlow :=
  match flow with
  | .ret value => scalarMergeFlow scalarMerges (arrayMergeFlow arrayMerges (.ret value))
  | .cont => .cont
  | .unreachable => .unreachable
  | .bind id value next => .bind id value (attachAtRet next scalarMerges arrayMerges)
  | .branch guard yes no => .branch guard
      (attachAtRet yes scalarMerges arrayMerges) (attachAtRet no scalarMerges arrayMerges)
  | .ifJoin guard yes no next => .ifJoin guard
      (attachAtRet yes scalarMerges arrayMerges) (attachAtRet no scalarMerges arrayMerges)
      (attachAtRet next scalarMerges arrayMerges)
  | .whileLoop guard invs measure body updates arrUpdates next =>
    .whileLoop guard invs measure (attachAtRet body scalarMerges arrayMerges) updates arrUpdates
      (attachAtRet next scalarMerges arrayMerges)
  | .forRange idx lo hi invs body updates arrUpdates next =>
    .forRange idx lo hi invs (attachAtRet body scalarMerges arrayMerges) updates arrUpdates
      (attachAtRet next scalarMerges arrayMerges)
  | .obligations goals next => .obligations goals (attachAtRet next scalarMerges arrayMerges)
  | .assert clauses next => .assert clauses (attachAtRet next scalarMerges arrayMerges)
  | .arrayInit id elems next => .arrayInit id elems (attachAtRet next scalarMerges arrayMerges)
  | .arrayRead dst arr idx next => .arrayRead dst arr idx (attachAtRet next scalarMerges arrayMerges)
  | .arrayWrite dst src idx value next => .arrayWrite dst src idx value
      (attachAtRet next scalarMerges arrayMerges)
  | .arraySwap dst src i j next => .arraySwap dst src i j
      (attachAtRet next scalarMerges arrayMerges)
  | .arrayCopy dst src next => .arrayCopy dst src (attachAtRet next scalarMerges arrayMerges)
  | .call callee scalarArgs arrayArgs resultId outputs pres posts body next =>
    .call callee scalarArgs arrayArgs resultId outputs pres posts body
      (attachAtRet next scalarMerges arrayMerges)

private structure IfJoinCtx where
  joined : Ctx
  yesScalars : List (Nat × Nat)
  noScalars : List (Nat × Nat)
  yesArrays : List (Nat × Nat)
  noArrays : List (Nat × Nat)

private def branchWidthMismatches (base yes no : Ctx) : List String :=
  let scalarNames := base.scalars.map Prod.fst
  let arrayNames := base.arrays.map Prod.fst
  let scalarBad := scalarNames.filter fun name =>
    yes.lookupScalarBits name != no.lookupScalarBits name
  let arrayBad := arrayNames.filter fun name =>
    yes.lookupArrBits name != no.lookupArrBits name
  scalarBad ++ arrayBad

private def mergeIfContexts (base yes no : Ctx) : IfJoinCtx := Id.run do
  let mut joined : Ctx := { base with
    scalarWidths := yes.scalarWidths ++ no.scalarWidths ++ base.scalarWidths,
    scalarCopies := yes.scalarCopies ++ no.scalarCopies ++ base.scalarCopies,
    arrayWidths := yes.arrayWidths ++ no.arrayWidths ++ base.arrayWidths,
    arrayCopies := yes.arrayCopies ++ no.arrayCopies ++ base.arrayCopies,
    nextVar := max yes.nextVar no.nextVar,
    nextArr := max yes.nextArr no.nextArr }
  let mut yesScalars := []
  let mut noScalars := []
  for (name, baseId, _) in base.scalars do
    let yesId := (yes.lookupScalar name).getD baseId
    let noId := (no.lookupScalar name).getD baseId
    if yesId != baseId || noId != baseId then
      let (joinId, _, next) := Ctx.updateScalar joined name
      joined := { next with
        scalarCopies := (joinId, yesId) :: (joinId, noId) :: next.scalarCopies }
      yesScalars := yesScalars ++ [(joinId, yesId)]
      noScalars := noScalars ++ [(joinId, noId)]
  let mut yesArrays := []
  let mut noArrays := []
  for (name, baseId, _) in base.arrays do
    let yesId := (yes.lookupArr name).map Prod.fst |>.getD baseId
    let noId := (no.lookupArr name).map Prod.fst |>.getD baseId
    if yesId != baseId || noId != baseId then
      let (joinId, _, next) := Ctx.updateArr joined name
      joined := { next with
        arrayCopies := (joinId, yesId) :: (joinId, noId) :: next.arrayCopies }
      yesArrays := yesArrays ++ [(joinId, yesId)]
      noArrays := noArrays ++ [(joinId, noId)]
  return ⟨joined, yesScalars, noScalars, yesArrays, noArrays⟩

private partial def parseExprList (ctx : Ctx) (toks : List Tok) : Except String (List ArrExpr × List Tok) := do
  match toks with
  | .sym "]" :: r => return ([], r)
  | _ =>
    let (e, r1) ← parseExpr ctx toks
    match r1 with
    | .sym "," :: r2 =>
      let (rest, r3) ← parseExprList ctx r2
      return (e :: rest, r3)
    | .sym "]" :: r2 => return ([e], r2)
    | _ => throw "expected ',' or ']' in array literal"

private def parsePostProps (ctx : Ctx) (postToks : List (List Tok)) : Except String (List ArrProp) :=
  postToks.mapM fun ts => do
    let (p, _) ← parseProp ctx ts
    return p

private def parseInvariant (ctx : Ctx) (toks : List Tok) : Except String ArrProp := do
  let toks := match toks with | .ident "always" :: r => r | _ => toks
  let (p, rest) ← parseProp ctx toks
  match rest with
  | [] | [.sym ";"] => return p
  | _ => throw "unexpected tokens in loop invariant"

private def emitReturn (ctx : Ctx) (postToks : List (List Tok)) (e : ArrExpr) : Except String ArrFlow := do
  let bounds := exprBounds e
  let resultBits ← match ctx.lookupScalarBits "result" with
    | some bits => pure bits
    | none => throw "cannot infer function result width"
  let fitGoal := widthFitGoal resultBits e
  if postToks.isEmpty then
    return withBounds bounds (.obligations [fitGoal] (.ret e))
  else
    let resId := (ctx.lookupScalar "result").getD ctx.nextVar
    let posts ← parsePostProps ctx postToks
    if e == .var resId then
      return withBounds bounds (.obligations [fitGoal] (.obligations posts (.ret e)))
    else
      let needsFit : Bool := match e with
        | .var src => !(ctx.scalarWidths.find? (·.1 == src) == some (src, resultBits))
        | _ => true
      let bound := ArrFlow.bind resId e
        (.obligations [widthFitGoal resultBits (.var resId)]
          (.obligations posts (.ret (.var resId))))
      return withBounds bounds (if needsFit then .obligations [fitGoal] bound else bound)

private inductive ArrCallArg where
  | scalar (value : ArrExpr)
  | array (name : String) (id : Nat)

private partial def parseCallArgs (ctx : Ctx) : List ArrParam → List Tok → Except String (List ArrCallArg × List Tok)
  | [], .sym ")" :: r => pure ([], r)
  | [], _ => throw "wrong number of call arguments"
  | param :: params, toks => do
    let (arg, argRest) ← if param.isArray then
      match toks with
      | .ident name :: r =>
        match ctx.lookupArr name with
        | some (id, _) =>
          if ctx.lookupArrBits name == some param.bits then pure (.array name id, r)
          else throw s!"array argument '{name}' has incompatible element width"
        | none => throw s!"unknown array argument '{name}'"
      | _ => throw s!"expected array argument for '{param.name}'"
    else
      let (value, rest) ← parseExpr ctx toks
      pure (.scalar value, rest)
    match argRest with
    | .sym "," :: rest =>
      let (args, tail) ← parseCallArgs ctx params rest
      return (arg :: args, tail)
    | .sym ")" :: rest =>
      if params.isEmpty then return ([arg], rest)
      else throw "too few call arguments"
    | _ => throw "expected ',' or ')' after call argument"

private def shifted (offset id : Nat) : Nat := offset + id

mutual
private def alphaArrTerm (varOffset arrOffset : Nat) : ArrTerm → ArrTerm
  | .var id => .var (shifted arrOffset id)
  | .store base idx value =>
    .store (alphaArrTerm varOffset arrOffset base)
      (alphaArrExpr varOffset arrOffset idx) (alphaArrExpr varOffset arrOffset value)
  | .swapTerm base i j =>
    .swapTerm (alphaArrTerm varOffset arrOffset base)
      (alphaArrExpr varOffset arrOffset i) (alphaArrExpr varOffset arrOffset j)

private def alphaArrExpr (varOffset arrOffset : Nat) : ArrExpr → ArrExpr
  | .var id => .var (shifted varOffset id)
  | .const n => .const n
  | .arrLen id => .arrLen (shifted arrOffset id)
  | .select arr idx => .select (alphaArrTerm varOffset arrOffset arr) (alphaArrExpr varOffset arrOffset idx)
  | .add a b => .add (alphaArrExpr varOffset arrOffset a) (alphaArrExpr varOffset arrOffset b)
  | .sub a b => .sub (alphaArrExpr varOffset arrOffset a) (alphaArrExpr varOffset arrOffset b)
  | .mulConst c e => .mulConst c (alphaArrExpr varOffset arrOffset e)
  | .min a b => .min (alphaArrExpr varOffset arrOffset a) (alphaArrExpr varOffset arrOffset b)
  | .max a b => .max (alphaArrExpr varOffset arrOffset a) (alphaArrExpr varOffset arrOffset b)
end

private def alphaArrProp (varOffset arrOffset : Nat) : ArrProp → ArrProp
  | .tt => .tt
  | .ff => .ff
  | .eq a b => .eq (alphaArrExpr varOffset arrOffset a) (alphaArrExpr varOffset arrOffset b)
  | .ne a b => .ne (alphaArrExpr varOffset arrOffset a) (alphaArrExpr varOffset arrOffset b)
  | .le a b => .le (alphaArrExpr varOffset arrOffset a) (alphaArrExpr varOffset arrOffset b)
  | .lt a b => .lt (alphaArrExpr varOffset arrOffset a) (alphaArrExpr varOffset arrOffset b)
  | .not p => .not (alphaArrProp varOffset arrOffset p)
  | .and p q => .and (alphaArrProp varOffset arrOffset p) (alphaArrProp varOffset arrOffset q)
  | .or p q => .or (alphaArrProp varOffset arrOffset p) (alphaArrProp varOffset arrOffset q)
  | .imp p q => .imp (alphaArrProp varOffset arrOffset p) (alphaArrProp varOffset arrOffset q)
  | .forallRange k lo hi body =>
    .forallRange (shifted varOffset k) (alphaArrExpr varOffset arrOffset lo)
      (alphaArrExpr varOffset arrOffset hi) (alphaArrProp varOffset arrOffset body)
  | .perm a b => .perm (shifted arrOffset a) (shifted arrOffset b)

private partial def alphaArrFlow (varOffset arrOffset : Nat) : ArrFlow → ArrFlow
  | .ret e => .ret (alphaArrExpr varOffset arrOffset e)
  | .cont => .cont
  | .unreachable => .unreachable
  | .bind id e next => .bind (shifted varOffset id) (alphaArrExpr varOffset arrOffset e)
      (alphaArrFlow varOffset arrOffset next)
  | .branch g yes no => .branch (alphaArrProp varOffset arrOffset g)
      (alphaArrFlow varOffset arrOffset yes) (alphaArrFlow varOffset arrOffset no)
  | .ifJoin g yes no next => .ifJoin (alphaArrProp varOffset arrOffset g)
      (alphaArrFlow varOffset arrOffset yes) (alphaArrFlow varOffset arrOffset no)
      (alphaArrFlow varOffset arrOffset next)
  | .whileLoop g invs measure body updates arrUpdates next =>
    .whileLoop (alphaArrProp varOffset arrOffset g) (invs.map (alphaArrProp varOffset arrOffset))
      (alphaArrExpr varOffset arrOffset measure) (alphaArrFlow varOffset arrOffset body)
      (updates.map fun (id, e) => (shifted varOffset id, alphaArrExpr varOffset arrOffset e))
      (arrUpdates.map fun (dst, src) => (shifted arrOffset dst, shifted arrOffset src))
      (alphaArrFlow varOffset arrOffset next)
  | .forRange idx lo hi invs body updates arrUpdates next =>
    .forRange (shifted varOffset idx) (alphaArrExpr varOffset arrOffset lo)
      (alphaArrExpr varOffset arrOffset hi) (invs.map (alphaArrProp varOffset arrOffset))
      (alphaArrFlow varOffset arrOffset body)
      (updates.map fun (id, e) => (shifted varOffset id, alphaArrExpr varOffset arrOffset e))
      (arrUpdates.map fun (dst, src) => (shifted arrOffset dst, shifted arrOffset src))
      (alphaArrFlow varOffset arrOffset next)
  | .obligations goals next =>
    .obligations (goals.map (alphaArrProp varOffset arrOffset)) (alphaArrFlow varOffset arrOffset next)
  | .assert clauses next =>
    .assert (clauses.map (alphaArrProp varOffset arrOffset)) (alphaArrFlow varOffset arrOffset next)
  | .arrayInit id elems next =>
    .arrayInit (shifted arrOffset id) (elems.map (alphaArrExpr varOffset arrOffset))
      (alphaArrFlow varOffset arrOffset next)
  | .arrayRead dst arr idx next =>
    .arrayRead (shifted varOffset dst) (shifted arrOffset arr) (alphaArrExpr varOffset arrOffset idx)
      (alphaArrFlow varOffset arrOffset next)
  | .arrayWrite dst src idx value next =>
    .arrayWrite (shifted arrOffset dst) (shifted arrOffset src)
      (alphaArrExpr varOffset arrOffset idx) (alphaArrExpr varOffset arrOffset value)
      (alphaArrFlow varOffset arrOffset next)
  | .arraySwap dst src i j next =>
    .arraySwap (shifted arrOffset dst) (shifted arrOffset src)
      (alphaArrExpr varOffset arrOffset i) (alphaArrExpr varOffset arrOffset j)
      (alphaArrFlow varOffset arrOffset next)
  | .arrayCopy dst src next =>
    .arrayCopy (shifted arrOffset dst) (shifted arrOffset src) (alphaArrFlow varOffset arrOffset next)
  | .call callee scalarArgs arrayArgs resultId outputs pres posts body next =>
    .call callee
      (scalarArgs.map fun (id, e) => (shifted varOffset id, alphaArrExpr varOffset arrOffset e))
      (arrayArgs.map fun (id, src) => (shifted arrOffset id, shifted arrOffset src))
      (shifted varOffset resultId)
      (outputs.map fun (dst, src) => (shifted arrOffset dst, shifted arrOffset src))
      (pres.map (alphaArrProp varOffset arrOffset)) (posts.map (alphaArrProp varOffset arrOffset))
      body (alphaArrFlow varOffset arrOffset next)

partial def spliceArrReturns (resultId : Nat) (returnTail : ArrFlow) : ArrFlow → ArrFlow
  | .ret (.var id) => if id == resultId then returnTail else .bind resultId (.var id) returnTail
  | .ret e => .bind resultId e returnTail
  | .cont => .cont
  | .unreachable => .unreachable
  | .bind id e next => .bind id e (spliceArrReturns resultId returnTail next)
  | .branch g yes no => .branch g (spliceArrReturns resultId returnTail yes)
      (spliceArrReturns resultId returnTail no)
  | .ifJoin g yes no next => .ifJoin g (spliceArrReturns resultId returnTail yes)
      (spliceArrReturns resultId returnTail no) (spliceArrReturns resultId returnTail next)
  | .whileLoop g invs measure body updates arrUpdates next =>
    .whileLoop g invs measure (spliceArrReturns resultId returnTail body) updates arrUpdates
      (spliceArrReturns resultId returnTail next)
  | .forRange idx lo hi invs body updates arrUpdates next =>
    .forRange idx lo hi invs (spliceArrReturns resultId returnTail body) updates arrUpdates
      (spliceArrReturns resultId returnTail next)
  | .obligations goals next => .obligations goals (spliceArrReturns resultId returnTail next)
  | .assert clauses next => .assert clauses (spliceArrReturns resultId returnTail next)
  | .arrayInit id elems next => .arrayInit id elems (spliceArrReturns resultId returnTail next)
  | .arrayRead dst arr idx next => .arrayRead dst arr idx (spliceArrReturns resultId returnTail next)
  | .arrayWrite dst src idx value next => .arrayWrite dst src idx value
      (spliceArrReturns resultId returnTail next)
  | .arraySwap dst src i j next => .arraySwap dst src i j (spliceArrReturns resultId returnTail next)
  | .arrayCopy dst src next => .arrayCopy dst src (spliceArrReturns resultId returnTail next)
  | .call callee scalarArgs arrayArgs callResult outputs pres posts body next =>
    .call callee scalarArgs arrayArgs callResult outputs pres posts body
      (spliceArrReturns resultId returnTail next)

private structure PreparedArrCall where
  flow : ArrFlow
  ctx : Ctx
  bounds : List ArrProp
  resultId : Nat

partial def arrFlowAlwaysReturns : ArrFlow → Bool
  | .ret _ | .unreachable => true
  | .cont => false
  | .bind _ _ next | .obligations _ next | .assert _ next
  | .arrayInit _ _ next | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next
  | .arraySwap _ _ _ _ next | .arrayCopy _ _ next => arrFlowAlwaysReturns next
  | .branch _ yes no => arrFlowAlwaysReturns yes && arrFlowAlwaysReturns no
  | .ifJoin _ yes no next =>
    (arrFlowAlwaysReturns yes && arrFlowAlwaysReturns no) || arrFlowAlwaysReturns next
  | .whileLoop _ _ _ _ _ _ next | .forRange _ _ _ _ _ _ _ next => arrFlowAlwaysReturns next
  | .call _ _ _ _ _ _ _ _ next => arrFlowAlwaysReturns next

private partial def arrFlowScalarCopies : ArrFlow → List (Nat × Nat)
  | .ret _ | .cont | .unreachable => []
  | .bind dst (.var src) next => (dst, src) :: arrFlowScalarCopies next
  | .bind _ _ next | .obligations _ next | .assert _ next
  | .arrayInit _ _ next | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next
  | .arraySwap _ _ _ _ next | .arrayCopy _ _ next => arrFlowScalarCopies next
  | .branch _ yes no => arrFlowScalarCopies yes ++ arrFlowScalarCopies no
  | .ifJoin _ yes no next =>
    arrFlowScalarCopies yes ++ arrFlowScalarCopies no ++ arrFlowScalarCopies next
  | .whileLoop _ _ _ body updates _ next | .forRange _ _ _ _ body updates _ next =>
    (updates.filterMap fun (dst, expr) => match expr with
      | .var src => some (dst, src)
      | _ => none) ++ arrFlowScalarCopies body ++ arrFlowScalarCopies next
  | .call _ scalarArgs _ _ _ _ _ body next =>
    (scalarArgs.filterMap fun (dst, expr) => match expr with
      | .var src => some (dst, src)
      | _ => none) ++ arrFlowScalarCopies body ++ arrFlowScalarCopies next

private partial def arrFlowArrayCopies : ArrFlow → List (Nat × Nat)
  | .ret _ | .cont | .unreachable => []
  | .bind _ _ next | .obligations _ next | .assert _ next
  | .arrayInit _ _ next | .arrayRead _ _ _ next => arrFlowArrayCopies next
  | .arrayWrite dst src _ _ next | .arraySwap dst src _ _ next
  | .arrayCopy dst src next => (dst, src) :: arrFlowArrayCopies next
  | .branch _ yes no => arrFlowArrayCopies yes ++ arrFlowArrayCopies no
  | .ifJoin _ yes no next =>
    arrFlowArrayCopies yes ++ arrFlowArrayCopies no ++ arrFlowArrayCopies next
  | .whileLoop _ _ _ body _ updates next | .forRange _ _ _ _ body _ updates next =>
    updates ++ arrFlowArrayCopies body ++ arrFlowArrayCopies next
  | .call _ _ arrayArgs _ outputs _ _ body next =>
    arrayArgs ++ outputs ++ arrFlowArrayCopies body ++ arrFlowArrayCopies next

private def prepareArrCall (ctx : Ctx) (fn : ArrFn) (args : List ArrCallArg)
    (resultName : Option String) : Except String PreparedArrCall := do
  let mut callCtx := ctx
  let mut outputCopies : List (Nat × Nat) := []
  let mut seenMutArrays : List String := []
  for (param, arg) in List.zip fn.params args do
    if param.isArray && param.isMut then
      match arg with
      | .array name _ =>
        if name ∈ seenMutArrays then throw s!"mutable array argument '{name}' is passed more than once"
        seenMutArrays := name :: seenMutArrays
        let (dstId, _, nextCtx) := Ctx.updateArr callCtx name
        let finalId := ((fn.arrayParamResults.find? (·.1 == param.id)).map Prod.snd).getD param.id
        let bits := (callCtx.lookupArrBits name).map fun b => (dstId, b)
        callCtx := { nextCtx with
          arrayWidths := match bits with
            | some pair => pair :: nextCtx.arrayWidths
            | none => nextCtx.arrayWidths,
          arrayCopies := (dstId, finalId) :: nextCtx.arrayCopies }
        outputCopies := outputCopies ++ [(dstId, finalId)]
      | _ => throw "mutable array parameter requires an array argument"
  for (param, arg) in List.zip fn.params args do
    match param.isArray, arg with
    | true, .array _ src =>
      callCtx := { callCtx with
        arrayWidths := (param.id, param.bits) :: callCtx.arrayWidths,
        arrayCopies := (param.id, src) :: callCtx.arrayCopies }
    | false, .scalar (.var src) =>
      callCtx := { callCtx with
        scalarWidths := (param.id, param.bits) :: callCtx.scalarWidths,
        scalarCopies := (param.id, src) :: callCtx.scalarCopies }
    | false, .scalar _ =>
      callCtx := { callCtx with scalarWidths := (param.id, param.bits) :: callCtx.scalarWidths }
    | _, _ => pure ()
  let (resultId, resultCtx) := match resultName with
    | some name => Ctx.bindScalar callCtx name fn.resultBits
    | none =>
      let id := callCtx.nextVar
      (id, { callCtx with
        scalarWidths := (id, fn.resultBits) :: callCtx.scalarWidths,
        nextVar := id + 1 })
  let scalarBinds := (List.zip fn.params args).filterMap fun (param, arg) =>
    match param.isArray, arg with
    | false, .scalar value => some (param.id, value)
    | _, _ => none
  let arrayBinds := (List.zip fn.params args).filterMap fun (param, arg) =>
    match param.isArray, arg with
    | true, .array _ id => some (param.id, id)
    | _, _ => none
  let paramBounds := (fn.params.filter (!·.isArray)).map fun p =>
    ArrProp.lt (.var p.id) (.const (2 ^ p.bits))
  let preconditions := instantiateArrCallFacts scalarBinds arrayBinds (paramBounds ++ fn.preconditions)
  let arrayLengthPosts : List ArrProp := (fn.params.filter (fun p => p.isArray && p.isMut)).map fun p =>
    let finalId := ((fn.arrayParamResults.find? (·.1 == p.id)).map Prod.snd).getD p.id
    ArrProp.eq (.arrLen finalId) (.arrLen p.id)
  let contractPosts := fn.postconditions ++ arrayLengthPosts ++
    [.lt (.var fn.resultId) (.const (2 ^ fn.resultBits))]
  let postconditions := instantiateArrCallPosts fn.resultId resultId
    scalarBinds arrayBinds outputCopies contractPosts
  let argFitGoals := (List.zip fn.params args).filterMap fun (param, arg) =>
    match param.isArray, arg with
    | false, .scalar value => some (widthFitGoal param.bits value)
    | _, _ => none
  let callFlow := withBounds argFitGoals
    (.call fn.name scalarBinds arrayBinds resultId outputCopies
      preconditions postconditions fn.flow .cont)
  let argBounds := args.flatMap fun
    | .scalar value => exprBounds value
    | .array _ _ => []
  return ⟨withBounds argBounds callFlow, resultCtx, argBounds, resultId⟩

partial def parseBlock (ctx : Ctx) (postToks : List (List Tok)) (toks : List Tok)
    (knownFns : List ArrFn := []) :
    Except String (ArrFlow × Ctx × List Tok) := do
  match toks with
  | .sym "}" :: r => return (.cont, ctx, r)
  | .eof :: _ => return (.cont, ctx, [.eof])
  | .ident "unreachable" :: .sym ";" :: r =>
    return (.unreachable, ctx, skipBalanced "{" 0 r)
  | .ident "unreachable" :: r =>
    return (.unreachable, ctx, skipBalanced "{" 0 r)
  | .ident "return" :: r =>
    let (e, r1) ← parseExpr ctx r
    let r2 := match r1 with | .sym ";" :: r' => r' | _ => r1
    let retFlow ← emitReturn ctx postToks e
    return (retFlow, ctx, skipBalanced "{" 0 r2)
  | .ident "assert" :: .sym "{" :: r =>
    let r1 := match r with | .ident "always" :: r' => r' | _ => r
    let (p, r2) ← parseProp ctx r1
    let r3 := match r2 with | .sym ";" :: r' => r' | _ => r2
    match r3 with
    | .sym "}" :: r4 =>
      let (next, ctx', r5) ← parseBlock ctx postToks r4 knownFns
      return (withBounds (propBounds p) (.assert [p] next), ctx', r5)
    | _ => throw "expected '}' closing assert"
  | .ident "let" :: .ident "mut" :: .ident nm :: .sym "=" :: .sym "[" :: r =>
    let (elems, r1) ← parseExprList ctx r
    match r1 with
    | .sym ";" :: r2 =>
      let bits ← match inferLiteralWidth ctx elems with
        | some b => pure b
        | none => throw "cannot infer array element width from first element"
      let (arrId, ctx') := ctx.bindArr nm bits
      let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
      let bounds := elems.flatMap exprBounds
      let fitGoals := elems.map (widthFitGoal bits)
      return (withBounds bounds (.obligations fitGoals (.arrayInit arrId elems next)), ctx'', r3)
    | _ => throw "expected ';' after array literal"
  | .ident "let" :: .ident nm :: .sym "=" :: .sym "[" :: r =>
    let (elems, r1) ← parseExprList ctx r
    match r1 with
    | .sym ";" :: r2 =>
      let bits ← match inferLiteralWidth ctx elems with
        | some b => pure b
        | none => throw "cannot infer array element width from first element"
      let (arrId, ctx') := ctx.bindArr nm bits
      let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
      let bounds := elems.flatMap exprBounds
      let fitGoals := elems.map (widthFitGoal bits)
      return (withBounds bounds (.obligations fitGoals (.arrayInit arrId elems next)), ctx'', r3)
    | _ => throw "expected ';' after array literal"
  | .ident "let" :: .ident "mut" :: .ident nm :: .sym ":" :: .ident ty :: .sym "=" :: r =>
    let (e, r1) ← parseExpr ctx r
    match r1 with
    | .sym ";" :: r2 =>
      let bits ← match widthBits ty with
        | some b => pure b
        | none => throw s!"unsupported scalar type '{ty}'"
      let (id, ctx') := ctx.bindScalar nm bits
      let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
      return (withBounds (exprBounds e)
        (.obligations [widthFitGoal bits e] (.bind id e next)), ctx'', r3)
    | _ => throw "expected ';' after let"
  | .ident "let" :: .ident nm :: .sym ":" :: .ident ty :: .sym "=" :: r =>
    let (e, r1) ← parseExpr ctx r
    match r1 with
    | .sym ";" :: r2 =>
      let bits ← match widthBits ty with
        | some b => pure b
        | none => throw s!"unsupported scalar type '{ty}'"
      let (id, ctx') := ctx.bindScalar nm bits
      let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
      return (withBounds (exprBounds e)
        (.obligations [widthFitGoal bits e] (.bind id e next)), ctx'', r3)
    | _ => throw "expected ';' after let"
  | .ident "let" :: .ident dstName :: .sym "=" :: .ident calleeName :: .sym "(" :: r =>
    match knownFns.find? (·.name == calleeName) with
    | none => throw s!"unknown or forward function call '{calleeName}'"
    | some fn => do
      let (args, r1) ← parseCallArgs ctx fn.params r
      match r1 with
      | .sym ";" :: r2 =>
        let prepared ← prepareArrCall ctx fn args (some dstName)
        let (next, ctx', r3) ← parseBlock prepared.ctx postToks r2 knownFns
        return (attachAtCont prepared.flow next, ctx', r3)
      | _ => throw s!"expected ';' after call to '{calleeName}'"
  | .ident "let" :: .ident nm :: .sym "=" :: r =>
    match r with
    | .ident arrNm :: .sym "[" :: rIdx =>
      match ctx.lookupArr arrNm with
      | some (arrId, _) =>
        let (idx, r1) ← parseExpr ctx rIdx
        match r1 with
        | .sym "]" :: .sym ";" :: r2 =>
          let bits ← match ctx.lookupArrBits arrNm with
            | some bits => pure bits
            | none => throw s!"array '{arrNm}' has unknown element width"
          let (dstId, ctx') := ctx.bindScalar nm bits
          let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
          return (withBounds (exprBounds idx) (.arrayRead dstId arrId idx next), ctx'', r3)
        | _ => throw "expected '];' after array read"
      | none => throw s!"unknown array '{arrNm}'"
    | _ =>
      let (e, r1) ← parseExpr ctx r
      match r1 with
      | .sym ";" :: r2 =>
        let bits ← match inferExprWidth ctx e with
          | some bits => pure bits
          | none => throw s!"cannot infer width for scalar local '{nm}'"
        let (id, ctx') := ctx.bindScalar nm bits
        let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
        let flow := .obligations [widthFitGoal bits e] (.bind id e next)
        return (withBounds (exprBounds e) flow, ctx'', r3)
      | _ => throw "expected ';' after let"
  | .ident "swap" :: .sym "(" :: .ident arrNm :: .sym "," :: r =>
    let (i, r1) ← parseExpr ctx r
    match r1 with
    | .sym "," :: r2 =>
      let (j, r3) ← parseExpr ctx r2
      match r3 with
      | .sym ")" :: .sym ";" :: r4 =>
        let (dstId, srcId, ctx') := ctx.updateArr arrNm
        let (next, ctx'', r5) ← parseBlock ctx' postToks r4 knownFns
        return (withBounds (exprBounds i ++ exprBounds j) (.arraySwap dstId srcId i j next), ctx'', r5)
      | _ => throw "expected ');' after swap"
    | _ => throw "expected ',' in swap"
  | .ident nm :: .sym "=" :: r =>
    match ctx.lookupScalar nm with
    | some _ => do
      let (e, r1) ← parseExpr ctx r
      match r1 with
      | .sym ";" :: r2 =>
        let bits ← match ctx.lookupScalarBits nm with
          | some bits => pure bits
          | none => throw s!"scalar '{nm}' has unknown width"
        let (newId, _, ctxUpdated) := Ctx.updateScalar ctx nm
        let ctx' := match e with
          | .var src => { ctxUpdated with scalarCopies := (newId, src) :: ctxUpdated.scalarCopies }
          | _ => ctxUpdated
        let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
        let flow := .obligations [widthFitGoal bits e] (.bind newId e next)
        return (withBounds (exprBounds e) flow, ctx'', r3)
      | _ => throw s!"expected ';' after assignment to '{nm}'"
    | none => throw s!"unknown scalar '{nm}' in assignment"
  | .ident arrNm :: .sym "[" :: r =>
    match ctx.lookupArr arrNm with
    | some _ =>
      let (idx, r1) ← parseExpr ctx r
      match r1 with
      | .sym "]" :: .sym "=" :: r2 =>
        let (val, r3) ← parseExpr ctx r2
        match r3 with
        | .sym ";" :: r4 =>
          let bits ← match ctx.lookupArrBits arrNm with
            | some bits => pure bits
            | none => throw s!"array '{arrNm}' has unknown element width"
          let (dstId, srcId, ctx') := ctx.updateArr arrNm
          let (next, ctx'', r5) ← parseBlock ctx' postToks r4 knownFns
          let flow := .obligations [widthFitGoal bits val] (.arrayWrite dstId srcId idx val next)
          return (withBounds (exprBounds idx ++ exprBounds val) flow, ctx'', r5)
        | _ => throw "expected ';' after array write"
      | _ =>
        let (e, r1') ← parseExpr ctx toks
        match r1' with
        | .sym "}" :: r2 =>
          let retFlow ← emitReturn ctx postToks e
          return (retFlow, ctx, r2)
        | _ => throw "expected ']=' in array write"
    | none => throw s!"unknown array '{arrNm}'"
  | .ident "for" :: .ident idxNm :: .ident "in" :: r =>
    let (lo, r1) ← parseExpr ctx r
    match r1 with
    | .sym ".." :: r2 =>
      let (hi, r3) ← parseExpr ctx r2
      let (invToks, r4) := match r3 with
        | .ident "invariant" :: .sym "{" :: rInv =>
          let (body, rest) := takeBraceBody 0 [] rInv
          (some body, rest)
        | _ => (none, r3)
      match r4 with
      | .sym "{" :: rBody =>
        let (rawBody, rAfterBody) := takeBraceBody 0 [] rBody
        let (mutatedScalars, mutatedArrays) := scanMutations ctx none rawBody
        let mutatedScalars := mutatedScalars.filter (· != idxNm)
        let mutatedArrayNames := getMutatedArrayNamesFromCalls knownFns rawBody
        let (carrierCtx, scalarCarriers, arrayCarriers) :=
          allocateLoopCarriers ctx mutatedScalars (mutatedArrays ++ mutatedArrayNames).eraseDups
        let (idxId, ctxLoop) := carrierCtx.bindScalar idxNm
        let declaredInvs ← match invToks with
          | none => pure []
          | some ts => pure [← parseInvariant ctxLoop ts]
        let arrayLengthInvs := arrayCarriers.map fun (_, carrierId, origId) =>
          ArrProp.eq (.arrLen carrierId) (.arrLen origId)
        let invs := declaredInvs ++ arrayLengthInvs
        let (bodyFlow, ctxBody, _) ← parseBlock ctxLoop postToks (rawBody ++ [.sym "}"]) knownFns
        /- For every array name in the loop-entry scope, the body lookup differs from
           the carrier-context lookup iff a carrier was allocated. Exclude the loop index. -/
        let entryArrays := carrierCtx.arrays.filter (fun (name, _, _) => name != idxNm)
        let divergingArrays := loopArrayCarrierMismatches entryArrays carrierCtx ctxBody arrayCarriers
        if !divergingArrays.isEmpty then
          throw s!"loop array carrier mismatch for {String.intercalate ", " divergingArrays}"
        let updates := loopScalarUpdates scalarCarriers ctxBody
        let arrUpdates := loopArrayUpdates arrayCarriers ctxBody
        let ctxAfterLoop : Ctx := { carrierCtx with
          scalarWidths := ctxBody.scalarWidths,
          scalarCopies := ctxBody.scalarCopies,
          arrayWidths := ctxBody.arrayWidths,
          arrayCopies := ctxBody.arrayCopies,
          nextVar := max ctxLoop.nextVar ctxBody.nextVar,
          nextArr := max ctxLoop.nextArr ctxBody.nextArr }
        let (nextFlow, ctxAfter, rRest) ← parseBlock ctxAfterLoop postToks rAfterBody knownFns
        let loopFlow := withBounds
          (exprBounds lo ++ exprBounds hi ++ invs.flatMap propBounds)
          (.forRange idxId lo hi invs bodyFlow updates arrUpdates nextFlow)
        return (attachAtCont (loopCarrierPrefix scalarCarriers arrayCarriers) loopFlow, ctxAfter, rRest)
      | _ => throw "expected '{' after for header"
    | _ => throw "expected '..' in for range"
  | .ident "while" :: r =>
    let (_guard, r1) ← parseProp ctx r
    let guardToks := r.take (r.length - r1.length)
    match r1 with
    | .ident "invariant" :: .sym "{" :: rInv =>
      let (invBody, r2) := takeBraceBody 0 [] rInv
      match r2 with
      | .ident "decreases" :: rMeasure =>
        let (_measure, r3) ← parseExpr ctx rMeasure
        let measureToks := rMeasure.take (rMeasure.length - r3.length)
        match r3 with
        | .sym "{" :: rBody =>
          let (rawBody, rAfterBody) := takeBraceBody 0 [] rBody
          let (mutatedScalars, mutatedArrays) := scanMutations ctx none rawBody
          let mutatedArrayNames := getMutatedArrayNamesFromCalls knownFns rawBody
          let (carrierCtx, scalarCarriers, arrayCarriers) :=
            allocateLoopCarriers ctx mutatedScalars (mutatedArrays ++ mutatedArrayNames).eraseDups
          let (guard, guardRest) ← parseProp carrierCtx guardToks
          if !guardRest.isEmpty then throw "invalid while guard"
          let declaredInvs := [← parseInvariant carrierCtx invBody]
          let arrayLengthInvs := arrayCarriers.map fun (_, carrierId, origId) =>
            ArrProp.eq (.arrLen carrierId) (.arrLen origId)
          let invs := declaredInvs ++ arrayLengthInvs
          let (measure, measureRest) ← parseExpr carrierCtx measureToks
          if !measureRest.isEmpty then throw "invalid while decreases measure"
          let (bodyFlow, ctxBody, _) ← parseBlock carrierCtx postToks (rawBody ++ [.sym "}"]) knownFns
          /- For every array name in the loop-entry scope, the body lookup differs from
             the carrier-context lookup iff a carrier was allocated. While has no index
             variable to exclude. -/
          let entryArrays := carrierCtx.arrays
          let divergingArrays := loopArrayCarrierMismatches entryArrays carrierCtx ctxBody arrayCarriers
          if !divergingArrays.isEmpty then
            throw s!"loop array carrier mismatch for {String.intercalate ", " divergingArrays}"
          let updates := loopScalarUpdates scalarCarriers ctxBody
          let arrUpdates := loopArrayUpdates arrayCarriers ctxBody
          let ctxAfterLoop : Ctx := { carrierCtx with
            scalarWidths := ctxBody.scalarWidths,
            scalarCopies := ctxBody.scalarCopies,
            arrayWidths := ctxBody.arrayWidths,
            arrayCopies := ctxBody.arrayCopies,
            nextVar := max carrierCtx.nextVar ctxBody.nextVar,
            nextArr := max carrierCtx.nextArr ctxBody.nextArr }
          let (nextFlow, ctxAfter, rRest) ← parseBlock ctxAfterLoop postToks rAfterBody knownFns
          let loopFlow := withBounds
            (propBounds guard ++ invs.flatMap propBounds ++ exprBounds measure)
            (.whileLoop guard invs measure bodyFlow updates arrUpdates nextFlow)
          return (attachAtCont (loopCarrierPrefix scalarCarriers arrayCarriers) loopFlow, ctxAfter, rRest)
        | _ => throw "expected '{' after while decreases measure"
      | _ => throw "expected 'decreases' after while invariant"
    | _ => throw "expected invariant block after while guard"
  | .ident "if" :: r =>
    let (guard, r1) ← parseProp ctx r
    let gBounds := propBounds guard
    match r1 with
    | .sym "{" :: r2 =>
      let (yesFlow, ctxY, r3) ← parseBlock ctx postToks r2 knownFns
      let (noFlow, ctxN, rAfterIf) ← match r3 with
        | .ident "else" :: .sym "{" :: r4 =>
          let noStart : Ctx := { ctx with
            scalarWidths := ctxY.scalarWidths,
            scalarCopies := ctxY.scalarCopies,
            arrayWidths := ctxY.arrayWidths,
            arrayCopies := ctxY.arrayCopies,
            nextVar := ctxY.nextVar,
            nextArr := ctxY.nextArr }
          let (nf, cn, r5) ← parseBlock noStart postToks r4 knownFns
          pure (nf, cn, r5)
        | _ => pure (.cont, ctx, r3)
      let widthMismatches := branchWidthMismatches ctx ctxY ctxN
      if !widthMismatches.isEmpty then
        throw s!"branch width mismatch for {String.intercalate ", " widthMismatches}"
      let joins := mergeIfContexts ctx ctxY ctxN
      let yesTail := scalarMergeFlow joins.yesScalars (arrayMergeFlow joins.yesArrays .cont)
      let noTail := scalarMergeFlow joins.noScalars (arrayMergeFlow joins.noArrays .cont)
      let yesFlow := attachAtRet (attachAtCont yesFlow yesTail) joins.yesScalars joins.yesArrays
      let noFlow := attachAtRet (attachAtCont noFlow noTail) joins.noScalars joins.noArrays
      match rAfterIf with
      | .sym "}" :: r6 =>
        let flow :=
          if arrFlowAlwaysReturns yesFlow && arrFlowAlwaysReturns noFlow then
            .branch guard yesFlow noFlow
          else .ifJoin guard yesFlow noFlow .cont
        return (withBounds gBounds flow, joins.joined, r6)
      | _ =>
        let (nextFlow, ctx', r6) ← parseBlock joins.joined postToks rAfterIf knownFns
        return (withBounds gBounds (.ifJoin guard yesFlow noFlow nextFlow), ctx', r6)
    | _ => throw "expected '{' after if condition"
  | .ident calleeName :: .sym "(" :: r =>
    match knownFns.find? (·.name == calleeName) with
    | none => throw s!"unknown or forward function call '{calleeName}'"
    | some fn => do
      let (args, r1) ← parseCallArgs ctx fn.params r
      match r1 with
      | .sym ";" :: r2 =>
        let prepared ← prepareArrCall ctx fn args none
        let (next, ctx', r3) ← parseBlock prepared.ctx postToks r2 knownFns
        return (attachAtCont prepared.flow next, ctx', r3)
      | .sym "}" :: r2 =>
        let prepared ← prepareArrCall ctx fn args none
        let retFlow ← emitReturn prepared.ctx postToks (.var prepared.resultId)
        return (attachAtCont prepared.flow retFlow, prepared.ctx, r2)
      | _ => throw s!"expected ';' after call to '{calleeName}'"
  | _ =>
    let (e, r1) ← parseExpr ctx toks
    match r1 with
    | .sym "}" :: r2 =>
      let retFlow ← emitReturn ctx postToks e
      return (retFlow, ctx, r2)
    | _ => throw "unexpected statement in collection function"

private partial def parseParams (ctx : Ctx) : List Tok → Except String (List ArrParam × Ctx × List Tok)
  | .sym ")" :: r => pure ([], ctx, r)
  | .ident nm :: .sym ":" :: .sym "[" :: .ident "mut" :: .ident elem :: .sym "]" :: r => do
    match widthBits elem with
    | some b =>
      let (id, ctx') := ctx.bindArr nm b
      let r' := match r with | .sym "," :: r1 => r1 | _ => r
      let (rest, ctx'', r'') ← parseParams ctx' r'
      return ({ name := nm, bits := b, isArray := true, isMut := true, id := id } :: rest, ctx'', r'')
    | none => throw s!"unsupported slice element type '{elem}'"
  | .ident nm :: .sym ":" :: .sym "[" :: .ident elem :: .sym "]" :: r => do
    match widthBits elem with
    | some b =>
      let (id, ctx') := ctx.bindArr nm b
      let r' := match r with | .sym "," :: r1 => r1 | _ => r
      let (rest, ctx'', r'') ← parseParams ctx' r'
      return ({ name := nm, bits := b, isArray := true, isMut := false, id := id } :: rest, ctx'', r'')
    | none => throw s!"unsupported slice element type '{elem}'"
  | .ident nm :: .sym ":" :: .ident ty :: r => do
    match widthBits ty with
    | some b =>
      let (id, ctx') := ctx.bindScalar nm b
      let r' := match r with | .sym "," :: r1 => r1 | _ => r
      let (rest, ctx'', r'') ← parseParams ctx' r'
      return ({ name := nm, bits := b, isArray := false, isMut := false, id := id } :: rest, ctx'', r'')
    | none => throw s!"unsupported parameter type '{ty}'"
  | _ => throw "invalid parameter list"

private partial def parseLawClauses (ctx : Ctx) : List Tok → Except String (List ArrProp × List (List Tok) × List Tok)
  | .sym "}" :: r => pure ([], [], r)
  | .ident "when" :: r => do
    let (p, r1) ← parseProp ctx r
    let r2 := match r1 with | .sym ";" :: r' => r' | _ => r1
    let (pres, posts, r3) ← parseLawClauses ctx r2
    return (p :: pres, posts, r3)
  | .ident "always" :: r => do
    let isClauseEnd := fun t => t == .sym ";" || t == .sym "}" || t == .ident "always" || t == .ident "when"
    let clauseToks := r.takeWhile (fun t => !isClauseEnd t)
    let r1 := r.dropWhile (fun t => !isClauseEnd t)
    let r2 := match r1 with | .sym ";" :: r' => r' | _ => r1
    let (pres, posts, r3) ← parseLawClauses ctx r2
    return (pres, clauseToks :: posts, r3)
  | _ => throw "invalid law clause"

partial def parseFunctions (toks : List Tok) (knownFns : List ArrFn := []) : Except String (List ArrFn) :=
  match toks with
  | [.eof] | [] => pure []
  | .ident "pub" :: r => parseFunctions r knownFns
  | .ident "fn" :: .ident name :: .sym "(" :: r => do
    let baseCtx : Ctx := {
      nextVar := knownFns.foldl (fun n fn => max n fn.nextVar) 0,
      nextArr := knownFns.foldl (fun n fn => max n fn.nextArr) 0
    }
    let (params, ctx, r1) ← parseParams baseCtx r
    match r1 with
    | .sym "->" :: .ident retTy :: r2 =>
      match widthBits retTy with
      | some rb =>
        let (pres, postToks, r3) ← match r2 with
          | .ident "law" :: .sym "{" :: rLaw =>
            parseLawClauses ctx rLaw
          | _ => pure ([], [], r2)
        match r3 with
        | .sym "{" :: rBody =>
          let (resultId, bodyCtx) := ctx.bindScalar "result" rb
          let (rawFlow, ctxFinal, rRest) ← parseBlock bodyCtx postToks rBody knownFns
          let flow := spliceArrReturns resultId (.ret (.var resultId)) rawFlow
          let posts ← parsePostProps ctxFinal postToks
           let arrayParamResults := (params.filter (·.isArray)).map fun p =>
             (p.id, ((ctxFinal.lookupArr p.name).map Prod.fst).getD p.id)
           let scalarWidthEntries := ctxFinal.scalarWidths.eraseDups
           let arrayWidthEntries := ctxFinal.arrayWidths.eraseDups
           let widths : Aethel.PointCollections.ArrWidthCtx := {
             scalarBits := fun id => (scalarWidthEntries.find? (·.1 == id)).map Prod.snd
             arrayBits := fun id => (arrayWidthEntries.find? (·.1 == id)).map Prod.snd
           }
           let parsedFn : ArrFn := {
             name := name
             params := params
             resultBits := rb
             resultId := resultId
             nextVar := ctxFinal.nextVar
             nextArr := ctxFinal.nextArr
             arrayParamResults := arrayParamResults
             flow := flow
             preconditions := pres
             postconditions := posts
             widths := widths
             scalarCopies := (ctxFinal.scalarCopies ++ arrFlowScalarCopies flow).eraseDups
             arrayCopies := (ctxFinal.arrayCopies ++ arrFlowArrayCopies flow).eraseDups
             scalarWidthEntries := scalarWidthEntries
             arrayWidthEntries := arrayWidthEntries
           }
          let restFns ← parseFunctions rRest (knownFns ++ [parsedFn])
          return (parsedFn :: restFns)
        | _ => throw s!"expected open brace for body of '{name}'"
      | none => throw s!"unsupported return type '{retTy}'"
    | _ => throw s!"expected '->' return type for '{name}'"
  | _ :: r => parseFunctions r knownFns

partial def flowHasProp (target : ArrProp) : ArrFlow → Bool
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .arrayInit _ _ next | .arrayRead _ _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next => flowHasProp target next
  | .call _ _ _ _ _ pres posts body next =>
    target ∈ pres || target ∈ posts || flowHasProp target body || flowHasProp target next
  | .branch _ yes no => flowHasProp target yes || flowHasProp target no
  | .ifJoin _ yes no next => flowHasProp target yes || flowHasProp target no || flowHasProp target next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    flowHasProp target body || flowHasProp target next
  | .obligations goals next | .assert goals next => target ∈ goals || flowHasProp target next

def mergeWidthEntryLists (scalarEntries arrayEntries : List (Nat × Nat)) :
    Except String ArrWidthArtifact := do
  if hScalar : arrWidthEntriesAgree scalarEntries then
    if hArray : arrWidthEntriesAgree arrayEntries then
      return {
        scalarEntries := scalarEntries
        arrayEntries := arrayEntries
        scalarCompatible := arrWidthEntriesAgree_sound scalarEntries hScalar
        arrayCompatible := arrWidthEntriesAgree_sound arrayEntries hArray
      }
    else throw "conflicting array widths for a shared SSA ID"
  else throw "conflicting scalar widths for a shared SSA ID"

def mergeArrFnWidths (fns : List ArrFn) : Except String ArrWidthArtifact :=
  mergeWidthEntryLists (fns.flatMap (·.scalarWidthEntries))
    (fns.flatMap (·.arrayWidthEntries))

private def widthEntriesIncluded (global localEntries : List (Nat × Nat)) : Bool :=
  localEntries.all fun entry => global.any (fun candidate => decide (candidate = entry))

private theorem widthEntriesIncluded_sound (global localEntries : List (Nat × Nat))
    (hIncluded : widthEntriesIncluded global localEntries = true) :
    ∀ entry, entry ∈ localEntries → entry ∈ global := by
  intro entry hEntry
  have hFound := List.all_eq_true.mp hIncluded entry hEntry
  obtain ⟨candidate, hCandidate, hEq⟩ := List.any_eq_true.mp hFound
  have hSame : candidate = entry := of_decide_eq_true hEq
  simpa [hSame] using hCandidate

def functionWidthEntryEvidence (artifact : ArrWidthArtifact) (fn : ArrFn) :
    Except String (PLift
      (ArrFunctionWidthEvidence artifact fn.scalarWidthEntries fn.arrayWidthEntries)) := do
  if hScalar : widthEntriesIncluded artifact.scalarEntries fn.scalarWidthEntries then
    if hArray : widthEntriesIncluded artifact.arrayEntries fn.arrayWidthEntries then
      return ⟨{
        scalarEntriesInArtifact := by
          intro id bits hEntry
          exact widthEntriesIncluded_sound artifact.scalarEntries fn.scalarWidthEntries
            hScalar (id, bits) hEntry
        arrayEntriesInArtifact := by
          intro id bits hEntry
          exact widthEntriesIncluded_sound artifact.arrayEntries fn.arrayWidthEntries
            hArray (id, bits) hEntry
      }⟩
    else throw s!"function '{fn.name}' has array width entries absent from the global artifact"
  else throw s!"function '{fn.name}' has scalar width entries absent from the global artifact"

def widthMetadataSupported (artifact : ArrWidthArtifact) (fn : ArrFn) : Bool :=
  let widths := artifact.toCtx
  fn.params.all (fun param =>
    if param.isArray then widths.arrayBits param.id == some param.bits
    else widths.scalarBits param.id == some param.bits) &&
  widths.scalarBits fn.resultId == some fn.resultBits &&
  widthEntriesIncluded artifact.scalarEntries fn.scalarWidthEntries &&
  widthEntriesIncluded artifact.arrayEntries fn.arrayWidthEntries &&
  fn.scalarWidthEntries.all (fun (id, bits) => widths.scalarBits id == some bits) &&
  fn.arrayWidthEntries.all (fun (id, bits) => widths.arrayBits id == some bits) &&
  fn.scalarWidthEntries.all (fun (id, _) => id < fn.nextVar) &&
  fn.arrayWidthEntries.all (fun (id, _) => id < fn.nextArr) &&
  fn.scalarCopies.all (fun (dst, src) =>
    match widths.scalarBits dst, widths.scalarBits src with
    | some dstBits, some srcBits =>
        dstBits == srcBits ||
          flowHasProp (.lt (.var src) (.const (2 ^ dstBits))) fn.flow
    | some dstBits, none =>
        flowHasProp (.lt (.var src) (.const (2 ^ dstBits))) fn.flow
    | none, _ => false) &&
  fn.arrayCopies.all (fun (dst, src) =>
    match widths.arrayBits dst, widths.arrayBits src with
    | some dstBits, some srcBits => dstBits == srcBits
    | _, _ => false) &&
  fn.arrayParamResults.all (fun (param, result) =>
    match widths.arrayBits param, widths.arrayBits result with
    | some paramBits, some resultBits => paramBits == resultBits
    | _, _ => false)


end CollSource

end Aethel.PointCollections

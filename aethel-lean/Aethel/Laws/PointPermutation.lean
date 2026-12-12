import Aethel.Laws.PointCollections
import Init.Data.Array.Perm

namespace Aethel.PointCollections

open LawAutoProver PointLaws CacheLayout Core

/-- Permutation is multiset equality, so repeated values matter. -/
def checkPerm [DecidableEq α] (current old : Array α) : Bool :=
  current.toList.isPerm old.toList

theorem checkPerm_iff [DecidableEq α] (current old : Array α) :
    checkPerm current old = true ↔ current.Perm old := by
  rw [Array.perm_iff_toList_perm]
  exact List.isPerm_iff

example : checkPerm (#[1, 3, 1] : Array Nat) #[3, 1, 1] = true := by decide
example : checkPerm (#[1, 3, 1] : Array Nat) #[3, 1, 3] = false := by decide

/-- Swap only when both indices are valid. Invalid input has no successful result. -/
def checkedSwap (array : Array α) (i j : Nat) : Option (Array α) :=
  if hi : i < array.size then
    if hj : j < array.size then some (array.swap i j hi hj) else none
  else none

theorem checkedSwap_perm {array result : Array α} {i j : Nat}
    (ran : checkedSwap array i j = some result) : result.Perm array := by
  unfold checkedSwap at ran
  split at ran
  · rename_i hi
    split at ran
    · rename_i hj
      cases ran
      exact Array.swap_perm hi hj
    · contradiction
  · contradiction

theorem checkedSwap_of_provedBounds {array : Array α} {facts : List LawProp}
    {i j length : LawExpr} {env : Env}
    (lengthAgrees : length.eval env = array.size)
    (left : provePoint facts (indexGoal i length) = true)
    (right : provePoint facts (indexGoal j length) = true)
    (valid : ∀ fact ∈ facts, fact.Holds env) :
    ∃ result, checkedSwap array (i.eval env) (j.eval env) = some result ∧ result.Perm array := by
  have hi := index_sound left valid
  have hj := index_sound right valid
  rw [lengthAgrees] at hi hj
  let result := array.swap (i.eval env) (j.eval env) hi hj
  exact ⟨result, by simp [checkedSwap, hi, hj, result], Array.swap_perm hi hj⟩

def runSwaps (array : Array α) : List (Nat × Nat) → Option (Array α)
  | [] => some array
  | (i, j) :: rest => (checkedSwap array i j).bind fun next => runSwaps next rest

/-- The invariant for any finite execution consisting of validated swaps. -/
theorem runSwaps_perm {array result : Array α} {steps : List (Nat × Nat)}
    (ran : runSwaps array steps = some result) : result.Perm array := by
  induction steps generalizing array with
  | nil =>
    cases ran
    exact .refl _
  | cons step rest ih =>
    obtain ⟨next, swapped, continued⟩ := Option.bind_eq_some_iff.mp ran
    exact (ih continued).trans (checkedSwap_perm swapped)

def columnValues (table : Nat → Nat → UInt8) (length column : Nat) : Array UInt8 :=
  Array.ofFn (n := length) fun i => table i.val column

private def swapColumn (table : Nat → Nat → UInt8) (i j f : Nat) : Nat → Nat → UInt8 :=
  writeByteTable (writeByteTable table i f (table j f)) j f (table i f)

theorem swapColumn_perm (table : Nat → Nat → UInt8) {length i j : Nat} (f : Nat)
    (hi : i < length) (hj : j < length) :
    (columnValues (swapColumn table i j f) length f).Perm (columnValues table length f) := by
  let original := columnValues table length f
  have bi : i < original.size := by simpa [original, columnValues] using hi
  have bj : j < original.size := by simpa [original, columnValues] using hj
  have equal : columnValues (swapColumn table i j f) length f = original.swap i j bi bj := by
    apply Array.ext
    · simp [original, columnValues]
    · intro k _ h
      rw [Array.getElem_swap bi bj h]
      simp only [original, columnValues, Array.getElem_ofFn, swapColumn, writeByteTable, and_true]
      by_cases ki : k = i <;> by_cases kj : k = j <;> simp_all
  rw [equal]
  exact Array.swap_perm bi bj

/-- Two physical stores using the pre-swap values refine the logical swap
    for every represented layout. The selected column retains its multiset. -/
theorem physical_column_swap {state : State} {owner : OwnerId} {layout : CollectionLayout}
    {length fields i j f : Nat} {table : Nat → Nat → UInt8}
    (layoutValid : layout.Valid) (represented : ByteCollectionRep state owner layout length fields table)
    (hi : i < length) (hj : j < length) (hf : f < fields) :
    let first := state.store ⟨owner, collectionSlot layout length fields i f⟩ (table j f)
    let final := first.store ⟨owner, collectionSlot layout length fields j f⟩ (table i f)
    ByteCollectionRep final owner layout length fields (swapColumn table i j f) ∧
      (columnValues (swapColumn table i j f) length f).Perm (columnValues table length f) := by
  exact ⟨byteCollection_write_simulation layoutValid (table i f) hj hf
    (byteCollection_write_simulation layoutValid (table j f) hi hf represented),
    swapColumn_perm table f hi hj⟩

example : runSwaps (#[3, 1, 3, 2] : Array Nat) [(0, 1), (2, 3)] = some #[1, 3, 2, 3] := by decide
example : runSwaps (#[3, 1] : Array Nat) [(0, 2)] = none := by decide

/-! ## Collection Proof Source Elaborator (`admitCollectionProofSource`) -/

structure ArrParam where
  name : String
  bits : Nat
  isArray : Bool
  isMut : Bool := false
  id : Nat := 0

structure ArrFn where
  name : String
  params : List ArrParam
  resultBits : Nat
  resultId : Nat
  nextVar : Nat
  nextArr : Nat
  arrayParamResults : List (Nat × Nat)
  flow : ArrFlow
  preconditions : List ArrProp
  postconditions : List ArrProp

structure AdmittedCollection (package : PointPackage.CheckedSnapshot) where
  function : ArrFn
  functions : List ArrFn := []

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

private structure Ctx where
  scalars : List (String × Nat × Nat) := [] -- (name, current id, function-entry id)
  arrays : List (String × Nat × Nat) := [] -- (name, curId, origId)
  nextVar : Nat := 0
  nextArr : Nat := 0

private def Ctx.lookupScalar (ctx : Ctx) (name : String) : Option Nat :=
  (ctx.scalars.find? (·.1 == name)).map (·.2.1)

private def Ctx.lookupScalarOrig (ctx : Ctx) (name : String) : Option Nat :=
  (ctx.scalars.find? (·.1 == name)).map (·.2.2)

private def Ctx.lookupArr (ctx : Ctx) (name : String) : Option (Nat × Nat) :=
  (ctx.arrays.find? (·.1 == name)).map Prod.snd

private def Ctx.bindScalar (ctx : Ctx) (name : String) : Nat × Ctx :=
  let id := ctx.nextVar
  (id, { ctx with scalars := (name, id, id) :: ctx.scalars.filter (·.1 != name), nextVar := id + 1 })

private def Ctx.updateScalar (ctx : Ctx) (name : String) : Nat × Nat × Ctx :=
  match ctx.lookupScalar name, ctx.lookupScalarOrig name with
  | some curId, some origId =>
    let newId := ctx.nextVar
    (newId, curId, { ctx with
      scalars := (name, newId, origId) :: ctx.scalars.filter (·.1 != name),
      nextVar := newId + 1 })
  | _, _ => (0, 0, ctx)

private def Ctx.bindArr (ctx : Ctx) (name : String) : Nat × Ctx :=
  let id := ctx.nextArr
  (id, { ctx with arrays := (name, id, id) :: ctx.arrays, nextArr := id + 1 })

private def Ctx.updateArr (ctx : Ctx) (name : String) : Nat × Nat × Ctx :=
  match ctx.lookupArr name with
  | some (curId, origId) =>
    let newId := ctx.nextArr
    (newId, curId, { ctx with
      arrays := (name, newId, origId) :: ctx.arrays.filter (·.1 != name),
      nextArr := newId + 1 })
  | none => (0, 0, ctx)

private def widthBits : String → Option Nat
  | "u8" => some 8
  | "u16" => some 16
  | "u32" => some 32
  | _ => none

private partial def parseExpr (ctx : Ctx) (toks : List Tok) : Except String (ArrExpr × List Tok) := do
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
      current := next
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

private def mergeIfContexts (base yes no : Ctx) : IfJoinCtx := Id.run do
  let mut joined : Ctx := { base with
    nextVar := max yes.nextVar no.nextVar,
    nextArr := max yes.nextArr no.nextArr }
  let mut yesScalars := []
  let mut noScalars := []
  for (name, baseId, _) in base.scalars do
    let yesId := (yes.lookupScalar name).getD baseId
    let noId := (no.lookupScalar name).getD baseId
    if yesId != baseId || noId != baseId then
      let (joinId, _, next) := Ctx.updateScalar joined name
      joined := next
      yesScalars := yesScalars ++ [(joinId, yesId)]
      noScalars := noScalars ++ [(joinId, noId)]
  let mut yesArrays := []
  let mut noArrays := []
  for (name, baseId, _) in base.arrays do
    let yesId := (yes.lookupArr name).map Prod.fst |>.getD baseId
    let noId := (no.lookupArr name).map Prod.fst |>.getD baseId
    if yesId != baseId || noId != baseId then
      let (joinId, _, next) := Ctx.updateArr joined name
      joined := next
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
  if postToks.isEmpty then
    return withBounds bounds (.ret e)
  else
    let resId := (ctx.lookupScalar "result").getD ctx.nextVar
    let posts ← parsePostProps ctx postToks
    if e == .var resId then
      return withBounds bounds (.obligations posts (.ret e))
    else
      return withBounds bounds (.bind resId e (.obligations posts (.ret (.var resId))))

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
        | some (id, _) => pure (.array name id, r)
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

private partial def arrFlowAlwaysReturns : ArrFlow → Bool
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
        callCtx := nextCtx
        let finalId := ((fn.arrayParamResults.find? (·.1 == param.id)).map Prod.snd).getD param.id
        outputCopies := outputCopies ++ [(dstId, finalId)]
      | _ => throw "mutable array parameter requires an array argument"
  let (resultId, resultCtx) := match resultName with
    | some name => Ctx.bindScalar callCtx name
    | none =>
      let id := callCtx.nextVar
      (id, { callCtx with nextVar := id + 1 })
  let scalarBinds := (List.zip fn.params args).filterMap fun (param, arg) =>
    match param.isArray, arg with
    | false, .scalar value => some (param.id, value)
    | _, _ => none
  let arrayBinds := (List.zip fn.params args).filterMap fun (param, arg) =>
    match param.isArray, arg with
    | true, .array _ id => some (param.id, id)
    | _, _ => none
  let paramBounds := (fn.params.filter (!·.isArray)).map fun p =>
    ArrProp.le (.var p.id) (.const (2 ^ p.bits - 1))
  let preconditions := instantiateArrCallFacts scalarBinds arrayBinds (paramBounds ++ fn.preconditions)
  let arrayLengthPosts : List ArrProp := (fn.params.filter (fun p => p.isArray && p.isMut)).map fun p =>
    let finalId := ((fn.arrayParamResults.find? (·.1 == p.id)).map Prod.snd).getD p.id
    ArrProp.eq (.arrLen finalId) (.arrLen p.id)
  let contractPosts := fn.postconditions ++ arrayLengthPosts
  let postconditions := instantiateArrCallPosts fn.resultId resultId
    scalarBinds arrayBinds outputCopies contractPosts
  let callFlow := ArrFlow.call fn.name scalarBinds arrayBinds resultId outputCopies
    preconditions postconditions fn.flow .cont
  let argBounds := args.flatMap fun
    | .scalar value => exprBounds value
    | .array _ _ => []
  return ⟨withBounds argBounds callFlow, resultCtx, argBounds, resultId⟩

private partial def parseBlock (ctx : Ctx) (postToks : List (List Tok)) (toks : List Tok)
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
      let (arrId, ctx') := ctx.bindArr nm
      let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
      let bounds := elems.flatMap exprBounds
      return (withBounds bounds (.arrayInit arrId elems next), ctx'', r3)
    | _ => throw "expected ';' after array literal"
  | .ident "let" :: .ident nm :: .sym "=" :: .sym "[" :: r =>
    let (elems, r1) ← parseExprList ctx r
    match r1 with
    | .sym ";" :: r2 =>
      let (arrId, ctx') := ctx.bindArr nm
      let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
      let bounds := elems.flatMap exprBounds
      return (withBounds bounds (.arrayInit arrId elems next), ctx'', r3)
    | _ => throw "expected ';' after array literal"
  | .ident "let" :: .ident "mut" :: .ident nm :: .sym ":" :: _ :: .sym "=" :: r =>
    let (e, r1) ← parseExpr ctx r
    match r1 with
    | .sym ";" :: r2 =>
      let (id, ctx') := ctx.bindScalar nm
      let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
      return (withBounds (exprBounds e) (.bind id e next), ctx'', r3)
    | _ => throw "expected ';' after let"
  | .ident "let" :: .ident nm :: .sym ":" :: _ :: .sym "=" :: r =>
    let (e, r1) ← parseExpr ctx r
    match r1 with
    | .sym ";" :: r2 =>
      let (id, ctx') := ctx.bindScalar nm
      let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
      return (withBounds (exprBounds e) (.bind id e next), ctx'', r3)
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
          let (dstId, ctx') := ctx.bindScalar nm
          let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
          return (withBounds (exprBounds idx) (.arrayRead dstId arrId idx next), ctx'', r3)
        | _ => throw "expected '];' after array read"
      | none => throw s!"unknown array '{arrNm}'"
    | _ =>
      let (e, r1) ← parseExpr ctx r
      match r1 with
      | .sym ";" :: r2 =>
        let (id, ctx') := ctx.bindScalar nm
        let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
        return (withBounds (exprBounds e) (.bind id e next), ctx'', r3)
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
    | some _ =>
      let (e, r1) ← parseExpr ctx r
      match r1 with
      | .sym ";" :: r2 =>
        let (newId, _, ctx') := Ctx.updateScalar ctx nm
        let (next, ctx'', r3) ← parseBlock ctx' postToks r2 knownFns
        return (withBounds (exprBounds e) (.bind newId e next), ctx'', r3)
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
          let (dstId, srcId, ctx') := ctx.updateArr arrNm
          let (next, ctx'', r5) ← parseBlock ctx' postToks r4 knownFns
          return (withBounds (exprBounds idx ++ exprBounds val) (.arrayWrite dstId srcId idx val next), ctx'', r5)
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
          let (nf, cn, r5) ← parseBlock ctx postToks r4 knownFns
          pure (nf, cn, r5)
        | _ => pure (.cont, ctx, r3)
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
        let retFlow ← emitReturn ctx postToks (.var prepared.resultId)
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
      let (id, ctx') := ctx.bindArr nm
      let r' := match r with | .sym "," :: r1 => r1 | _ => r
      let (rest, ctx'', r'') ← parseParams ctx' r'
      return ({ name := nm, bits := b, isArray := true, isMut := true, id := id } :: rest, ctx'', r'')
    | none => throw s!"unsupported slice element type '{elem}'"
  | .ident nm :: .sym ":" :: .sym "[" :: .ident elem :: .sym "]" :: r => do
    match widthBits elem with
    | some b =>
      let (id, ctx') := ctx.bindArr nm
      let r' := match r with | .sym "," :: r1 => r1 | _ => r
      let (rest, ctx'', r'') ← parseParams ctx' r'
      return ({ name := nm, bits := b, isArray := true, isMut := false, id := id } :: rest, ctx'', r'')
    | none => throw s!"unsupported slice element type '{elem}'"
  | .ident nm :: .sym ":" :: .ident ty :: r => do
    match widthBits ty with
    | some b =>
      let (id, ctx') := ctx.bindScalar nm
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

private partial def parseFunctions (toks : List Tok) (knownFns : List ArrFn := []) : Except String (List ArrFn) :=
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
          let (resultId, bodyCtx) := ctx.bindScalar "result"
          let (rawFlow, ctxFinal, rRest) ← parseBlock bodyCtx postToks rBody knownFns
          let flow := spliceArrReturns resultId (.ret (.var resultId)) rawFlow
          let posts ← parsePostProps ctxFinal postToks
          let arrayParamResults := (params.filter (·.isArray)).map fun p =>
            (p.id, ((ctxFinal.lookupArr p.name).map Prod.fst).getD p.id)
          let parsedFn := ArrFn.mk name params rb resultId ctxFinal.nextVar ctxFinal.nextArr
            arrayParamResults flow pres posts
          let restFns ← parseFunctions rRest (knownFns ++ [parsedFn])
          return (parsedFn :: restFns)
        | _ => throw s!"expected open brace for body of '{name}'"
      | none => throw s!"unsupported return type '{retTy}'"
    | _ => throw s!"expected '->' return type for '{name}'"
  | _ :: r => parseFunctions r knownFns

#guard match parseExpr {} (tokenize "10 - 3 - 2") with
  | .ok (.sub (.sub (.const 10) (.const 3)) (.const 2), [.eof]) => true
  | _ => false

#guard match parseExpr {} (tokenize "1 + 2 + 3") with
  | .ok (.add (.add (.const 1) (.const 2)) (.const 3), [.eof]) => true
  | _ => false

#guard match parseExpr {} (tokenize "min(8 * 2, max(5, 3))") with
  | .ok (.min (.mulConst 2 (.const 8)) (.max (.const 5) (.const 3)), [.eof]) => true
  | _ => false

private def scalarOriginCtx : Ctx :=
  let (_, ctx₁) := Ctx.bindScalar {} "x"
  let (_, _, ctx₂) := Ctx.updateScalar ctx₁ "x"
  ctx₂

#guard match parseExpr scalarOriginCtx (tokenize "old(x)") with
  | .ok (.var 0, [.eof]) => true
  | _ => false

private def arrayOriginCtx : Ctx :=
  let (_, ctx₁) := Ctx.bindArr {} "arr"
  let (_, _, ctx₂) := Ctx.updateArr ctx₁ "arr"
  let (_, ctx₃) := Ctx.bindScalar ctx₂ "i"
  ctx₃

#guard match parseExpr arrayOriginCtx (tokenize "old(arr)[i]") with
  | .ok (.select (.var 0) (.var 0), [.eof]) => true
  | _ => false

#guard match parseBlock scalarOriginCtx [] (tokenize "x = x + 1; }") with
  | .ok (.bind 2 (.add (.var 1) (.const 1)) .cont, ctx, [.eof]) =>
    ctx.lookupScalar "x" == some 2 && ctx.lookupScalarOrig "x" == some 0
  | _ => false

#guard match parseBlock scalarOriginCtx []
    (tokenize "if x > 0 { x = 1; } else { x = 2; } x = x + 3; }") with
  | .ok (.ifJoin _ (.bind 2 _ (.bind 3 (.var 2) .cont))
      (.bind 2 _ (.bind 3 (.var 2) .cont))
      (.bind 4 (.add (.var 3) (.const 3)) .cont), ctx, [.eof]) =>
    ctx.lookupScalar "x" == some 4 && ctx.lookupScalarOrig "x" == some 0
  | _ => false

#guard match parseBlock scalarOriginCtx []
    (tokenize "for i in 0..3 invariant { always x <= i; } { x = x + 1; } x = x + 1; }") with
  | .ok (.bind 2 (.var 1) (.forRange 3 _ _ [.le (.var 2) (.var 3)]
      (.bind 4 _ .cont) [(2, .var 4)] [] (.bind 5 _ .cont)), ctx, [.eof]) =>
    ctx.lookupScalar "x" == some 5 && ctx.lookupScalarOrig "x" == some 0
  | _ => false

#guard match parseBlock scalarOriginCtx []
    (tokenize "while x > 0 invariant { always x <= old(x); } decreases x { x = x - 1; } x = x + 1; }") with
  | .ok (.bind 2 (.var 1) (.whileLoop _ _ _ (.bind 3 _ .cont) [(2, .var 3)] [] (.bind 4 _ .cont)), ctx, [.eof]) =>
    ctx.lookupScalar "x" == some 4 && ctx.lookupScalarOrig "x" == some 0
  | _ => false

#guard match parseFunctions (tokenize "fn inc(x: u8) -> u8 law { when x > 0; always result > 0; } { return x; }") with
  | .ok [fn] => fn.preconditions.length == 1 && fn.postconditions.length == 1
  | _ => false

private partial def flowHasCall : ArrFlow → Bool
  | .call _ _ _ _ _ _ _ _ _ => true
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next
  | .arrayCopy _ _ next => flowHasCall next
  | .branch _ yes no => flowHasCall yes || flowHasCall no
  | .ifJoin _ yes no next => flowHasCall yes || flowHasCall no || flowHasCall next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    flowHasCall body || flowHasCall next

#guard match parseFunctions (tokenize
    "fn id(x: u8) -> u8 { return x; } fn main() -> u8 { let y = id(4); return y; }") with
  | .ok [_, main] => flowHasCall main.flow
  | _ => false

private partial def flowHasProp (target : ArrProp) : ArrFlow → Bool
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

private def callArrayOutputs (callee : String) : ArrFlow → List (Nat × Nat)
  | .ret _ | .cont | .unreachable => []
  | .call name _ _ _ outputs _ _ body next =>
    (if name == callee then outputs else []) ++
      callArrayOutputs callee body ++ callArrayOutputs callee next
  | .bind _ _ next | .arrayInit _ _ next | .arrayRead _ _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next
  | .obligations _ next | .assert _ next => callArrayOutputs callee next
  | .branch _ yes no => callArrayOutputs callee yes ++ callArrayOutputs callee no
  | .ifJoin _ yes no next =>
    callArrayOutputs callee yes ++ callArrayOutputs callee no ++ callArrayOutputs callee next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    callArrayOutputs callee body ++ callArrayOutputs callee next

private def flowHasLoopCallCopyBack (isFor : Bool) (callee : String)
    (finalParamId callerCarrierId : Nat) : ArrFlow → Bool
  | .ret _ | .cont | .unreachable => false
  | .whileLoop _ _ _ body _ updates next =>
    ((!isFor) && (callArrayOutputs callee body).any fun (dst, src) =>
      src == finalParamId &&
        updates.any (fun (carrier, updated) => carrier == callerCarrierId && updated == dst)) ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId body ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId next
  | .forRange _ _ _ _ body _ updates next =>
    (isFor && (callArrayOutputs callee body).any fun (dst, src) =>
      src == finalParamId &&
        updates.any (fun (carrier, updated) => carrier == callerCarrierId && updated == dst)) ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId body ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId next
  | .bind _ _ next | .arrayInit _ _ next | .arrayRead _ _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next
  | .obligations _ next | .assert _ next =>
    flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId next
  | .call _ _ _ _ _ _ _ body next =>
    flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId body ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId next
  | .branch _ yes no =>
    flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId yes ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId no
  | .ifJoin _ yes no next =>
    flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId yes ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId no ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId next

private def flowHasForArrayCarriers (carrierIds : List Nat) : ArrFlow → Bool
  | .ret _ | .cont | .unreachable => false
  | .forRange _ _ _ _ body _ updates next =>
    carrierIds.all (fun carrierId => updates.any (fun (dst, _) => dst == carrierId)) ||
      flowHasForArrayCarriers carrierIds body ||
      flowHasForArrayCarriers carrierIds next
  | .whileLoop _ _ _ body _ _ next =>
    flowHasForArrayCarriers carrierIds body || flowHasForArrayCarriers carrierIds next
  | .bind _ _ next | .arrayInit _ _ next | .arrayRead _ _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next
  | .obligations _ next | .assert _ next =>
    flowHasForArrayCarriers carrierIds next
  | .call _ _ _ _ _ _ _ body next =>
    flowHasForArrayCarriers carrierIds body || flowHasForArrayCarriers carrierIds next
  | .branch _ yes no =>
    flowHasForArrayCarriers carrierIds yes || flowHasForArrayCarriers carrierIds no
  | .ifJoin _ yes no next =>
    flowHasForArrayCarriers carrierIds yes || flowHasForArrayCarriers carrierIds no ||
      flowHasForArrayCarriers carrierIds next

private def loopArrayUpdateCount : ArrFlow → Nat
  | .ret _ | .cont | .unreachable => 0
  | .whileLoop _ _ _ body _ updates next =>
    updates.length + loopArrayUpdateCount body + loopArrayUpdateCount next
  | .forRange _ _ _ _ body _ updates next =>
    updates.length + loopArrayUpdateCount body + loopArrayUpdateCount next
  | .bind _ _ next | .arrayInit _ _ next | .arrayRead _ _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next
  | .obligations _ next | .assert _ next =>
    loopArrayUpdateCount next
  | .call _ _ _ _ _ _ _ body next =>
    loopArrayUpdateCount body + loopArrayUpdateCount next
  | .branch _ yes no => loopArrayUpdateCount yes + loopArrayUpdateCount no
  | .ifJoin _ yes no next =>
    loopArrayUpdateCount yes + loopArrayUpdateCount no + loopArrayUpdateCount next

private def flowHasArrayWriteFrom (arrayId : Nat) : ArrFlow → Bool
  | .arrayWrite _ src _ _ next =>
    src == arrayId || flowHasArrayWriteFrom arrayId next
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .arrayInit _ _ next | .arrayRead _ _ _ next
  | .arraySwap _ _ _ _ next | .arrayCopy _ _ next | .obligations _ next | .assert _ next =>
    flowHasArrayWriteFrom arrayId next
  | .call _ _ _ _ _ _ _ body next =>
    flowHasArrayWriteFrom arrayId body || flowHasArrayWriteFrom arrayId next
  | .branch _ yes no =>
    flowHasArrayWriteFrom arrayId yes || flowHasArrayWriteFrom arrayId no
  | .ifJoin _ yes no next =>
    flowHasArrayWriteFrom arrayId yes || flowHasArrayWriteFrom arrayId no ||
      flowHasArrayWriteFrom arrayId next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    flowHasArrayWriteFrom arrayId body || flowHasArrayWriteFrom arrayId next

private partial def flowHasReturningBranchArrayWriteFrom (arrayId : Nat) : ArrFlow → Bool
  | .branch _ yes no =>
    (flowHasArrayWriteFrom arrayId yes && arrFlowAlwaysReturns yes) ||
      (flowHasArrayWriteFrom arrayId no && arrFlowAlwaysReturns no) ||
      flowHasReturningBranchArrayWriteFrom arrayId yes ||
      flowHasReturningBranchArrayWriteFrom arrayId no
  | .ifJoin _ yes no next =>
    (flowHasArrayWriteFrom arrayId yes && arrFlowAlwaysReturns yes) ||
      (flowHasArrayWriteFrom arrayId no && arrFlowAlwaysReturns no) ||
      flowHasReturningBranchArrayWriteFrom arrayId yes ||
      flowHasReturningBranchArrayWriteFrom arrayId no ||
      flowHasReturningBranchArrayWriteFrom arrayId next
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next
  | .arrayCopy _ _ next =>
    flowHasReturningBranchArrayWriteFrom arrayId next
  | .call _ _ _ _ _ _ _ body next =>
    flowHasReturningBranchArrayWriteFrom arrayId body ||
      flowHasReturningBranchArrayWriteFrom arrayId next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    flowHasReturningBranchArrayWriteFrom arrayId body ||
      flowHasReturningBranchArrayWriteFrom arrayId next

private partial def flowHasArrayCopy (dst src : Nat) : ArrFlow → Bool
  | .arrayCopy d s next => (d == dst && s == src) || flowHasArrayCopy dst src next
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next =>
    flowHasArrayCopy dst src next
  | .call _ _ _ _ outputs _ _ body next =>
    (outputs.any fun (d, s) => d == dst && s == src) ||
      flowHasArrayCopy dst src body || flowHasArrayCopy dst src next
  | .branch _ yes no => flowHasArrayCopy dst src yes || flowHasArrayCopy dst src no
  | .ifJoin _ yes no next =>
    flowHasArrayCopy dst src yes || flowHasArrayCopy dst src no || flowHasArrayCopy dst src next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    flowHasArrayCopy dst src body || flowHasArrayCopy dst src next

#guard match parseFunctions (tokenize
    "fn inc(x: u8) -> u8 law { when x > 0; always result > 0; } { return x; } fn main() -> u8 { let r = inc(1); return r; }") with
  | .ok [_, main] =>
    flowHasProp (.lt (.const 0) (.const 1)) main.flow &&
      flowHasProp (.lt (.const 0) (.var 3)) main.flow
  | _ => false

#guard match parseFunctions (tokenize
    "fn inc(x: u8) -> u8 law { when x > 0; always result > 0; } { return x; } fn main() -> u8 { let r = inc(1); return r; }") with
  | .ok [_, main] =>
    !(flowHasProp (.lt (.const 0) (.const 0)) main.flow)
  | _ => false

#guard match parseFunctions (tokenize
    "fn inc(x: u8) -> u8 law { when x > 0; always result > 0; } { return x; } fn main() -> u8 { let r = inc(0); return r; }") with
  | .ok [_, main] =>
    flowHasProp (.lt (.const 0) (.const 0)) main.flow
  | _ => false

#guard match parseFunctions (tokenize
    "fn read_only_for(arr: [u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { if arr[i] == 0 { return i; } } arr.len }") with
  | .ok [fn] => fn.arrayParamResults.length == 1 &&
      fn.arrayParamResults.all (fun (paramId, finalId) => paramId == finalId)
  | _ => false

#guard match parseFunctions (tokenize
    "fn read_only_while(arr: [u8]) -> u32 law { always result <= arr.len } { while arr.len > 0 invariant { always 0 <= arr.len } decreases arr.len { if arr[0] == 0 { return 0; } } arr.len }") with
  | .ok [fn] => fn.arrayParamResults.length == 1 &&
      fn.arrayParamResults.all (fun (paramId, finalId) => paramId == finalId)
  | _ => false

#guard match parseFunctions (tokenize
    "fn write_for(arr: [mut u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { arr[i] = 1; } return 0; }") with
  | .ok [fn] => fn.arrayParamResults.length == 1 &&
      fn.arrayParamResults.any (fun (paramId, finalId) => paramId != finalId)
  | _ => false

#guard match parseFunctions (tokenize
    "fn write_while(arr: [mut u8]) -> u32 law { always result <= arr.len } { while arr.len > 0 invariant { always 0 <= arr.len } decreases arr.len { arr[0] = 1; } return 0; }") with
  | .ok [fn] => fn.arrayParamResults.length == 1 &&
      fn.arrayParamResults.any (fun (paramId, finalId) => paramId != finalId)
  | _ => false

#guard match parseFunctions (tokenize
    "fn swap_in_for(arr: [mut u8], i: u32, j: u32) -> u32 law { always perm(arr, old(arr)) } { for k in 0..arr.len { swap(arr, i, j); } return 0; }") with
  | .ok [fn] => fn.arrayParamResults.length == 1 &&
      fn.arrayParamResults.any (fun (paramId, finalId) => paramId != finalId)
  | _ => false

#guard match parseFunctions (tokenize
    "fn multi_write(arr: [mut u8], other: [mut u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { arr[i] = i; other[i] = i + 1; } return 0; }") with
  | .ok [fn] =>
    fn.arrayParamResults.length == 2 &&
      fn.arrayParamResults.all (fun (paramId, finalId) => paramId != finalId) &&
      (fn.arrayParamResults.map Prod.snd).eraseDups.length == 2 &&
      flowHasForArrayCarriers (fn.arrayParamResults.map Prod.snd) fn.flow
  | _ => false

#guard match parseFunctions (tokenize
    "fn nested_outer(arr: [mut u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { for j in 0..i { arr[j] = 0; } } return 0; }") with
  | .ok [fn] => fn.arrayParamResults.length == 1 &&
      fn.arrayParamResults.any (fun (paramId, finalId) => paramId != finalId)
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(values: [mut u8]) -> u8 { values[0] = 1; return 0; } fn caller(data: [mut u8]) -> u8 { for n in 0..data.len { set_first(data); } return 0; }") with
  | .ok [helper, caller] =>
    match helper.arrayParamResults, caller.arrayParamResults with
    | [(paramId, finalId)], [(callerParamId, carrierId)] =>
      paramId != finalId && callerParamId != carrierId &&
        flowHasLoopCallCopyBack true helper.name finalId carrierId caller.flow
    | _, _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(values: [mut u8]) -> u8 { values[0] = 1; return 0; } fn caller(data: [mut u8]) -> u8 { while data.len > 0 invariant { always 0 <= data.len } decreases data.len { set_first(data); } return 0; }") with
  | .ok [helper, caller] =>
    match helper.arrayParamResults, caller.arrayParamResults with
    | [(paramId, finalId)], [(callerParamId, carrierId)] =>
      paramId != finalId && callerParamId != carrierId &&
        flowHasLoopCallCopyBack false helper.name finalId carrierId caller.flow
    | _, _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn branch_return_write(arr: [mut u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { if arr[i] == 0 { arr[i] = 1; return 0; } } return 0; }") with
  | .ok [fn] =>
    match fn.arrayParamResults with
    | [(paramId, carrierId)] =>
      paramId != carrierId && flowHasReturningBranchArrayWriteFrom carrierId fn.flow
    | _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn branch_return_write_while(arr: [mut u8]) -> u32 law { always result <= arr.len } { while arr.len > 0 invariant { always 0 <= arr.len } decreases arr.len { if arr[0] == 0 { arr[0] = 1; return 0; } } return 0; }") with
  | .ok [fn] =>
    match fn.arrayParamResults with
    | [(paramId, carrierId)] =>
      paramId != carrierId && flowHasReturningBranchArrayWriteFrom carrierId fn.flow
    | _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(values: [mut u8]) -> u8 { values[0] = 1; return 0; } fn direct_and_helper(data: [mut u8]) -> u8 { for n in 0..data.len { data[n] = 2; set_first(data); } return 0; }") with
  | .ok [helper, caller] =>
    match helper.arrayParamResults, caller.arrayParamResults with
    | [(paramId, finalId)], [(callerParamId, carrierId)] =>
      paramId != finalId && callerParamId != carrierId &&
        loopArrayUpdateCount caller.flow == 1 &&
        flowHasArrayWriteFrom carrierId caller.flow &&
        flowHasLoopCallCopyBack true helper.name finalId carrierId caller.flow &&
        flowHasArrayCopy carrierId callerParamId caller.flow
    | _, _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(values: [mut u8]) -> u8 { values[0] = 1; return 0; } fn direct_and_helper_while(data: [mut u8]) -> u8 { while data.len > 0 invariant { always 0 <= data.len } decreases data.len { data[0] = 2; set_first(data); } return 0; }") with
  | .ok [helper, caller] =>
    match helper.arrayParamResults, caller.arrayParamResults with
    | [(paramId, finalId)], [(callerParamId, carrierId)] =>
      paramId != finalId && callerParamId != carrierId &&
        loopArrayUpdateCount caller.flow == 1 &&
        flowHasArrayWriteFrom carrierId caller.flow &&
        flowHasLoopCallCopyBack false helper.name finalId carrierId caller.flow &&
        flowHasArrayCopy carrierId callerParamId caller.flow
    | _, _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn repeated_write(arr: [mut u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { arr[i] = 1; arr[i] = 2; } return 0; }") with
  | .ok [fn] =>
    match fn.arrayParamResults with
    | [(paramId, carrierId)] =>
      paramId != carrierId && loopArrayUpdateCount fn.flow == 1
    | _ => false
  | _ => false

private partial def flowHasArrayRead (dst arr : Nat) : ArrFlow → Bool
  | .arrayRead d a _ next => (d == dst && a == arr) || flowHasArrayRead dst arr next
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next =>
    flowHasArrayRead dst arr next
  | .call _ _ _ _ _ _ _ body next => flowHasArrayRead dst arr body || flowHasArrayRead dst arr next
  | .branch _ yes no => flowHasArrayRead dst arr yes || flowHasArrayRead dst arr no
  | .ifJoin _ yes no next =>
    flowHasArrayRead dst arr yes || flowHasArrayRead dst arr no || flowHasArrayRead dst arr next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    flowHasArrayRead dst arr body || flowHasArrayRead dst arr next

private partial def flowHasArrayUpdate (dst src : Nat) : ArrFlow → Bool
  | .whileLoop _ _ _ body _ updates next =>
    (dst, src) ∈ updates || flowHasArrayUpdate dst src body || flowHasArrayUpdate dst src next
  | .forRange _ _ _ _ body _ updates next =>
    (dst, src) ∈ updates || flowHasArrayUpdate dst src body || flowHasArrayUpdate dst src next
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next
  | .arrayCopy _ _ next => flowHasArrayUpdate dst src next
  | .call _ _ _ _ _ _ _ body next => flowHasArrayUpdate dst src body || flowHasArrayUpdate dst src next
  | .branch _ yes no => flowHasArrayUpdate dst src yes || flowHasArrayUpdate dst src no
  | .ifJoin _ yes no next =>
    flowHasArrayUpdate dst src yes || flowHasArrayUpdate dst src no || flowHasArrayUpdate dst src next

#guard match parseFunctions (tokenize
    "fn mutate(arr: [mut u8]) -> u8 { for i in 0..arr.len { arr[i] = 1; } return 0; }") with
  | .ok [fn] => flowHasArrayCopy 1 0 fn.flow && flowHasArrayUpdate 1 2 fn.flow
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(arr: [mut u8]) -> u8 law { when arr.len > 0; always arr[0] == 7; } { arr[0] = 7; return 0; } fn main() -> u8 { let mut data = [1]; set_first(data); let value = data[0]; return value; }") with
  | .ok [_, main] => flowHasArrayCopy 3 1 main.flow && flowHasArrayRead 3 3 main.flow
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(arr: [mut u8]) -> u8 law { when arr.len > 0; always arr[0] == 7; } { arr[0] = 7; return 0; } fn main() -> u8 { let mut data = [1]; set_first(data); let value = data[0]; return value; }") with
  | .ok [_, main] =>
    flowHasProp (.lt (.const 0) (.arrLen 2)) main.flow
  | _ => false

end CollSource

def admitCollectionProofSource (package : PointPackage.CheckedSnapshot) :
    Except String (AdmittedCollection package) := do
  let entrySrc := match package.snapshot.modules.find? (·.key == package.snapshot.entry) with
    | some m => m.source
    | none => ""
  let fns ← CollSource.parseFunctions (CollSource.tokenize entrySrc)
  match fns with
  | [] => throw "no functions found in collection proof source"
  | headFn :: _ =>
    let mut certs : List ArrFunctionCertificate := []
    for f in fns do
      let scalarParams := f.params.filter (!·.isArray)
      let paramNames := scalarParams.map (·.name)
      let paramWidths := scalarParams.map (·.bits)
      let paramBounds := scalarParams.map fun p =>
        ArrProp.le (.var p.id) (.const (2 ^ p.bits - 1))
      let arrayLengthPosts : List ArrProp := (f.params.filter (fun p => p.isArray && p.isMut)).map fun p =>
        let finalId := ((f.arrayParamResults.find? (·.1 == p.id)).map Prod.snd).getD p.id
        ArrProp.eq (.arrLen finalId) (.arrLen p.id)
      let contractPosts := f.postconditions ++ arrayLengthPosts
      let retEnsures := fun (_ : ArrExpr) => contractPosts
      let facts := paramBounds ++ f.preconditions
      let ⟨out, accepted⟩ ← f.flow.checkBlockWith certs paramNames paramWidths retEnsures facts
      match hOut : out with
      | some _ => throw s!"function '{f.name}' may continue without returning"
      | none =>
        have accepted' : ArrAccepted (fun _ => contractPosts) facts f.flow none := by
          simpa [retEnsures] using (hOut ▸ accepted)
        certs := certs ++ [⟨f.name, scalarParams.map (·.id),
          (f.params.filter (·.isArray)).map (·.id), f.arrayParamResults,
          f.resultId, f.preconditions, contractPosts, facts, f.flow, none,
          accepted',
          fun fuel st hValid => accepted'.safe_and_cont fuel st hValid,
          fun fuel st st' result hValid hRun =>
            accepted'.return_posts fuel st st' result hValid hRun⟩]
    let mainFn := (fns.find? (·.name == "main")).getD headFn
    return ⟨mainFn, fns⟩

end Aethel.PointCollections

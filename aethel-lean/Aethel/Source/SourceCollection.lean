import Aethel.Borrow.LinearIndexSolver
import Aethel.Source.SourceVerification
import Aethel.Borrow.IndexedBorrow
import Aethel.Layout.DynamicMemory
import Aethel.Laws.PointCollections

namespace Aethel.SourceVerification

open Core Functional Structured CacheLayout Lean

/-- A proof about the actual index term and current collection length removes
    the unreachable arm from the modeled access, for any supported layout. -/
theorem collectionDispatch_of_provedIndex
    (collection : ByteCollection) (index : Term ctx .byte)
    (field : Fin collection.fields) (body : HandleId → Code ctx)
    {env : Env ctx} {state final : State} {trace : Program}
    (facts : List LawAutoProver.LawProp) (logical : PointLaws.Env)
    (indexExpr lengthExpr : LawAutoProver.LawExpr)
    (indexAgrees : indexExpr.eval logical = (index.eval env : UInt8).toNat)
    (lengthAgrees : lengthExpr.eval logical = collection.length)
    (valid : ∀ fact ∈ facts, fact.Holds logical)
    (accepted : PointLaws.provePoint facts (PointCollections.indexGoal indexExpr lengthExpr) = true) :
    Executes env state (collection.dispatch index field body) trace final ↔
      Executes env state (body (collection.cellOffset (index.eval env : UInt8).toNat field)) trace final := by
  have within := PointCollections.index_sound accepted valid
  rw [indexAgrees, lengthAgrees] at within
  rw [collection.dispatch_correct]
  exact ⟨And.right, fun ran => ⟨within, ran⟩⟩

deriving instance ToJson, FromJson for CollectionLayout

structure SliceSummand where
  operand : ByteOperand String
  scale : Option UInt8 := none
  deriving Repr, DecidableEq, ToJson, FromJson

structure SliceEndpoint where
  first : SliceSummand
  rest : List SliceSummand := []
  deriving Repr, DecidableEq

private structure SimpleSliceEndpoint where
  base : ByteOperand String
  offset : Option UInt8
  deriving ToJson, FromJson

instance : ToJson SliceEndpoint where
  toJson endpoint :=
    match endpoint.first.scale, endpoint.rest with
    | none, [] => toJson (⟨endpoint.first.operand, none⟩ : SimpleSliceEndpoint)
    | none, [⟨.literal offset, none⟩] =>
      toJson (⟨endpoint.first.operand, some offset⟩ : SimpleSliceEndpoint)
    | _, _ => Json.mkObj [("first", toJson endpoint.first), ("rest", toJson endpoint.rest)]

instance : FromJson SliceEndpoint where
  fromJson? value :=
    match fromJson? (α := SimpleSliceEndpoint) value with
    | .ok simple =>
      .ok ⟨⟨simple.base, none⟩, simple.offset.toList.map (fun offset => ⟨.literal offset, none⟩)⟩
    | .error _ => do
      let first ← value.getObjValAs? SliceSummand "first"
      let rest ← value.getObjValAs? (List SliceSummand) "rest"
      return ⟨first, rest⟩

inductive CollectionPlace where
  | cell (root : String) (index : ByteOperand String) (field : String)
  | slice (root : String) (first stop : SliceEndpoint)
  | binding (name : String)
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CollectionBlock where
  | done
  | letByte (name : String) (value : ByteOperand CollectionPlace) (next : CollectionBlock)
  | assign (place : CollectionPlace) (value : ByteOperand CollectionPlace) (next : CollectionBlock)
  | branch (left : ByteOperand String) (comparison : Comparison) (right : ByteOperand String)
      (yes no next : CollectionBlock)
  | callback (body next : CollectionBlock)
  | push (root : String) (row : List UInt8) (next : CollectionBlock)
  | view (mode : AccessMode) (name : String) (place : CollectionPlace) (body next : CollectionBlock)
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CollectionInitializer where
  | fixed (rows : List (List UInt8))
  | vector (capacity : UInt8)
  deriving Repr, DecidableEq, ToJson, FromJson

def currentCollectionMIRVersion : Nat := 18

structure CollectionMIR where
  version : Nat
  layout : CollectionLayout
  record : String
  root : String
  fields : List String
  initial : CollectionInitializer
  body : CollectionBlock
  result : CollectionPlace
  deriving Repr, DecidableEq, ToJson, FromJson

private def identifierTokens (name : String) : Tokens := [name]

private def SliceSummand.tokens (summand : SliceSummand) : Tokens :=
  summand.operand.tokens identifierTokens ++
    match summand.scale with
    | none => []
    | some scale => ["*"] ++ (ByteOperand.literal scale).tokens identifierTokens

private def SliceEndpoint.tokens (endpoint : SliceEndpoint) : Tokens :=
  endpoint.first.tokens ++ endpoint.rest.flatMap (fun term => ["+"] ++ term.tokens)

private def CollectionPlace.tokens : CollectionPlace → Tokens
  | .cell root index field => [root, "["] ++ index.tokens identifierTokens ++ ["]", ".", field]
  | .slice root first stop => [root, "["] ++ first.tokens ++ [".."] ++ stop.tokens ++ ["]"]
  | .binding name => [name]

private def CollectionBlock.tokens (record : String) (fields : List String) : CollectionBlock → Tokens
  | .done => []
  | .letByte name value next =>
    ["let", name, "="] ++ value.tokens CollectionPlace.tokens ++ [";"] ++ next.tokens record fields
  | .assign place value next =>
    place.tokens ++ ["="] ++ value.tokens CollectionPlace.tokens ++ [";"] ++ next.tokens record fields
  | .branch left compare right yes no next =>
    ["if"] ++ left.tokens identifierTokens ++ [comparisonToken compare] ++ right.tokens identifierTokens ++
      ["{"] ++ yes.tokens record fields ++ ["}", "else", "{"] ++ no.tokens record fields ++ ["}", ";"] ++
      next.tokens record fields
  | .callback body next =>
    ["(", "fn", "(", ")", "{"] ++ body.tokens record fields ++ ["}", ")", "(", ")", ";"] ++
      next.tokens record fields
  | .push root row next =>
    ["vec", ".", "push", "(", root, ","] ++ recordLiteralTokens record (fields.zip row) ++
      [")", ";"] ++ next.tokens record fields
  | .view mode name place body next =>
    ["view", modeToken mode, name, "="] ++ place.tokens ++ ["{"] ++ body.tokens record fields ++
      ["}", ";"] ++ next.tokens record fields

private def collectionLayoutTokens : CollectionLayout → Tokens
  | .aos => ["@layout", "(", "aos", ")"]
  | .soa => ["@layout", "(", "soa", ")"]
  | .aosoa width => ["@layout", "(", "aosoa", "(", toString width, ")", ")"]

def CollectionMIR.tokens (source : CollectionMIR) : Tokens :=
  let (imports, initial) := match source.initial with
    | .fixed rows =>
      ([], ["Collection", "(", source.record, ")", "=", "["] ++
        rows.flatMap (fun row => recordLiteralTokens source.record (source.fields.zip row) ++ [","]) ++ ["]"])
    | .vector capacity =>
      (["import", "std/vec", ";"],
        ["Vec", "(", source.record, ")", "=", "vec", ".", "with_capacity", "(", toString capacity, ")"])
  collectionLayoutTokens source.layout ++ imports ++ recordDeclarationTokens source.record source.fields ++
    byteMainPrefix ++ ["let", "mut", source.root, ":"] ++ initial ++ [";"] ++
    source.body.tokens source.record source.fields ++ source.result.tokens ++ ["}"]

private def readIndex : Tokens → Except Error (ByteOperand String × Tokens) :=
  parseOperand (readName false)

private def readSliceSummandTail (operand : ByteOperand String) :
    Tokens → Except Error (SliceSummand × Tokens)
  | "*" :: rest => do
    let (scale, tail) ← parseByte rest
    return (⟨operand, some scale⟩, tail)
  | rest => .ok (⟨operand, none⟩, rest)

private def readSliceRest (fuel : Nat) (tokens : Tokens) :
    Except Error (List SliceSummand × Tokens) :=
  match fuel, tokens with
  | fuel + 1, "+" :: rest => do
    let (operand, rest) ← readIndex rest
    let (summand, rest) ← readSliceSummandTail operand rest
    let (tail, tokens) ← readSliceRest fuel rest
    return (summand :: tail, tokens)
  | _, rest => .ok ([], rest)

private def readSliceEndpointTail (base : ByteOperand String) (tokens : Tokens) :
    Except Error (SliceEndpoint × Tokens) := do
  let (first, rest) ← readSliceSummandTail base tokens
  let (tail, rest) ← readSliceRest rest.length rest
  return (⟨first, tail⟩, rest)

private def readCollectionPlace (input : Tokens) : Except Error (CollectionPlace × Tokens) := do
  let (name, rest) ← readName false input
  match rest with
  | "[" :: rest =>
    let (index, rest) ← readIndex rest
    let (first, rest) ← readSliceEndpointTail index rest
    match rest with
    | ".." :: rest =>
      let (base, rest) ← readIndex rest
      let (stop, rest) ← readSliceEndpointTail base rest
      return (.slice name first stop, ← expect ["]"] rest)
    | _ =>
      if first.first.scale.isSome || !first.rest.isEmpty then throw (.syntax "slice range")
      let (field, rest) ← readName false (← expect ["]", "."] rest)
      return (.cell name index field, rest)
  | _ => return (.binding name, rest)

private def readCollectionLayout : Tokens → Except Error ({layout : CollectionLayout // layout.Valid} × Tokens)
  | "@layout" :: "(" :: "aos" :: ")" :: rest => .ok (⟨.aos, trivial⟩, rest)
  | "@layout" :: "(" :: "soa" :: ")" :: rest => .ok (⟨.soa, trivial⟩, rest)
  | "@layout" :: "(" :: "aosoa" :: "(" :: width :: ")" :: ")" :: rest => do
    let some number := width.toNat? | throw (.syntax "AoSoA tile width")
    if valid : 0 < number then return (⟨.aosoa number, valid⟩, rest)
    else throw (.syntax "positive AoSoA tile width")
  | _ => .error (.syntax "collection layout aos, soa, or aosoa")

private def readRows (record : String) (fields : List String) : Nat → Tokens → Except Error (List (List UInt8) × Tokens)
  | _, "]" :: rest => .ok ([], rest)
  | 0, _ => .error (.syntax "collection initializer")
  | fuel + 1, input => do
    let (row, rest) ← parseInitializers ["}", ","] fields (← expect [record, "{"] input)
    let (tail, rest) ← readRows record fields fuel rest
    return (row.map Prod.snd :: tail, rest)

private def readCollectionBlock (record : String) (fields : List String) :
    Nat → Tokens → Except Error (CollectionBlock × Tokens)
  | 0, _ => .error (.syntax "collection statement")
  | fuel + 1, input => match input with
    | "let" :: rest => do
      let (name, rest) ← readName false rest
      let (value, rest) ← parseOperand readCollectionPlace (← expect ["="] rest)
      let (next, rest) ← readCollectionBlock record fields fuel (← expect [";"] rest)
      return (.letByte name value next, rest)
    | "if" :: rest => do
      let (left, rest) ← readIndex rest
      let (comparison, rest) ← parseComparison rest
      let (right, rest) ← readIndex rest
      let (yes, rest) ← readCollectionBlock record fields fuel (← expect ["{"] rest)
      let (no, rest) ← readCollectionBlock record fields fuel (← expect ["}", "else", "{"] rest)
      let (next, rest) ← readCollectionBlock record fields fuel (← expect ["}", ";"] rest)
      return (.branch left comparison right yes no next, rest)
    | "(" :: "fn" :: "(" :: ")" :: "{" :: rest => do
      let (body, rest) ← readCollectionBlock record fields fuel rest
      let (next, rest) ← readCollectionBlock record fields fuel (← expect ["}", ")", "(", ")", ";"] rest)
      return (.callback body next, rest)
    | "vec" :: "." :: "push" :: "(" :: rest => do
      let (root, rest) ← readName false rest
      let (row, rest) ← parseInitializers ["}", ")", ";"] fields (← expect [",", record, "{"] rest)
      let (next, rest) ← readCollectionBlock record fields fuel rest
      return (.push root (row.map Prod.snd) next, rest)
    | "view" :: rest => do
      let (mode, rest) ← parseMode rest
      let (name, rest) ← readName false rest
      let (place, rest) ← readCollectionPlace (← expect ["="] rest)
      let (body, rest) ← readCollectionBlock record fields fuel (← expect ["{"] rest)
      let (next, rest) ← readCollectionBlock record fields fuel (← expect ["}", ";"] rest)
      return (.view mode name place body next, rest)
    | _ => match readCollectionPlace input with
      | .ok (place, "=" :: rest) => do
        let (value, rest) ← parseOperand readCollectionPlace rest
        let (next, rest) ← readCollectionBlock record fields fuel (← expect [";"] rest)
        return (.assign place value next, rest)
      | _ => return (.done, input)

structure ParsedCollection (input : String) where
  mir : CollectionMIR
  spelled : tokens input = mir.tokens
  layoutValid : mir.layout.Valid

def parseCollection (input : String) : Except Error (ParsedCollection input) := do
  let original := tokens input
  let fuel := original.length
  let (layout, rest) ← readCollectionLayout original
  let (vector, rest) := match rest with
    | "import" :: "std/vec" :: ";" :: tail => (true, tail)
    | _ => (false, rest)
  let (record, rest) ← readName true (← expect ["type"] rest)
  let (fields, rest) ← parseDeclFields fuel (← expect ["{"] rest)
  let (root, rest) ← readName false (← expect (byteMainPrefix ++ ["let", "mut"]) rest)
  let (initial, rest) ← if vector then do
      let (capacity, rest) ← parseByte (← expect [":", "Vec", "(", record, ")", "=", "vec", ".", "with_capacity", "("] rest)
      pure (.vector capacity, ← expect [")"] rest)
    else do
      let (rows, rest) ← readRows record fields fuel (← expect [":", "Collection", "(", record, ")", "=", "["] rest)
      pure (.fixed rows, rest)
  let (body, rest) ← readCollectionBlock record fields fuel (← expect [";"] rest)
  let (result, rest) ← readCollectionPlace rest
  let [] ← expect ["}"] rest | throw (.syntax "end of file")
  let mir : CollectionMIR := ⟨currentCollectionMIRVersion, layout.val, record, root, fields, initial, body, result⟩
  if spelled : original = mir.tokens then return ⟨mir, spelled, layout.property⟩
  else throw (.syntax "canonical collection program")

private structure CollectionStorage where
  owner : OwnerId
  handleBase : HandleId
  length : Nat
  capacity : Nat

private def CollectionMIR.initialStorage (mir : CollectionMIR) : CollectionStorage :=
  match mir.initial with
  | .fixed rows => ⟨0, 0, rows.length, rows.length⟩
  | .vector capacity => ⟨0, 0, 0, capacity.toNat⟩

private def CollectionMIR.collection (mir : CollectionMIR) (valid : mir.layout.Valid)
    (storage : CollectionStorage := mir.initialStorage) : ByteCollection :=
  ⟨storage.owner, mir.layout, storage.capacity, mir.fields.length, valid⟩

private def CollectionMIR.initialByte (mir : CollectionMIR) (row field : Nat) : UInt8 :=
  match mir.initial with
  | .fixed rows => (rows[row]?.bind fun values => values[field]?).getD 0
  | .vector _ => 0

private def CollectionStorage.dispatch (storage : CollectionStorage) (collection : ByteCollection)
    (field : Fin collection.fields) (index : Term ctx .byte) (action : AccessTarget → Code ctx) : Code ctx :=
  Code.dispatchByte index fun row =>
    if row.val < storage.length then
      let offset := collection.cellOffset row.val field
      let target := AccessTarget.handle (storage.handleBase + offset)
      .requireLocation target ⟨collection.owner, offset⟩ (action target)
    else .unreachable

theorem CollectionStorage.dispatch_executes {storage : CollectionStorage} {collection : ByteCollection}
    {field : Fin collection.fields} {index : Term ctx .byte} {action : AccessTarget → Code ctx}
    {env : Env ctx} {state final : State} {steps : Program}
    (ran : Structured.Executes env state (storage.dispatch collection field index action) steps final) :
    let row := (index.eval env : UInt8).toNat
    let offset := collection.cellOffset row field
    let target := AccessTarget.handle (storage.handleBase + offset)
    row < storage.length ∧ target.location state = some ⟨collection.owner, offset⟩ ∧
      Structured.Executes env state (action target) steps final := by
  have selected := Code.dispatchByte_correct.mp ran
  change Structured.Executes env state (if (index.eval env : UInt8).toNat < storage.length then
    .requireLocation _ _ (action _) else .unreachable) steps final at selected
  by_cases within : (index.eval env : UInt8).toNat < storage.length
  · simp only [within, ↓reduceIte] at selected
    cases selected with
    | requireLocation located continued => exact ⟨within, located, continued⟩
  · simp only [within, ↓reduceIte] at selected
    cases selected

/-- The storage dispatch used by scalar collection accesses can select
    the proven in-bounds arm without discarding its handle-location check. -/
theorem CollectionStorage.dispatch_of_provedIndex {storage : CollectionStorage}
    {collection : ByteCollection} {field : Fin collection.fields} {index : Term ctx .byte}
    {action : AccessTarget → Code ctx} {env : Env ctx} {state final : State} {steps : Program}
    (facts : List LawAutoProver.LawProp) (logical : PointLaws.Env)
    (indexExpr lengthExpr : LawAutoProver.LawExpr)
    (indexAgrees : indexExpr.eval logical = (index.eval env : UInt8).toNat)
    (lengthAgrees : lengthExpr.eval logical = storage.length)
    (valid : ∀ fact ∈ facts, fact.Holds logical)
    (accepted : PointLaws.provePoint facts (PointCollections.indexGoal indexExpr lengthExpr) = true) :
    let offset := collection.cellOffset (index.eval env : UInt8).toNat field
    let target := AccessTarget.handle (storage.handleBase + offset)
    Structured.Executes env state (storage.dispatch collection field index action) steps final ↔
      Structured.Executes env state (.requireLocation target ⟨collection.owner, offset⟩
        (action target)) steps final := by
  have within := PointCollections.index_sound accepted valid
  rw [indexAgrees, lengthAgrees] at within
  rw [CollectionStorage.dispatch, Code.dispatchByte_correct]
  let row := (index.eval env : UInt8).toNat
  let offset := collection.cellOffset row field
  let target := AccessTarget.handle (storage.handleBase + offset)
  let code := Code.requireLocation target ⟨collection.owner, offset⟩ (action target)
  change Structured.Executes env state (if row < storage.length then code else .unreachable)
      steps final ↔ Structured.Executes env state code steps final
  rw [ite_eq_left within]

private abbrev CapturedByte (ctx : List Ty) := ByteOperand (Var ctx .byte)

private def CapturedByte.term : CapturedByte ctx → Term ctx .byte
  | .literal value => .byte value
  | .place slot => .var slot

private structure CollectionSlice where
  first : Nat
  stop : Nat
  base : ViewId
  mode : AccessMode

private def CollectionSlice.ofEndpoints (first stop : UInt8) (base : ViewId) (mode : AccessMode) :
    CollectionSlice :=
  ⟨first.toNat, stop.toNat, base, mode⟩

private def CollectionSlice.length (slice : CollectionSlice) : Nat := slice.stop - slice.first

private def CollectionSlice.viewId (slice : CollectionSlice) (fields row column : Nat) : ViewId :=
  slice.base + row * fields + column

private def CollectionSlice.nextView (slice : CollectionSlice) (fields : Nat) : ViewId :=
  slice.base + slice.length * fields

private def CollectionSlice.cells (slice : CollectionSlice) (collection : ByteCollection) (handleBase : HandleId) :
    List (ViewId × HandleId) :=
  (List.range slice.length).flatMap fun row =>
    (List.finRange collection.fields).map fun field =>
      (slice.viewId collection.fields row field.val, handleBase + collection.cellOffset (slice.first + row) field)

private def CollectionSlice.reserve (slice : CollectionSlice) (collection : ByteCollection)
    (handleBase : HandleId) : Program :=
  (slice.cells collection handleBase).map fun (id, handle) => .reserve id handle slice.mode

private def CollectionSlice.release (slice : CollectionSlice) (collection : ByteCollection) : Program :=
  (slice.cells collection 0).map fun (id, _) => .release id

private inductive CollectionBinding (ctx : List Ty) where
  | byte (value : CapturedByte ctx)
  | view (id : ViewId) (mode : AccessMode)
  | slice (range : CollectionSlice)
  | suspended

private abbrev CollectionScope (ctx : List Ty) := List (String × CollectionBinding ctx)

private def CollectionScope.slice (scope : CollectionScope ctx) (name : String) : Option CollectionSlice :=
  match scope.lookup name with
  | some (.slice range) => some range
  | _ => none

private theorem CollectionScope.slice_lookup {scope : CollectionScope ctx} {name : String} {range : CollectionSlice}
    (found : scope.slice name = some range) : scope.lookup name = some (.slice range) := by
  unfold slice at found
  split at found <;> simp_all

private def CollectionScope.extendByte (scope : CollectionScope ctx) : CollectionScope (.byte :: ctx) :=
  scope.map fun (name, binding) => (name, match binding with
    | .byte (.literal value) => .byte (.literal value)
    | .byte (.place slot) => .byte (.place (.there slot))
    | .view id mode => .view id mode
    | .slice range => .slice range
    | .suspended => .suspended)

private def CollectionScope.retain (scope : CollectionScope ctx) (count : Nat) : CollectionScope ctx :=
  scope.drop (scope.length - count)

/-- The child uses the parent's reservation with a restricted source mode.
The shadow entry keeps the parent inaccessible until the child scope ends. -/
private def CollectionScope.reborrow (scope : CollectionScope ctx) (parent child : String)
    (id : ViewId) (mode : AccessMode) : CollectionScope ctx :=
  (child, .view id mode) :: (parent, .suspended) :: scope

theorem CollectionScope.reborrow_child (scope : CollectionScope ctx) (parent child : String)
    (id : ViewId) (mode : AccessMode) :
    (scope.reborrow parent child id mode).lookup child = some (.view id mode) := by
  simp [reborrow]

theorem CollectionScope.reborrow_parent_suspended (scope : CollectionScope ctx) {parent child : String}
    (distinct : parent ≠ child) (id : ViewId) (mode : AccessMode) :
    (scope.reborrow parent child id mode).lookup parent = some .suspended := by
  simp [reborrow, List.lookup_cons, beq_false_of_ne distinct]

theorem CollectionScope.reborrow_retain (scope : CollectionScope ctx) (parent child : String)
    (id : ViewId) (mode : AccessMode) :
    (scope.reborrow parent child id mode).retain scope.length = scope := by
  simp [retain, reborrow, show scope.length + 1 + 1 - scope.length = 2 by omega]

private def CollectionScope.index (scope : CollectionScope ctx) : ByteOperand String → Except Error (CapturedByte ctx)
  | .literal value => .ok (.literal value)
  | .place name =>
    match scope.lookup name with
    | some (.byte value) => .ok value
    | _ => .error (.unknownBinding name)

inductive CollectionIndexAt (scope : CollectionScope ctx) (env : Env ctx) : ByteOperand String → UInt8 → Prop where
  | literal : CollectionIndexAt scope env (.literal value) value
  | captured : scope.lookup name = some (.byte value) →
      CollectionIndexAt scope env (.place name) (value.term.eval env)

private theorem CollectionScope.index_sound {scope : CollectionScope ctx} {operand : ByteOperand String}
    {captured : CapturedByte ctx} (found : scope.index operand = .ok captured) (env : Env ctx) :
    CollectionIndexAt scope env operand (captured.term.eval env) := by
  cases operand with
  | literal value =>
    cases found
    exact .literal
  | place name =>
    cases lookedUp : scope.lookup name with
    | none => simp [index, lookedUp] at found
    | some binding =>
      cases binding with
      | view id mode => simp [index, lookedUp] at found
      | slice range => simp [index, lookedUp] at found
      | suspended => simp [index, lookedUp] at found
      | byte value =>
        have same : value = captured := by simpa [index, lookedUp] using found
        exact same ▸ .captured lookedUp

/-- Source evaluation resolves each capture separately and forms a natural sum.
Narrowing is admitted only when that mathematical result fits in a byte. -/
inductive CollectionSumAt (scope : CollectionScope ctx) (env : Env ctx) :
    List SliceSummand → Nat → Prop where
  | nil : CollectionSumAt scope env [] 0
  | cons : CollectionIndexAt scope env term.operand value →
      CollectionSumAt scope env terms sum →
      CollectionSumAt scope env (term :: terms) ((term.scale.getD 1).toNat * value.toNat + sum)

def CollectionEndpointAt (scope : CollectionScope ctx) (env : Env ctx)
    (endpoint : SliceEndpoint) (value : UInt8) : Prop :=
  CollectionSumAt scope env (endpoint.first :: endpoint.rest) value.toNat

private def lowerSliceSum (scope : CollectionScope ctx) :
    List SliceSummand → Except Error (Term ctx .nat)
  | [] => .ok (.nat 0)
  | term :: rest => do
    let captured ← scope.index term.operand
    let tail ← lowerSliceSum scope rest
    return .natAdd (.natScale (term.scale.getD 1).toNat (.byteToNat captured.term)) tail

private theorem lowerSliceSum_sound {scope : CollectionScope ctx} {terms : List SliceSummand}
    {code : Term ctx .nat} (lowered : lowerSliceSum scope terms = .ok code) (env : Env ctx) :
    CollectionSumAt scope env terms (code.eval env) := by
  induction terms generalizing code with
  | nil =>
    cases lowered
    exact .nil
  | cons term rest ih =>
    cases captured : scope.index term.operand with
    | error err => simp [lowerSliceSum, captured, bind, Except.bind] at lowered
    | ok value =>
      cases tail : lowerSliceSum scope rest with
      | error err => simp [lowerSliceSum, captured, tail, bind, Except.bind] at lowered
      | ok sum =>
        simp only [lowerSliceSum, captured, tail, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at lowered
        subst code
        exact .cons (scope.index_sound captured env) (ih tail)

private def SliceEndpoint.lower (endpoint : SliceEndpoint) (scope : CollectionScope ctx) :
    Except Error (Term ctx .nat) :=
  lowerSliceSum scope (endpoint.first :: endpoint.rest)

/-- A direct capture keeps its identity so selecting a byte refines later
endpoints that use the same capture. -/
private def SliceEndpoint.selector (sum : Term ctx .nat) : Term ctx .byte :=
  match sum with
  | .natAdd (.natScale 1 (.byteToNat value)) (.nat 0) => value
  | _ => .natToByte sum

private theorem SliceEndpoint.selector_eval (sum : Term ctx .nat) (env : Env ctx) :
    (selector sum).eval env = (Term.natToByte sum).eval env := by
  unfold selector
  split
  · simp [Term.eval]
  · rfl

private def SliceEndpoint.dispatch (sum : Term ctx .nat) (arm : UInt8 → Code ctx) : Code ctx :=
  .branch (.natLt sum (.nat 256)) (Code.dispatchByte (selector sum) fun index =>
    arm (UInt8.ofNat index.val)) .unreachable

theorem SliceEndpoint.dispatch_executes {endpoint : SliceEndpoint} {scope : CollectionScope ctx}
    {sum : Term ctx .nat} {arm : UInt8 → Code ctx} {env : Env ctx} {state final : State}
    {steps : Program} (lowered : endpoint.lower scope = .ok sum)
    (ran : Structured.Executes env state (SliceEndpoint.dispatch sum arm) steps final) :
    ∃ value, CollectionEndpointAt scope env endpoint value ∧
      Structured.Executes env state (arm value) steps final := by
  cases ran with
  | branchTrue guard selected =>
    have ranArm := Code.dispatchByte_correct.mp selected
    rw [selector_eval] at ranArm
    have exactValue := Term.eval_natToByte_exact guard.agrees
    refine ⟨UInt8.ofNat (sum.eval env), ?_, ?_⟩
    · change CollectionSumAt scope env (endpoint.first :: endpoint.rest)
          (UInt8.ofNat (sum.eval env)).toNat
      rw [← show sum.eval env = (UInt8.ofNat (sum.eval env)).toNat from exactValue.symm]
      exact lowerSliceSum_sound lowered env
    · change Structured.Executes env state
        (arm (UInt8.ofNat ((UInt8.ofNat (sum.eval env)).toNat))) steps final at ranArm
      exact exactValue ▸ ranArm
  | branchFalse _ unreachable => cases unreachable

private def checkedArm : Except Error (Code ctx) → Code ctx
  | .ok code => code
  | .error _ => .unreachable

private theorem checkedArm_executes {lowered : Except Error (Code ctx)} {env : Env ctx}
    {state final : State} {steps : Program}
    (ran : Structured.Executes env state (checkedArm lowered) steps final) :
    ∃ code, lowered = .ok code ∧ Structured.Executes env state code steps final := by
  cases lowered with
  | error error => cases ran
  | ok code => exact ⟨code, rfl, ran⟩

inductive CollectionPlaceAt (mir : CollectionMIR) (valid : mir.layout.Valid)
    (storage : CollectionStorage)
    (scope : CollectionScope ctx) (env : Env ctx) (state : State) (request : AccessMode) :
    CollectionPlace → AccessTarget → Prop where
  | view {id : ViewId} : scope.lookup name = some (.view id authority) → authority.Allows request →
      CollectionPlaceAt mir valid storage scope env state request (.binding name) (.view id)
  | cell {column : Fin mir.fields.length} {value : UInt8} :
      scope.slice root = none → root = mir.root → mir.fields[column.val] = name → CollectionIndexAt scope env index value →
      value.toNat < storage.length →
      (AccessTarget.handle (storage.handleBase + (mir.collection valid storage).cellOffset value.toNat column)).location state =
        some ⟨storage.owner, (mir.collection valid storage).cellOffset value.toNat column⟩ →
      CollectionPlaceAt mir valid storage scope env state request (.cell root index name)
        (.handle (storage.handleBase + (mir.collection valid storage).cellOffset value.toNat column))
  | sliceCell {slice : CollectionSlice} {column : Fin mir.fields.length} {value : UInt8} :
      scope.lookup name = some (.slice slice) → slice.mode.Allows request →
      mir.fields[column.val] = field → CollectionIndexAt scope env index value →
      value.toNat < slice.length →
      (AccessTarget.view (slice.viewId mir.fields.length value.toNat column.val)).location state =
        some ⟨(mir.collection valid storage).owner, (mir.collection valid storage).cellOffset (slice.first + value.toNat) column⟩ →
      CollectionPlaceAt mir valid storage scope env state request (.cell name index field)
        (.view (slice.viewId mir.fields.length value.toNat column.val))

private def CollectionSlice.dispatch (slice : CollectionSlice) (collection : ByteCollection)
    (column : Fin collection.fields) (index : Term ctx .byte) (action : AccessTarget → Code ctx) : Code ctx :=
  Code.dispatchByte index fun row =>
    if row.val < slice.length then
      let target := AccessTarget.view (slice.viewId collection.fields row.val column.val)
      .requireLocation target ⟨collection.owner, collection.cellOffset (slice.first + row.val) column⟩
        (action target)
    else .unreachable

theorem CollectionSlice.dispatch_executes {slice : CollectionSlice} {collection : ByteCollection}
    {column : Fin collection.fields} {index : Term ctx .byte} {action : AccessTarget → Code ctx}
    {env : Env ctx} {state final : State} {steps : Program}
    (ran : Structured.Executes env state (slice.dispatch collection column index action) steps final) :
    let row := (index.eval env : UInt8).toNat
    let target := AccessTarget.view (slice.viewId collection.fields row column.val)
    row < slice.length ∧
      target.location state = some ⟨collection.owner, collection.cellOffset (slice.first + row) column⟩ ∧
      Structured.Executes env state (action target) steps final := by
  have selected := Code.dispatchByte_correct.mp ran
  change Structured.Executes env state (if (index.eval env : UInt8).toNat < slice.length then
    .requireLocation _ _ (action _) else .unreachable) steps final at selected
  by_cases within : (index.eval env : UInt8).toNat < slice.length
  · simp only [within, ↓reduceIte] at selected
    cases selected with
    | requireLocation located continued => exact ⟨within, located, continued⟩
  · simp only [within, ↓reduceIte] at selected
    cases selected

/-- A proved slice-relative bound selects the view arm. The address and
    live-view requirement remain part of the executable semantics. -/
theorem CollectionSlice.dispatch_of_provedIndex {slice : CollectionSlice} {collection : ByteCollection}
    {column : Fin collection.fields} {index : Term ctx .byte} {action : AccessTarget → Code ctx}
    {env : Env ctx} {state final : State} {steps : Program}
    (facts : List LawAutoProver.LawProp) (logical : PointLaws.Env)
    (indexExpr lengthExpr : LawAutoProver.LawExpr)
    (indexAgrees : indexExpr.eval logical = (index.eval env : UInt8).toNat)
    (lengthAgrees : lengthExpr.eval logical = slice.length)
    (valid : ∀ fact ∈ facts, fact.Holds logical)
    (accepted : PointLaws.provePoint facts (PointCollections.indexGoal indexExpr lengthExpr) = true) :
    let row := (index.eval env : UInt8).toNat
    let target := AccessTarget.view (slice.viewId collection.fields row column.val)
    Structured.Executes env state (slice.dispatch collection column index action) steps final ↔
      Structured.Executes env state
        (.requireLocation target ⟨collection.owner, collection.cellOffset (slice.first + row) column⟩
          (action target)) steps final := by
  have within := PointCollections.index_sound accepted valid
  rw [indexAgrees, lengthAgrees] at within
  rw [CollectionSlice.dispatch, Code.dispatchByte_correct]
  let row := (index.eval env : UInt8).toNat
  let target := AccessTarget.view (slice.viewId collection.fields row column.val)
  let code := Code.requireLocation target
    ⟨collection.owner, collection.cellOffset (slice.first + row) column⟩ (action target)
  change Structured.Executes env state (if row < slice.length then code else .unreachable) steps final ↔
    Structured.Executes env state code steps final
  rw [ite_eq_left within]

private def CollectionPlace.lower (mir : CollectionMIR) (valid : mir.layout.Valid)
    (storage : CollectionStorage) (scope : CollectionScope ctx)
    (place : CollectionPlace) (request : AccessMode) (action : AccessTarget → Code ctx) : Except Error (Code ctx) := do
  match place with
  | .binding name =>
    let some (.view id authority) := scope.lookup name | throw (.unknownView name)
    if ¬ authority.Allows request then throw (.immutableView name)
    return action (.view id)
  | .slice .. => throw (.syntax "scalar collection place")
  | .cell root index field =>
    match scope.slice root with
    | some range =>
      if ¬ range.mode.Allows request then throw (.immutableView root)
      let value ← scope.index index
      let some column := mir.fields.finIdxOf? field | throw (.unknownField root field)
      return range.dispatch (mir.collection valid storage) column value.term action
    | none =>
      if root ≠ mir.root then throw (.unknownBinding root)
      let value ← scope.index index
      let some column := mir.fields.finIdxOf? field | throw (.unknownField root field)
      return storage.dispatch (mir.collection valid storage) column value.term action

theorem CollectionPlace.lower_executes {mir : CollectionMIR} {valid : mir.layout.Valid}
    {storage : CollectionStorage}
    {scope : CollectionScope ctx} {place : CollectionPlace} {request : AccessMode} {action : AccessTarget → Code ctx}
    {code : Code ctx} {env : Env ctx} {state final : State} {steps : Program}
    (lowered : place.lower mir valid storage scope request action = .ok code)
    (ran : Structured.Executes env state code steps final) :
    ∃ target, CollectionPlaceAt mir valid storage scope env state request place target ∧
      Structured.Executes env state (action target) steps final := by
  cases place with
  | binding name =>
    cases found : scope.lookup name with
    | none => simp [lower, found] at lowered
    | some binding =>
      cases binding with
      | byte value => simp [lower, found] at lowered
      | slice range => simp [lower, found] at lowered
      | suspended => simp [lower, found] at lowered
      | view id authority =>
        by_cases allowed : authority.Allows request
        · have same : action (.view id) = code := by
            simpa [lower, found, allowed, bind, Except.bind, pure, Except.pure] using lowered
          exact ⟨.view id, .view found allowed, same.symm ▸ ran⟩
        · simp [lower, found, allowed, bind, Except.bind] at lowered
  | slice root first stop => simp [lower] at lowered
  | cell root index field =>
    cases sliced : scope.slice root with
    | none =>
      by_cases owns : root = mir.root
      · subst root
        cases captured : scope.index index with
        | error err => simp [lower, sliced, captured, bind, Except.bind] at lowered
        | ok value =>
          cases named : mir.fields.finIdxOf? field with
          | none => simp [lower, sliced, captured, named, bind, Except.bind] at lowered
          | some column =>
            have same : storage.dispatch (mir.collection valid storage) column value.term action = code := by
              simpa [lower, sliced, captured, named, bind, Except.bind, pure, Except.pure] using lowered
            rw [← same] at ran
            obtain ⟨within, located, selected⟩ := CollectionStorage.dispatch_executes ran
            exact ⟨_, .cell sliced rfl (List.finIdxOf?_eq_some_iff.mp named).1 (scope.index_sound captured env)
              within located, selected⟩
      · simp [lower, sliced, owns, bind, Except.bind] at lowered
    | some slice =>
      by_cases allowed : slice.mode.Allows request
      · cases captured : scope.index index with
        | error err => simp [lower, sliced, allowed, captured, bind, Except.bind] at lowered
        | ok value =>
          cases named : mir.fields.finIdxOf? field with
          | none => simp [lower, sliced, allowed, captured, named, bind, Except.bind] at lowered
          | some column =>
            have same : slice.dispatch (mir.collection valid storage) column value.term action = code := by
              simpa [lower, sliced, allowed, captured, named, bind, Except.bind, pure, Except.pure] using lowered
            rw [← same] at ran
            obtain ⟨within, located, selected⟩ := CollectionSlice.dispatch_executes ran
            exact ⟨_, .sliceCell (scope.slice_lookup sliced) allowed (List.finIdxOf?_eq_some_iff.mp named).1
              (scope.index_sound captured env) within located, selected⟩
      · simp [lower, sliced, allowed, bind, Except.bind] at lowered

private abbrev ByteContinuation :=
  (ctx : List Ty) → CollectionScope ctx → CapturedByte ctx → Except Error (Code ctx)

private def lowerCollectionLoad (mir : CollectionMIR) (valid : mir.layout.Valid)
    (storage : CollectionStorage)
    (scope : CollectionScope ctx) (place : CollectionPlace) (next : ByteContinuation) :
    Except Error (Code ctx) := do
  let tail ← next (.byte :: ctx) scope.extendByte (.place .here)
  place.lower mir valid storage scope .shared fun target => .read target tail

private def lowerCollectionValue (mir : CollectionMIR) (valid : mir.layout.Valid)
    (storage : CollectionStorage)
    (scope : CollectionScope ctx) (value : ByteOperand CollectionPlace) (next : ByteContinuation) :
    Except Error (Code ctx) :=
  match value with
  | .literal byte => next ctx scope (.literal byte)
  | .place (.binding name) =>
    match scope.lookup name with
    | some (.byte captured) => next ctx scope captured
    | some (.view ..) => lowerCollectionLoad mir valid storage scope (.binding name) next
    | some (.slice _) => .error (.unknownView name)
    | some .suspended => .error (.unknownView name)
    | none => .error (.unknownBinding name)
  | .place place => lowerCollectionLoad mir valid storage scope place next

inductive CollectionValueReads (mir : CollectionMIR) (valid : mir.layout.Valid)
    (storage : CollectionStorage) :
    {ctx : List Ty} → CollectionScope ctx → Env ctx → State → ByteOperand CollectionPlace →
      {inner : List Ty} → CollectionScope inner → Env inner → CapturedByte inner → Program → State → Prop where
  | literal :
      CollectionValueReads mir valid storage scope env state (.literal value) scope env (.literal value) [] state
  | captured : scope.lookup name = some (.byte value) →
      CollectionValueReads mir valid storage scope env state (.place (.binding name)) scope env value [] state
  | load {target : AccessTarget} {value : UInt8} :
      CollectionPlaceAt mir valid storage scope env state .shared place target →
      Step state target.readInstruction observed → observed = state.observe value →
      CollectionValueReads mir valid storage scope env state (.place place) scope.extendByte (env.extend value)
        (.place .here) [target.readInstruction] observed

private def CollectionValueContinues (mir : CollectionMIR) (valid : mir.layout.Valid)
    (storage : CollectionStorage)
    (scope : CollectionScope ctx) (env : Env ctx) (state : State) (value : ByteOperand CollectionPlace)
    (next : ByteContinuation) (steps : Program) (final : State) : Prop :=
  ∃ (inner : List Ty) (locals : CollectionScope inner) (environment : Env inner) (captured : CapturedByte inner)
    (beforeTail : State) (readSteps tailSteps : Program) (tail : Code inner),
    CollectionValueReads mir valid storage scope env state value locals environment captured readSteps beforeTail ∧
      steps = readSteps ++ tailSteps ∧ next inner locals captured = .ok tail ∧
      Structured.Executes environment beforeTail tail tailSteps final

private theorem lowerCollectionLoad_executes {mir : CollectionMIR} {valid : mir.layout.Valid}
    {storage : CollectionStorage}
    {scope : CollectionScope ctx} {place : CollectionPlace} {next : ByteContinuation}
    {code : Code ctx} {env : Env ctx} {state final : State} {steps : Program}
    (lowered : lowerCollectionLoad mir valid storage scope place next = .ok code)
    (ran : Structured.Executes env state code steps final) :
    CollectionValueContinues mir valid storage scope env state (.place place) next steps final := by
  cases continued : next (.byte :: ctx) scope.extendByte (.place .here) with
  | error err => simp [lowerCollectionLoad, continued, bind, Except.bind] at lowered
  | ok tail =>
    simp only [lowerCollectionLoad, continued, bind, Except.bind] at lowered
    obtain ⟨target, resolved, loaded⟩ := CollectionPlace.lower_executes lowered ran
    cases loaded with
    | read step stored remaining =>
      exact ⟨_, _, _, _, _, _, _, tail, .load resolved step stored, rfl, continued, remaining⟩

theorem lowerCollectionValue_executes {mir : CollectionMIR} {valid : mir.layout.Valid}
    {storage : CollectionStorage}
    {scope : CollectionScope ctx} {value : ByteOperand CollectionPlace} {next : ByteContinuation}
    {code : Code ctx} {env : Env ctx} {state final : State} {steps : Program}
    (lowered : lowerCollectionValue mir valid storage scope value next = .ok code)
    (ran : Structured.Executes env state code steps final) :
    CollectionValueContinues mir valid storage scope env state value next steps final := by
  cases value with
  | literal byte => exact ⟨ctx, scope, env, .literal byte, state, [], steps, code, .literal, rfl, lowered, ran⟩
  | place place =>
    cases place with
    | cell root index field => exact lowerCollectionLoad_executes lowered ran
    | slice root first stop => exact lowerCollectionLoad_executes lowered ran
    | binding name =>
      cases found : scope.lookup name with
      | none => simp [lowerCollectionValue, found] at lowered
      | some binding =>
        cases binding with
        | view id mode => exact lowerCollectionLoad_executes (by simpa [lowerCollectionValue, found] using lowered) ran
        | slice range => simp [lowerCollectionValue, found] at lowered
        | suspended => simp [lowerCollectionValue, found] at lowered
        | byte value =>
          exact ⟨ctx, scope, env, value, state, [], steps, code, .captured found, rfl,
            by simpa [lowerCollectionValue, found] using lowered, ran⟩

private def lowerCollectionBranch (comparison : Comparison) (left right : CapturedByte ctx)
    (yes no : Code ctx) : Code ctx :=
  match left, right with
  | .literal a, .literal b => if comparison.test a b then yes else no
  | a, b =>
    match comparison with
    | .unequal => .branch (.byteEq a.term b.term) no yes
    | _ => .branch (comparison.term a.term b.term) yes no

private theorem comparisonEvaluates (comparison : Comparison) (left right : Term ctx .byte) (env : Env ctx) :
    (comparison.term left right).eval env = comparison.test (left.eval env) (right.eval env) := by
  cases comparison <;> rfl

private theorem lowerCollectionBranch_executes {comparison : Comparison} {left right : CapturedByte ctx}
    {yes no : Code ctx} {env : Env ctx} {state final : State} {steps : Program}
    (ran : Structured.Executes env state (lowerCollectionBranch comparison left right yes no) steps final) :
    Structured.Executes env state
      (if comparison.test (left.term.eval env) (right.term.eval env) then yes else no) steps final := by
  unfold lowerCollectionBranch at ran
  split at ran
  · split at ran <;> simp_all [CapturedByte.term, Term.eval]
  · split at ran
    · have chosen := ran.branch_selected
      rw [← comparisonEvaluates]
      cases observed : (Term.byteEq left.term right.term).eval env <;>
        simpa [Comparison.term, Term.eval, show (left.term.eval env == right.term.eval env) = _ from observed]
          using chosen
    · simpa only [comparisonEvaluates] using ran.branch_selected

private abbrev CollectionContinuation := (ctx : List Ty) → CollectionStorage → CollectionScope ctx → Except Error (Code ctx)

private def CollectionInitializer.isVector : CollectionInitializer → Bool
  | .fixed _ => false
  | .vector _ => true

private def CollectionStorage.pushTarget (storage : CollectionStorage) (collection : ByteCollection) :
    CollectionStorage :=
  if storage.length < storage.capacity then { storage with length := storage.length + 1 }
  else ⟨storage.owner + 1, storage.handleBase + collection.layout.byteExtent storage.capacity collection.fields + 1,
    storage.length + 1, DynamicMemory.growCap storage.capacity⟩

private def CollectionStorage.entry (storage : CollectionStorage) (collection : ByteCollection) : Program :=
  let bytes := collection.layout.encodeBytes storage.capacity collection.fields (fun _ _ => 0)
  .alloc storage.owner bytes :: (List.range bytes.length).map fun offset =>
    .alias (storage.handleBase + offset) storage.owner offset .exclusive

/-- The allocator may decline before publishing an allocation. The idealized
reference execution uses the granted case and checks the same allocation step. -/
def requestRelocationAllocation (granted : Bool) (state : State) (owner : OwnerId) (bytes : List UInt8) :
    Option (Option OwnerId × State) :=
  if granted then (Core.execute state (.alloc owner bytes)).map (fun next => (some owner, next))
  else some (none, state)

inductive RelocationAllocation : Bool → State → OwnerId → List UInt8 → Option OwnerId → State → Prop where
  | refused : RelocationAllocation false state owner bytes none state
  | granted : Step state (.alloc owner bytes) next → RelocationAllocation true state owner bytes (some owner) next

theorem requestRelocationAllocation_correct (granted : Bool) (state : State) (owner : OwnerId) (bytes : List UInt8)
    (result : Option OwnerId) (next : State) :
    requestRelocationAllocation granted state owner bytes = some (result, next) ↔
      RelocationAllocation granted state owner bytes result next := by
  constructor
  · intro ran
    cases granted with
    | false =>
      simp [requestRelocationAllocation] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact .refused
    | true =>
      simp only [requestRelocationAllocation, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at ran
      obtain ⟨_, stepped, rfl, rfl⟩ := ran
      exact .granted (execute_sound stepped)
  · intro ran
    cases ran with
    | refused => rfl
    | granted stepped => simp [requestRelocationAllocation, execute_complete stepped]

theorem RelocationAllocation.refusal_preserves_owner_and_contents
    (refused : RelocationAllocation false state owner bytes result next) :
    result = none ∧ next = state := by
  cases refused
  exact ⟨rfl, rfl⟩

private theorem collectionAliases_frame {base owner : Nat} {offsets : List Nat} {state final : State}
    (aliased : Runs state (offsets.map fun offset => .alias (base + offset) owner offset .exclusive) final) :
    final.allocations = state.allocations ∧ final.views = state.views := by
  induction offsets generalizing state with
  | nil => cases aliased; exact ⟨rfl, rfl⟩
  | cons offset rest ih =>
    cases aliased with
    | cons step remaining =>
      cases step
      have framed := ih remaining
      exact framed

theorem CollectionStorage.entry_granted {storage : CollectionStorage} {collection : ByteCollection}
    (entered : Runs state (storage.entry collection) final) :
    ∃ next, RelocationAllocation true state storage.owner
      (collection.layout.encodeBytes storage.capacity collection.fields (fun _ _ => 0)) (some storage.owner) next ∧
      final.allocations = next.allocations ∧ final.views = state.views := by
  cases entered with
  | cons allocated aliases =>
    obtain ⟨allocations, views⟩ := collectionAliases_frame aliases
    refine ⟨_, .granted allocated, allocations, ?_⟩
    cases allocated
    exact views

theorem destroy_invalidates_collection_paths {before after : State} {owner : OwnerId}
    (destroyed : Step before (.destroy owner) after) (handle : HandleId) (offset : Nat) :
    (AccessTarget.handle handle).location after ≠ some ⟨owner, offset⟩ := by
  intro stale
  cases destroyed
  simp only [AccessTarget.location, State.handle, State.removeOwner, Option.map_map, Option.map_eq_some_iff] at stale
  obtain ⟨entry, found, atOffset⟩ := stale
  have retained := (List.mem_filter.mp (List.mem_of_find?_eq_some found)).2
  exact (bne_iff_ne.mp retained) (congrArg ByteLocation.allocation atOffset)

private def CollectionStorage.append (storage : CollectionStorage) (collection : ByteCollection)
    (row : Nat) (values : List UInt8) : Program :=
  (List.finRange collection.fields).map fun field =>
    .write (storage.handleBase + collection.cellOffset row field) (values[field.val]?.getD 0)

private structure CollectionCellCopy where
  source : HandleId
  sourceLocation : ByteLocation
  target : HandleId
  targetLocation : ByteLocation

private def CollectionStorage.copyCells (storage target : CollectionStorage)
    (old new : ByteCollection) (sameFields : old.fields = new.fields) : List CollectionCellCopy :=
  (List.range storage.length).flatMap fun row =>
    (List.finRange old.fields).map fun field =>
      let sourceOffset := old.cellOffset row field
      let targetOffset := new.cellOffset row (field.cast sameFields)
      ⟨storage.handleBase + sourceOffset, ⟨storage.owner, sourceOffset⟩,
        target.handleBase + targetOffset, ⟨target.owner, targetOffset⟩⟩

private def lowerCollectionCopy (cells : List CollectionCellCopy) (ctx : List Ty)
    (scope : CollectionScope ctx) (next : (inner : List Ty) → CollectionScope inner → Except Error (Code inner)) :
    Except Error (Code ctx) :=
  match cells with
  | [] => next ctx scope
  | copy :: rest => do
    let tail ← lowerCollectionCopy rest (.byte :: ctx) scope.extendByte next
    let source := AccessTarget.handle copy.source
    let target := AccessTarget.handle copy.target
    return .requireLocation source copy.sourceLocation <| .read source <|
      .requireLocation target copy.targetLocation <| .write target (.var .here) tail

inductive CollectionCellsCopied :
    List CollectionCellCopy → {ctx : List Ty} → CollectionScope ctx → Env ctx → State →
      {inner : List Ty} → CollectionScope inner → Env inner → Program → State → Prop where
  | nil : CollectionCellsCopied [] scope env state scope env [] state
  | cons :
      (AccessTarget.handle copy.source).location state = some copy.sourceLocation →
      Step state (.read copy.source) observed →
      observed = state.observe value →
      (AccessTarget.handle copy.target).location observed = some copy.targetLocation →
      Step observed (.write copy.target value) written →
      CollectionCellsCopied rest scope.extendByte (env.extend value) written locals inner steps final →
      CollectionCellsCopied (copy :: rest) scope env state locals inner
        (.read copy.source :: .write copy.target value :: steps) final

private theorem collectionCopy_step_reads {copy : CollectionCellCopy} {state observed : State}
    {value : UInt8} (located : (AccessTarget.handle copy.source).location state = some copy.sourceLocation)
    (stepped : Step state (.read copy.source) observed) (valueAt : observed = state.observe value) :
    state.byte copy.sourceLocation = some value := by
  have ran := ((AccessTarget.handle copy.source).read_correct state value observed).mpr ⟨stepped, valueAt⟩
  simpa [located, bind] using AccessTarget.read_current_byte ran

private theorem collectionCopy_step_writes {copy : CollectionCellCopy} {state written : State}
    {value : UInt8} (located : (AccessTarget.handle copy.target).location state = some copy.targetLocation)
    (stepped : Step state (.write copy.target value) written) :
    (∃ old, state.byte copy.targetLocation = some old) ∧ written = state.store copy.targetLocation value := by
  cases stepped with
  | write found live authority available =>
    have correct := by simpa [AccessTarget.location, found] using located
    exact ⟨⟨_, correct ▸ live⟩, congrArg (fun atLocation => state.store atLocation value) correct⟩

theorem CollectionCellsCopied.views_unchanged
    (copied : CollectionCellsCopied cells scope env state locals inner steps final) :
    final.views = state.views := by
  induction copied with
  | nil => rfl
  | cons sourceAt read readValue targetAt write rest ih =>
    obtain ⟨_, rfl⟩ := collectionCopy_step_writes targetAt write
    rw [ih, readValue]
    rfl

theorem CollectionCellsCopied.byte_frame
    (copied : CollectionCellsCopied cells scope env state locals inner steps final)
    (untouched : ∀ cell ∈ cells, cell.targetLocation ≠ location) :
    final.byte location = state.byte location := by
  induction copied with
  | nil => rfl
  | @cons state observed value written rest _ _ _ _ _ copy _ _ _ sourceAt read readValue targetAt write copied ih =>
    obtain ⟨_, rfl⟩ := collectionCopy_step_writes targetAt write
    rw [ih (fun cell member => untouched cell (List.mem_cons_of_mem _ member))]
    rw [State.store_byte_other _ _ _ _ (untouched copy (List.mem_cons_self ..)), readValue]
    rfl

theorem CollectionCellsCopied.transfers_byte
    (copied : CollectionCellsCopied cells scope env state locals inner steps final)
    (separate : ∀ cell ∈ cells, cell.targetLocation ≠ source)
    (origin : ∀ cell ∈ cells, cell.targetLocation = target → cell.sourceLocation = source)
    (included : ∃ cell ∈ cells, cell.targetLocation = target) :
    final.byte target = state.byte source := by
  induction copied with
  | nil => simp at included
  | @cons state observed value written rest _ _ _ _ _ copy _ _ _ sourceAt read readValue targetAt write copied ih =>
    obtain ⟨⟨old, oldAt⟩, rfl⟩ := collectionCopy_step_writes targetAt write
    have head : copy ∈ copy :: rest := List.mem_cons_self ..
    by_cases later : ∃ cell ∈ rest, cell.targetLocation = target
    · rw [ih (fun c member => separate c (List.mem_cons_of_mem _ member))
        (fun c member => origin c (List.mem_cons_of_mem _ member)) later]
      rw [State.store_byte_other _ _ _ _ (separate copy head), readValue]
      rfl
    · have found : copy.targetLocation = target := by
        obtain ⟨cell, member, loc⟩ := included
        rcases List.mem_cons.mp member with rfl | inTail
        · exact loc
        · exact False.elim (later ⟨cell, inTail, loc⟩)
      have readAtSource := collectionCopy_step_reads sourceAt read readValue
      rw [origin copy head found] at readAtSource
      rw [copied.byte_frame (fun c member same => later ⟨c, member, same⟩), ← found]
      exact (State.store_byte_written _ _ old value oldAt).trans readAtSource.symm

theorem CollectionCellsCopied.preserves_rows {mir : CollectionMIR} {valid : mir.layout.Valid}
    {storage target : CollectionStorage}
    (copied : CollectionCellsCopied
      (storage.copyCells target (mir.collection valid storage) (mir.collection valid target) rfl)
      scope env state locals inner steps final)
    (freshOwner : target.owner ≠ storage.owner) (fits : storage.length ≤ target.capacity)
    {row : Nat} (within : row < storage.length) (column : Fin mir.fields.length) :
    final.byte ⟨target.owner, (mir.collection valid target).cellOffset row column⟩ =
      state.byte ⟨storage.owner, (mir.collection valid storage).cellOffset row column⟩ := by
  apply copied.transfers_byte
  · intro cell member collision
    simp only [CollectionStorage.copyCells, List.mem_flatMap, List.mem_range, List.mem_map] at member
    obtain ⟨other, bound, field, _, rfl⟩ := member
    exact freshOwner (congrArg ByteLocation.allocation collision)
  · intro cell member collision
    simp only [CollectionStorage.copyCells, List.mem_flatMap, List.mem_range, List.mem_map] at member
    obtain ⟨other, bound, field, _, rfl⟩ := member
    have sameOffset := congrArg ByteLocation.offset collision
    have same := (collectionSlot_eq_iff valid (Nat.lt_of_lt_of_le bound fits)
      (Nat.lt_of_lt_of_le within fits) field.isLt column.isLt).mp sameOffset
    have fieldSame : field = column := Fin.ext same.2
    simp only [same.1, fieldSame]
  · simp only [CollectionStorage.copyCells, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨_, ⟨row, within, column, List.mem_finRange _, rfl⟩, rfl⟩

theorem CollectionCellsCopied.relocation_preflight {mir : CollectionMIR} {valid : mir.layout.Valid}
    {storage target : CollectionStorage}
    (allocated : Runs initial (target.entry (mir.collection valid target)) entered)
    (copied : CollectionCellsCopied
      (storage.copyCells target (mir.collection valid storage) (mir.collection valid target) rfl)
      scope env entered locals inner steps before)
    (destroyed : Step before (.destroy storage.owner) after) :
    initial.Unreserved storage.owner := by
  obtain ⟨_, _, _, enteredViews⟩ := CollectionStorage.entry_granted allocated
  have views := copied.views_unchanged.trans enteredViews
  cases destroyed with
  | destroy found unreserved =>
    simpa only [State.Unreserved, views] using unreserved

theorem CollectionCellsCopied.relocation_preserves_rows {mir : CollectionMIR} {valid : mir.layout.Valid}
    {storage target : CollectionStorage}
    (allocated : Runs initial (target.entry (mir.collection valid target)) entered)
    (copied : CollectionCellsCopied
      (storage.copyCells target (mir.collection valid storage) (mir.collection valid target) rfl)
      scope env entered locals inner steps before)
    (destroyed : Step before (.destroy storage.owner) after)
    (freshOwner : target.owner ≠ storage.owner) (fits : storage.length ≤ target.capacity)
    {row : Nat} (within : row < storage.length) (column : Fin mir.fields.length) :
    after.byte ⟨target.owner, (mir.collection valid target).cellOffset row column⟩ =
      initial.byte ⟨storage.owner, (mir.collection valid storage).cellOffset row column⟩ := by
  obtain ⟨_, granted, allocations, _⟩ := CollectionStorage.entry_granted allocated
  cases granted with
  | granted step =>
    cases step
    cases destroyed
    rw [Representation.State.removeOwner_byte_other _ _ _ freshOwner]
    rw [copied.preserves_rows freshOwner fits within column]
    simp [State.byte, State.allocation, allocations, State.addAllocation, freshOwner]

theorem lowerCollectionCopy_executes (cells : List CollectionCellCopy) :
    ∀ {ctx : List Ty} {scope : CollectionScope ctx}
      {next : (inner : List Ty) → CollectionScope inner → Except Error (Code inner)}
      {code : Code ctx} {env : Env ctx} {state final : State} {steps : Program},
    lowerCollectionCopy cells ctx scope next = .ok code →
    Structured.Executes env state code steps final →
    ∃ (inner : List Ty) (locals : CollectionScope inner) (environment : Env inner)
      (copied : State) (copySteps tailSteps : Program) (tail : Code inner),
      CollectionCellsCopied cells scope env state locals environment copySteps copied ∧ steps = copySteps ++ tailSteps ∧
      next inner locals = .ok tail ∧ Structured.Executes environment copied tail tailSteps final := by
  induction cells with
  | nil =>
    intro ctx scope next code env state final steps lower ran
    exact ⟨ctx, scope, env, state, [], steps, code, .nil, rfl, lower, ran⟩
  | cons copy rest ih =>
    intro ctx scope next code env state final steps lower ran
    cases tailLower : lowerCollectionCopy rest (.byte :: ctx) scope.extendByte next with
    | error error => simp [lowerCollectionCopy, tailLower, bind, Except.bind] at lower
    | ok tail =>
      simp only [lowerCollectionCopy, tailLower, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at lower
      rw [← lower] at ran
      cases ran with
      | requireLocation sourceLocated sourceRun =>
        cases sourceRun with
        | read sourceStep sourceValue targetRun =>
          cases targetRun with
          | requireLocation targetLocated writing =>
            cases writing with
            | write evaluated targetStep tailRun =>
              have same := evaluated.agrees
              change _ = _ at same
              subst_vars
              obtain ⟨inner, locals, environment, copied, copySteps, tailSteps, continuation, copyRan, rfl, continued, ran⟩ :=
                ih tailLower tailRun
              exact ⟨inner, locals, environment, copied, _, tailSteps, continuation,
                .cons sourceLocated sourceStep rfl targetLocated targetStep copyRan, rfl, continued, ran⟩

private def lowerCollectionBlock (mir : CollectionMIR) (valid : mir.layout.Valid) :
    CollectionBlock → CollectionStorage → (ctx : List Ty) → CollectionScope ctx → Nat → CollectionContinuation →
      Except Error (Code ctx)
  | .done, storage, ctx, scope, _, tail => tail ctx storage scope
  | .letByte name value next, storage, _, scope, depth, tail =>
    lowerCollectionValue mir valid storage scope value fun inner bound captured =>
      lowerCollectionBlock mir valid next storage inner ((name, .byte captured) :: bound) depth tail
  | .assign place value next, storage, _, scope, depth, tail =>
    lowerCollectionValue mir valid storage scope value fun inner bound captured => do
      let lowered ← lowerCollectionBlock mir valid next storage inner bound depth tail
      place.lower mir valid storage bound .exclusive fun target =>
        .write target captured.term lowered
  | .branch left comparison right yes no next, storage, ctx, scope, depth, tail => do
    let a ← scope.index left
    let b ← scope.index right
    let continuation := fun (inner : List Ty) (storage : CollectionStorage) (locals : CollectionScope inner) =>
      lowerCollectionBlock mir valid next storage inner (locals.retain scope.length) depth tail
    let onTrue ← lowerCollectionBlock mir valid yes storage ctx scope depth continuation
    let onFalse ← lowerCollectionBlock mir valid no storage ctx scope depth continuation
    return lowerCollectionBranch comparison a b onTrue onFalse
  | .callback body next, storage, ctx, scope, depth, tail =>
    lowerCollectionBlock mir valid body storage ctx scope depth fun inner storage locals =>
      lowerCollectionBlock mir valid next storage inner (locals.retain scope.length) depth tail
  | .push root values next, storage, ctx, scope, depth, tail => do
    if root ≠ mir.root then throw (.unknownBinding root)
    if !mir.initial.isVector then throw (.invalidArgument "vec.push")
    let old := mir.collection valid storage
    let target := storage.pushTarget old
    let new := mir.collection valid target
    let append := target.append new storage.length values
    if storage.length < storage.capacity then
      let continuation ← lowerCollectionBlock mir valid next target ctx scope depth tail
      return Code.prepend append continuation
    else
      let copied ← lowerCollectionCopy (storage.copyCells target old new rfl) ctx scope fun inner locals => do
        let continuation ← lowerCollectionBlock mir valid next target inner locals depth tail
        return .instruction (.destroy storage.owner) (Code.prepend append continuation)
      return Code.prepend (target.entry new) copied
  | .view mode name place body next, storage, ctx, scope, depth, tail => do
    match place with
    | .binding parent =>
      let some (.view id authority) := scope.lookup parent | throw (.unknownView parent)
      if ¬ authority.Allows mode then throw (.invalidReborrow parent)
      lowerCollectionBlock mir valid body storage ctx (scope.reborrow parent name id mode) depth
        fun inner storage locals => lowerCollectionBlock mir valid next storage inner (locals.retain scope.length) depth tail
    | .slice root first stop =>
      if root ≠ mir.root then throw (.unknownBinding root)
      let firstBase ← first.lower scope
      let stopBase ← stop.lower scope
      return SliceEndpoint.dispatch firstBase fun firstValue =>
        SliceEndpoint.dispatch stopBase fun stopValue => checkedArm (do
          if ¬ (firstValue.toNat ≤ stopValue.toNat ∧ stopValue.toNat ≤ storage.length) then
            throw .resourceConflict
          let slice := CollectionSlice.ofEndpoints firstValue stopValue depth mode
          let collection := mir.collection valid storage
          let inside ← lowerCollectionBlock mir valid body storage ctx ((name, .slice slice) :: scope)
            (slice.nextView collection.fields) fun inner storage locals => do
              let continuation ← lowerCollectionBlock mir valid next storage inner (locals.retain scope.length) depth tail
              return Code.prepend (slice.release collection) continuation
          return Code.prepend (slice.reserve collection storage.handleBase) inside)
    | .cell .. =>
      let inside ← lowerCollectionBlock mir valid body storage ctx ((name, .view depth mode) :: scope) (depth + 1)
        fun inner storage locals => do
          let continuation ← lowerCollectionBlock mir valid next storage inner
            (locals.retain scope.length) depth tail
          return .instruction (.release depth) continuation
      place.lower mir valid storage scope mode fun target =>
        match target with
        | .handle id => .instruction (.reserve depth id mode) inside
        | .view _ => .unreachable
termination_by block _ _ _ _ _ => sizeOf block
decreasing_by all_goals simp_wf <;> omega

inductive CollectionBlockExecutes (mir : CollectionMIR) (valid : mir.layout.Valid) :
    {ctx : List Ty} → CollectionStorage → CollectionScope ctx → Env ctx → State → Nat → CollectionBlock →
      {inner : List Ty} → CollectionStorage → CollectionScope inner → Env inner → Program → State → Prop where
  | done : CollectionBlockExecutes mir valid storage scope env state depth .done storage scope env [] state
  | letByte :
      CollectionValueReads mir valid storage scope env state value locals inner captured readSteps middle →
      CollectionBlockExecutes mir valid storage ((name, .byte captured) :: locals) inner middle depth next
        afterStorage afterScope afterEnv nextSteps final →
      CollectionBlockExecutes mir valid storage scope env state depth (.letByte name value next)
        afterStorage afterScope afterEnv (readSteps ++ nextSteps) final
  | assign {target : AccessTarget} :
      CollectionValueReads mir valid storage scope env state value locals inner captured readSteps middle →
      CollectionPlaceAt mir valid storage locals inner middle .exclusive place target →
      Step middle (target.writeInstruction (captured.term.eval inner)) written →
      CollectionBlockExecutes mir valid storage locals inner written depth next afterStorage afterScope afterEnv nextSteps final →
      CollectionBlockExecutes mir valid storage scope env state depth (.assign place value next)
        afterStorage afterScope afterEnv (readSteps ++ target.writeInstruction (captured.term.eval inner) :: nextSteps) final
  | branch :
      CollectionIndexAt scope env left leftValue → CollectionIndexAt scope env right rightValue →
      CollectionBlockExecutes mir valid storage scope env state depth
        (if comparison.test leftValue rightValue then yes else no) joinedStorage locals inner branchSteps joined →
      CollectionBlockExecutes mir valid joinedStorage (locals.retain scope.length) inner joined depth next
        afterStorage afterScope afterEnv nextSteps final →
      CollectionBlockExecutes mir valid storage scope env state depth (.branch left comparison right yes no next)
        afterStorage afterScope afterEnv (branchSteps ++ nextSteps) final
  | callback :
      CollectionBlockExecutes mir valid storage scope env state depth body joinedStorage locals inner bodySteps returned →
      CollectionBlockExecutes mir valid joinedStorage (locals.retain scope.length) inner returned depth next
        afterStorage afterScope afterEnv nextSteps final →
      CollectionBlockExecutes mir valid storage scope env state depth (.callback body next)
        afterStorage afterScope afterEnv (bodySteps ++ nextSteps) final
  | pushInPlace (owns : root = mir.root) (vector : mir.initial.isVector = true)
      (spare : storage.length < storage.capacity)
      (targetIs : target = storage.pushTarget (mir.collection valid storage))
      (appendIs : append = target.append (mir.collection valid target) storage.length values) :
      Runs state append appended →
      CollectionBlockExecutes mir valid target scope env appended depth next
        afterStorage afterScope afterEnv nextSteps final →
      CollectionBlockExecutes mir valid storage scope env state depth (.push root values next)
        afterStorage afterScope afterEnv (append ++ nextSteps) final
  | pushRelocate (owns : root = mir.root) (vector : mir.initial.isVector = true)
      (full : ¬ storage.length < storage.capacity)
      (targetIs : target = storage.pushTarget (mir.collection valid storage))
      (entryIs : entry = target.entry (mir.collection valid target))
      (appendIs : append = target.append (mir.collection valid target) storage.length values) :
      Runs state entry allocated →
      CollectionCellsCopied (storage.copyCells target (mir.collection valid storage) (mir.collection valid target) rfl)
        scope env allocated locals inner copySteps copied →
      Step copied (.destroy storage.owner) retired →
      Runs retired append appended →
      CollectionBlockExecutes mir valid target locals inner appended depth next
        afterStorage afterScope afterEnv nextSteps final →
      CollectionBlockExecutes mir valid storage scope env state depth (.push root values next)
        afterStorage afterScope afterEnv (entry ++ copySteps ++ [.destroy storage.owner] ++ append ++ nextSteps) final
  | view {handle : HandleId} :
      CollectionPlaceAt mir valid storage scope env state mode place (.handle handle) →
      Step state (.reserve depth handle mode) opened →
      CollectionBlockExecutes mir valid storage ((name, .view depth mode) :: scope) env opened (depth + 1) body
        joinedStorage locals inner bodySteps leaving →
      Step leaving (.release depth) released →
      CollectionBlockExecutes mir valid joinedStorage (locals.retain scope.length) inner released depth next
        afterStorage afterScope afterEnv nextSteps final →
      CollectionBlockExecutes mir valid storage scope env state depth (.view mode name place body next)
        afterStorage afterScope afterEnv (.reserve depth handle mode :: bodySteps ++ .release depth :: nextSteps) final
  | reborrow {id : ViewId} :
      scope.lookup parent = some (.view id authority) → authority.Allows mode →
      CollectionBlockExecutes mir valid storage (scope.reborrow parent name id mode) env state depth body
        joinedStorage locals inner bodySteps leaving →
      CollectionBlockExecutes mir valid joinedStorage (locals.retain scope.length) inner leaving depth next
        afterStorage afterScope afterEnv nextSteps final →
      CollectionBlockExecutes mir valid storage scope env state depth (.view mode name (.binding parent) body next)
        afterStorage afterScope afterEnv (bodySteps ++ nextSteps) final
  | slice (owns : root = mir.root)
      (firstAt : CollectionEndpointAt scope env first firstValue)
      (stopAt : CollectionEndpointAt scope env stop stopValue)
      (ordered : firstValue.toNat ≤ stopValue.toNat) (within : stopValue.toNat ≤ storage.length) :
      Runs state ((CollectionSlice.ofEndpoints firstValue stopValue depth mode).reserve (mir.collection valid storage) storage.handleBase) opened →
      CollectionBlockExecutes mir valid storage ((name, .slice (CollectionSlice.ofEndpoints firstValue stopValue depth mode)) :: scope) env opened
        ((CollectionSlice.ofEndpoints firstValue stopValue depth mode).nextView mir.fields.length)
        body joinedStorage locals inner bodySteps leaving →
      Runs leaving ((CollectionSlice.ofEndpoints firstValue stopValue depth mode).release (mir.collection valid storage)) released →
      CollectionBlockExecutes mir valid joinedStorage (locals.retain scope.length) inner released depth next
        afterStorage afterScope afterEnv nextSteps final →
      CollectionBlockExecutes mir valid storage scope env state depth (.view mode name (.slice root first stop) body next)
        afterStorage afterScope afterEnv (
          (CollectionSlice.ofEndpoints firstValue stopValue depth mode).reserve (mir.collection valid storage) storage.handleBase ++
            bodySteps ++ (CollectionSlice.ofEndpoints firstValue stopValue depth mode).release (mir.collection valid storage) ++
            nextSteps) final

private def CollectionBlockContinues (mir : CollectionMIR) (valid : mir.layout.Valid)
    (storage : CollectionStorage) (scope : CollectionScope ctx) (env : Env ctx) (state : State)
    (depth : Nat) (block : CollectionBlock) (continuation : CollectionContinuation) (steps : Program) (final : State) : Prop :=
  ∃ (inner : List Ty) (afterStorage : CollectionStorage) (locals : CollectionScope inner) (environment : Env inner)
    (beforeTail : State) (bodySteps tailSteps : Program) (tail : Code inner),
    CollectionBlockExecutes mir valid storage scope env state depth block afterStorage locals environment bodySteps beforeTail ∧
      steps = bodySteps ++ tailSteps ∧ continuation inner afterStorage locals = .ok tail ∧
      Structured.Executes environment beforeTail tail tailSteps final

theorem lowerCollectionBlock_executes (mir : CollectionMIR) (valid : mir.layout.Valid) (block : CollectionBlock) :
    ∀ {storage : CollectionStorage} {ctx : List Ty} {scope : CollectionScope ctx} {depth : Nat} {continuation : CollectionContinuation}
      {code : Code ctx} {env : Env ctx} {state final : State} {steps : Program},
    lowerCollectionBlock mir valid block storage ctx scope depth continuation = .ok code →
    Structured.Executes env state code steps final →
    CollectionBlockContinues mir valid storage scope env state depth block continuation steps final := by
  induction block <;> intro storage ctx scope depth continuation code env state final steps lowered ran
  case done =>
    rw [lowerCollectionBlock] at lowered
    exact ⟨ctx, storage, scope, env, state, [], steps, code, .done, rfl, lowered, ran⟩
  case letByte name value next ih =>
    rw [lowerCollectionBlock] at lowered
    obtain ⟨_, _, _, _, _, reads, _, _, observed, rfl, compiled, executed⟩ :=
      lowerCollectionValue_executes lowered ran
    obtain ⟨inner, afterStorage, locals, environment, middle, nextSteps, tailSteps, tail, nextRan, rfl, tailCode, tailRan⟩ :=
      ih compiled executed
    exact ⟨inner, afterStorage, locals, environment, middle, reads ++ nextSteps, tailSteps, tail,
      .letByte observed nextRan, (List.append_assoc ..).symm, tailCode, tailRan⟩
  case assign place value next ih =>
    rw [lowerCollectionBlock] at lowered
    obtain ⟨inner, locals, environment, captured, _, reads, _, _, observed, rfl, compiled, executed⟩ :=
      lowerCollectionValue_executes lowered ran
    cases nextCode : lowerCollectionBlock mir valid next storage inner locals depth continuation with
    | error err => simp [nextCode, bind, Except.bind] at compiled
    | ok body =>
      simp only [nextCode, bind, Except.bind] at compiled
      obtain ⟨target, resolved, accessed⟩ := CollectionPlace.lower_executes compiled executed
      cases accessed with
      | write evaluated stepped rest =>
        rw [← evaluated.agrees] at stepped
        obtain ⟨afterCtx, afterStorage, afterScope, afterEnv, last, nextSteps, tailSteps, tail, nextRan, rfl, tailCode, tailRan⟩ :=
          ih nextCode rest
        exact ⟨afterCtx, afterStorage, afterScope, afterEnv, last, reads ++ _ :: nextSteps, tailSteps, tail,
          .assign observed resolved stepped nextRan, by simp [evaluated.agrees, List.append_assoc], tailCode, tailRan⟩
  case branch left comparison right yes no next ihYes ihNo ihNext =>
    let rest : CollectionContinuation := fun inner storage locals =>
      lowerCollectionBlock mir valid next storage inner (locals.retain scope.length) depth continuation
    rw [lowerCollectionBlock] at lowered
    change (do
      let a ← scope.index left
      let b ← scope.index right
      let onTrue ← lowerCollectionBlock mir valid yes storage ctx scope depth rest
      let onFalse ← lowerCollectionBlock mir valid no storage ctx scope depth rest
      return lowerCollectionBranch comparison a b onTrue onFalse) = .ok code at lowered
    cases leftCode : scope.index left with
    | error err => simp [leftCode, bind, Except.bind] at lowered
    | ok a =>
      cases rightCode : scope.index right with
      | error err => simp [leftCode, rightCode, bind, Except.bind] at lowered
      | ok b =>
        cases yesCode : lowerCollectionBlock mir valid yes storage ctx scope depth rest with
        | error err => simp [leftCode, rightCode, yesCode, bind, Except.bind] at lowered
        | ok trueArm =>
          cases noCode : lowerCollectionBlock mir valid no storage ctx scope depth rest with
          | error err =>
            simp [leftCode, rightCode, yesCode, noCode, bind, Except.bind] at lowered
          | ok falseArm =>
            have same : lowerCollectionBranch comparison a b trueArm falseArm = code := by
              simpa [leftCode, rightCode, yesCode, noCode, bind, Except.bind,
                pure, Except.pure] using lowered
            have chosen := lowerCollectionBranch_executes (same.symm ▸ ran)
            have branchRan : CollectionBlockContinues mir valid storage scope env state depth
                (if comparison.test (a.term.eval env) (b.term.eval env) then yes else no) rest steps final := by
              cases outcome : comparison.test (a.term.eval env) (b.term.eval env)
              · exact ihNo noCode (by simpa only [outcome, Bool.false_eq_true, ite_false] using chosen)
              · exact ihYes yesCode (by simpa only [outcome, ite_true] using chosen)
            obtain ⟨_, _, _, _, _, branchSteps, _, _, selected, rfl, nextCode, nextExec⟩ := branchRan
            obtain ⟨inner, afterStorage, locals, environment, middle, nextSteps, tailSteps, tail, nextRan, rfl, tailCode, tailRan⟩ :=
              ihNext nextCode nextExec
            exact ⟨inner, afterStorage, locals, environment, middle, branchSteps ++ nextSteps, tailSteps, tail,
              .branch (scope.index_sound leftCode env) (scope.index_sound rightCode env) selected nextRan,
              (List.append_assoc ..).symm, tailCode, tailRan⟩
  case callback body next ihBody ihNext =>
    rw [lowerCollectionBlock] at lowered
    obtain ⟨_, _, _, _, _, bodySteps, _, _, bodyRan, rfl, nextCode, nextRun⟩ := ihBody lowered ran
    obtain ⟨afterCtx, afterStorage, afterScope, afterEnv, middle, nextSteps, tailSteps, tail, nextRan, rfl, tailCode, tailRan⟩ :=
      ihNext nextCode nextRun
    exact ⟨afterCtx, afterStorage, afterScope, afterEnv, middle, bodySteps ++ nextSteps, tailSteps, tail,
      .callback bodyRan nextRan, (List.append_assoc ..).symm, tailCode, tailRan⟩
  case push root values next ih =>
    rw [lowerCollectionBlock] at lowered
    by_cases owns : root = mir.root
    · cases vector : mir.initial.isVector
      · simp [owns, vector, bind, Except.bind] at lowered
      · let old := mir.collection valid storage
        let target := storage.pushTarget old
        let new := mir.collection valid target
        let append := target.append new storage.length values
        let retire : (inner : List Ty) → CollectionScope inner → Except Error (Code inner) :=
          fun inner locals => do
            let next ← lowerCollectionBlock mir valid next target inner locals depth continuation
            return .instruction (.destroy storage.owner) (Code.prepend append next)
        simp only [owns, ne_eq, not_true_eq_false, ↓reduceIte, vector, Bool.not_true] at lowered
        by_cases spare : storage.length < storage.capacity
        · change (if storage.length < storage.capacity then
              (do
                let next ← lowerCollectionBlock mir valid next target ctx scope depth continuation
                return Code.prepend append next)
            else _) = .ok code at lowered
          rw [ite_eq_left spare] at lowered
          cases nextCode : lowerCollectionBlock mir valid next target ctx scope depth continuation with
          | error err => simp [nextCode, bind, Except.bind] at lowered
          | ok nextCodeValue =>
            simp only [nextCode, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at lowered
            rw [← lowered] at ran
            obtain ⟨_, _, rfl, appended, nextRun⟩ := ran.prepend_split append
            obtain ⟨inner, afterStorage, locals, environment, last, nextSteps, tailSteps, tail, nextRan, rfl, tailCode,
              tailRan⟩ := ih nextCode nextRun
            exact ⟨inner, afterStorage, locals, environment, last, append ++ nextSteps, tailSteps, tail,
              .pushInPlace owns vector spare rfl rfl appended nextRan, (List.append_assoc ..).symm, tailCode, tailRan⟩
        · change (if storage.length < storage.capacity then _ else
              (do
                let copied ← lowerCollectionCopy (storage.copyCells target old new rfl) ctx scope retire
                return Code.prepend (target.entry new) copied)) = .ok code at lowered
          rw [ite_eq_right spare] at lowered
          cases copyCode : lowerCollectionCopy (storage.copyCells target old new rfl) ctx scope retire with
          | error err => simp [copyCode, bind, Except.bind] at lowered
          | ok copyCodeValue =>
            simp only [copyCode, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at lowered
            rw [← lowered] at ran
            obtain ⟨_, _, rfl, allocated, copyRun⟩ := ran.prepend_split (target.entry new)
            obtain ⟨inner, locals, environment, _, copySteps, _, cut, copied, rfl, retireCode, retireRun⟩ :=
              lowerCollectionCopy_executes _ copyCode copyRun
            cases nextCode : lowerCollectionBlock mir valid next target inner locals depth continuation with
            | error err => simp [retire, nextCode, bind, Except.bind] at retireCode
            | ok nextCodeValue =>
              simp only [retire, nextCode, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at retireCode
              rw [← retireCode] at retireRun
              cases retireRun with
              | instruction destroyed appendRun =>
                obtain ⟨_, _, rfl, appended, nextRun⟩ := appendRun.prepend_split append
                obtain ⟨afterCtx, afterStorage, afterScope, afterEnv, last, nextSteps, tailSteps, tail, nextRan, rfl,
                  tailCode, tailRan⟩ := ih nextCode nextRun
                exact ⟨afterCtx, afterStorage, afterScope, afterEnv, last, _, tailSteps, tail,
                  .pushRelocate owns vector spare rfl rfl rfl allocated copied destroyed appended nextRan,
                  by simp only [old, new, target, append, List.append_assoc, List.cons_append, List.nil_append],
                  tailCode, tailRan⟩
    · simp [owns, bind, Except.bind] at lowered
  case view mode name place body next ihBody ihNext =>
    cases place with
    | binding parent =>
      cases found : scope.lookup parent with
      | none => simp [lowerCollectionBlock, found] at lowered
      | some binding =>
        cases binding with
        | byte value => simp [lowerCollectionBlock, found] at lowered
        | slice range => simp [lowerCollectionBlock, found] at lowered
        | suspended => simp [lowerCollectionBlock, found] at lowered
        | view id authority =>
          by_cases allowed : authority.Allows mode
          · simp only [lowerCollectionBlock, found, allowed, not_true_eq_false, ↓reduceIte] at lowered
            obtain ⟨_, _, _, _, _, bodySteps, _, _, insideRan, rfl, nextCode, nextRun⟩ := ihBody lowered ran
            obtain ⟨afterCtx, afterStorage, afterScope, afterEnv, middle, nextSteps, tailSteps, tail, nextRan, rfl, tailCode, tailRan⟩ :=
              ihNext nextCode nextRun
            exact ⟨afterCtx, afterStorage, afterScope, afterEnv, middle, bodySteps ++ nextSteps, tailSteps, tail,
              .reborrow found allowed insideRan nextRan, (List.append_assoc ..).symm, tailCode, tailRan⟩
          · simp [lowerCollectionBlock, found, allowed, bind, Except.bind] at lowered
    | slice root first stop =>
      by_cases owns : root = mir.root
      · cases firstCode : first.lower scope with
        | error err => simp [lowerCollectionBlock, owns, firstCode, bind, Except.bind] at lowered
        | ok firstBase =>
          cases stopCode : stop.lower scope with
          | error err => simp [lowerCollectionBlock, owns, firstCode, stopCode, bind, Except.bind] at lowered
          | ok stopBase =>
            simp only [lowerCollectionBlock, owns, ne_eq, not_true_eq_false, ↓reduceIte,
              firstCode, stopCode, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at lowered
            rw [← lowered] at ran
            obtain ⟨firstValue, firstAt, restRun⟩ := SliceEndpoint.dispatch_executes firstCode ran
            obtain ⟨stopValue, stopAt, armed⟩ := SliceEndpoint.dispatch_executes stopCode restRun
            obtain ⟨selected, selectedCode, selectedRun⟩ := checkedArm_executes armed
            by_cases bounds : firstValue.toNat ≤ stopValue.toNat ∧ stopValue.toNat ≤ storage.length
            · let range := CollectionSlice.ofEndpoints firstValue stopValue depth mode
              let collection := mir.collection valid storage
              let close : CollectionContinuation := fun inner storage locals => do
                let tail ← lowerCollectionBlock mir valid next storage inner (locals.retain scope.length) depth continuation
                return Code.prepend (range.release collection) tail
              rw [ite_eq_right (not_not_intro bounds)] at selectedCode
              change (do
                let inside ← lowerCollectionBlock mir valid body storage ctx ((name, .slice range) :: scope)
                  (range.nextView collection.fields) close
                return Code.prepend (range.reserve collection storage.handleBase) inside) = .ok selected at selectedCode
              cases bodyCode : lowerCollectionBlock mir valid body storage ctx ((name, .slice range) :: scope)
                  (range.nextView collection.fields) close with
              | error err => simp [bodyCode, bind, Except.bind] at selectedCode
              | ok inside =>
                have wrapped : Code.prepend (range.reserve collection storage.handleBase) inside = selected := by
                  simpa [bodyCode, bind, Except.bind, pure, Except.pure] using selectedCode
                rw [← wrapped] at selectedRun
                obtain ⟨_, _, rfl, opened, bodyRun⟩ := Structured.Executes.prepend_split _ selectedRun
                obtain ⟨inner, joinedStorage, locals, environment, _, bodySteps, _, releaseTail, insideRan, rfl, tailCode, tailRun⟩ :=
                  ihBody bodyCode bodyRun
                cases afterCode : lowerCollectionBlock mir valid next joinedStorage inner (locals.retain scope.length) depth continuation with
                | error err => simp [close, afterCode, bind, Except.bind] at tailCode
                | ok continuationCode =>
                  have same : Code.prepend (range.release collection) continuationCode = releaseTail := by
                    simpa [close, afterCode, bind, Except.bind, pure, Except.pure] using tailCode
                  rw [← same] at tailRun
                  obtain ⟨_, _, rfl, released, nextExecution⟩ := Structured.Executes.prepend_split _ tailRun
                  obtain ⟨afterCtx, afterStorage, afterScope, afterEnv, middle, nextSteps, tailSteps, tail, nextRan, rfl, tailCode, tailRan⟩ :=
                    ihNext afterCode nextExecution
                  exact ⟨afterCtx, afterStorage, afterScope, afterEnv, middle, _, tailSteps, tail,
                    .slice owns firstAt stopAt bounds.1 bounds.2 opened insideRan released nextRan,
                    by simp only [range, collection, List.append_assoc], tailCode, tailRan⟩
            · simp [bounds] at selectedCode
      · simp [lowerCollectionBlock, owns, bind, Except.bind] at lowered
    | cell root index field =>
      let close : CollectionContinuation := fun inner storage locals => do
        let tail ← lowerCollectionBlock mir valid next storage inner (locals.retain scope.length) depth continuation
        return .instruction (.release depth) tail
      let place := CollectionPlace.cell root index field
      rw [lowerCollectionBlock] at lowered
      change (do
        let inside ← lowerCollectionBlock mir valid body storage ctx ((name, .view depth mode) :: scope) (depth + 1) close
        place.lower mir valid storage scope mode fun target =>
          match target with
          | .handle handle => .instruction (.reserve depth handle mode) inside
          | .view _ => .unreachable) = .ok code at lowered
      cases bodyCode : lowerCollectionBlock mir valid body storage ctx ((name, .view depth mode) :: scope) (depth + 1) close with
      | error err =>
        simp [bodyCode, bind, Except.bind] at lowered
      | ok inside =>
        simp only [bodyCode, bind, Except.bind] at lowered
        obtain ⟨target, resolved, opened⟩ := CollectionPlace.lower_executes lowered ran
        cases target with
        | view loan => cases opened
        | handle handle =>
          cases opened with
          | instruction entered bodyRun =>
            obtain ⟨inner, joinedStorage, locals, environment, _, bodySteps, _, releaseTail, insideRan, rfl, tailCode, tailRun⟩ :=
              ihBody bodyCode bodyRun
            cases afterCode : lowerCollectionBlock mir valid next joinedStorage inner (locals.retain scope.length) depth continuation with
            | error err => simp [close, afterCode, bind, Except.bind] at tailCode
            | ok continuationCode =>
              have same : (.instruction (.release depth) continuationCode : Code inner) = releaseTail := by
                simp only [close, afterCode, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at tailCode
                exact tailCode
              rw [← same] at tailRun
              cases tailRun with
              | instruction released nextExecution =>
                obtain ⟨afterCtx, afterStorage, afterScope, afterEnv, middle, nextSteps, tailSteps, tail, nextRan, rfl, tailCode, tailRan⟩ :=
                  ihNext afterCode nextExecution
                refine ⟨afterCtx, afterStorage, afterScope, afterEnv, middle, .reserve depth handle mode :: bodySteps ++
                  .release depth :: nextSteps, tailSteps, tail, .view resolved entered insideRan released nextRan,
                  ?_, tailCode, tailRan⟩
                simp [List.append_assoc]

private def CollectionMIR.lowerResult (mir : CollectionMIR) (valid : mir.layout.Valid) : CollectionContinuation :=
  fun _ storage scope => mir.result.lower mir valid storage scope .shared fun target =>
    .read target (.instruction (.destroy storage.owner) .finish)

private def CollectionMIR.lowerBody (mir : CollectionMIR) (valid : mir.layout.Valid) :
    Except Error (Code []) :=
  lowerCollectionBlock mir valid mir.body mir.initialStorage [] [] 0 (mir.lowerResult valid)

private def CollectionMIR.lower (mir : CollectionMIR) (valid : mir.layout.Valid) :
    Except Error (Code []) := do
  let body ← mir.lowerBody valid
  let entry := (mir.collection valid).entry mir.initialByte
  return Code.prepend entry body

structure VerifiedCollection (input : String) where
  parsed : ParsedCollection input
  lowered : Code []
  derivesCode : parsed.mir.lower parsed.layoutValid = .ok lowered
  checked : Structured.check {} lowered = true

def verifyCollection (input : String) : Except Error (VerifiedCollection input) := do
  let parsed ← parseCollection input
  if !decide parsed.mir.fields.Nodup then throw (.syntax "duplicate collection field")
  match lowered : parsed.mir.lower parsed.layoutValid with
  | .error error => throw error
  | .ok code =>
    if checked : Structured.check {} code = true then
      return ⟨parsed, code, lowered, checked⟩
    else throw .resourceConflict

def VerifiedCollection.run {input : String} (verified : VerifiedCollection input) : Option UInt8 := do
  let (_, final) ← Structured.runCode Env.empty {} verified.lowered
  final.observations.head?

private theorem VerifiedCollection.executed_body {input : String} (verified : VerifiedCollection input)
    {steps : Program} {final : State} (ran : Structured.Executes Env.empty {} verified.lowered steps final) :
    let mir := verified.parsed.mir
    let valid := verified.parsed.layoutValid
    let entry := (mir.collection valid).entry mir.initialByte
    ∃ state remaining body, steps = entry ++ remaining ∧ Runs {} entry state ∧
      mir.lowerBody valid = .ok body ∧ Structured.Executes Env.empty state body remaining final := by
  have derived := verified.derivesCode
  unfold CollectionMIR.lower at derived
  cases loweredBody : verified.parsed.mir.lowerBody verified.parsed.layoutValid with
  | error error => simp [loweredBody, bind, Except.bind] at derived
  | ok body =>
    simp only [loweredBody, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at derived
    rw [← derived] at ran
    obtain ⟨state, remaining, used, entered, executed⟩ := ran.prepend_split _
    exact ⟨state, remaining, body, used, entered, loweredBody, executed⟩

theorem VerifiedCollection.initial_memory {input : String} (verified : VerifiedCollection input)
    {steps : Program} {final : State} (ran : Structured.Executes Env.empty {} verified.lowered steps final) :
    let mir := verified.parsed.mir
    let collection := mir.collection verified.parsed.layoutValid
    let entry := collection.entry mir.initialByte
    ∃ state remaining, steps = entry ++ remaining ∧ Runs {} entry state ∧
      ByteCollectionRep state collection.owner collection.layout collection.length collection.fields mir.initialByte ∧
      ∀ row, row < collection.length → ∀ field : Fin collection.fields,
        state.handle (collection.cellOffset row field) =
          some ⟨⟨collection.owner, collection.cellOffset row field⟩, .exclusive⟩ := by
  obtain ⟨state, remaining, _, used, entered, _, _⟩ := verified.executed_body ran
  obtain ⟨representation, _, handles⟩ :=
    (verified.parsed.mir.collection verified.parsed.layoutValid).entry_correct (run_complete entered)
  exact ⟨state, remaining, used, entered, representation, handles⟩

/-- The collection's source trace includes its chosen layout, every source
statement, the final selected field read, and ownership teardown. -/
def CollectionExecutes (mir : CollectionMIR) (valid : mir.layout.Valid)
    (steps : Program) (final : State) (result : UInt8) : Prop :=
  let collection := mir.collection valid
  let entry := collection.entry mir.initialByte
  ∃ (entered beforeResult afterRead : State) (ctx : List Ty) (scope : CollectionScope ctx) (env : Env ctx)
      (storage : CollectionStorage) (target : AccessTarget) (bodySteps : Program),
    Runs {} entry entered ∧
      ByteCollectionRep entered collection.owner collection.layout collection.length collection.fields mir.initialByte ∧
      CollectionBlockExecutes mir valid mir.initialStorage [] Env.empty entered 0 mir.body storage scope env bodySteps beforeResult ∧
      CollectionPlaceAt mir valid storage scope env beforeResult .shared mir.result target ∧
      Step beforeResult target.readInstruction afterRead ∧ afterRead = beforeResult.observe result ∧
      Step afterRead (.destroy storage.owner) final ∧ steps = entry ++ bodySteps ++
        [target.readInstruction, .destroy storage.owner]

theorem VerifiedCollection.source_execution {input : String} (verified : VerifiedCollection input)
    {steps : Program} {final : State} (ran : Structured.Executes Env.empty {} verified.lowered steps final) :
    ∃ result, CollectionExecutes verified.parsed.mir verified.parsed.layoutValid steps final result ∧
      verified.run = some result := by
  let mir := verified.parsed.mir
  let valid := verified.parsed.layoutValid
  let collection := mir.collection valid
  obtain ⟨entered, _, body, used, initial, lowered, executed⟩ := verified.executed_body ran
  have represented := (collection.entry_correct (run_complete initial)).1
  obtain ⟨ctx, storage, scope, env, beforeResult, bodySteps, _, _, bodyRan, finished, tailCode, tailRan⟩ :=
    lowerCollectionBlock_executes mir valid mir.body lowered executed
  obtain ⟨target, resolved, output⟩ := CollectionPlace.lower_executes tailCode tailRan
  cases output with
  | read readStep observed rest =>
    cases rest with
    | instruction destroyed done =>
      cases done
      refine ⟨_, ⟨entered, beforeResult, _, ctx, scope, env, storage, target, bodySteps, initial,
        represented, bodyRan, resolved, readStep, observed, destroyed, ?_⟩, ?_⟩
      · rw [used, finished, List.append_assoc]
      · cases destroyed
        simp [VerifiedCollection.run, ran.agrees, bind, State.removeOwner, observed, State.observe]

theorem VerifiedCollection.execute_correct {input : String} (verified : VerifiedCollection input) :
    ∃ steps final value, Structured.Executes Env.empty {} verified.lowered steps final ∧
      CollectionExecutes verified.parsed.mir verified.parsed.layoutValid steps final value ∧
      final.views = [] ∧ verified.run = some value := by
  obtain ⟨steps, final, ran, closed⟩ := Structured.check_executes _ Env.empty {} verified.checked
  obtain ⟨value, program, observed⟩ := verified.source_execution ran
  exact ⟨steps, final, value, ran, program, closed, observed⟩

theorem VerifiedCollection.prefix_safe {input : String} (verified : VerifiedCollection input)
    {first rest : Program} {final : State}
    (ran : Structured.Executes Env.empty {} verified.lowered (first ++ rest) final) :
    ∃ middle, Runs {} first middle ∧ Runs middle rest final ∧ final.views = [] ∧
      middle.OwnersValid ∧ middle.ReferencesLive ∧ middle.ViewsCompatible :=
  Structured.checked_prefix_safe verified.checked ran

structure MatchingCollectionMIR (input text : String) where
  accepted : VerifiedCollection input
  decoded : decodeCanonicalMIR text = .ok accepted.parsed.mir

def verifyCollectionMIR (input text : String) : Except Error (MatchingCollectionMIR input text) := do
  let accepted ← verifyCollection input
  let matched ← matchCanonicalMIR text accepted.parsed.mir
  return ⟨accepted, matched.down⟩

theorem MatchingCollectionMIR.corresponds {input text : String} (matching : MatchingCollectionMIR input text) :
    decodeCanonicalMIR text = .ok matching.accepted.parsed.mir ∧
      tokens input = matching.accepted.parsed.mir.tokens ∧
        ∃ steps final value, CollectionExecutes matching.accepted.parsed.mir
          matching.accepted.parsed.layoutValid steps final value ∧ final.views = [] ∧
          matching.accepted.run = some value := by
  obtain ⟨steps, final, value, _, trace, closed, observed⟩ := matching.accepted.execute_correct
  exact ⟨matching.decoded, matching.accepted.parsed.spelled, steps, final, value, trace, closed, observed⟩

end Aethel.SourceVerification

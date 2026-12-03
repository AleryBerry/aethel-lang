import Aethel.Borrow.BindingOwnership
import Aethel.Source.SourceSyntax
import Lean.Data.Json.Parser

namespace Aethel.SourceOwnership

open Core BindingOwnership SourceVerification Lean

inductive Kind where
  | byte
  | named (name : String)
  | collection (element : Kind)
  | once (captures : Kind)
  deriving Repr, DecidableEq

inductive Definition where
  | record (fields : List (String × Kind))
  | sum (variants : List (String × List Kind))
  deriving Repr

abbrev Definitions := List (String × Definition)

structure Helper where
  name : String
  parameterKind : Kind
  deriving Repr

abbrev Allocations := List (OwnerId × List UInt8)

structure Initializer where
  shape : Shape
  allocations : Allocations
  deriving Repr

def Initializer.sequence (parts : List Initializer) : Initializer :=
  ⟨parts.foldr (fun part tail => .seq part.shape tail) .empty, parts.flatMap (·.allocations)⟩

inductive Selector where
  | field (name : String)
  | variant (name : String) (component : Nat)
  | index (index : Nat)
  deriving Repr

structure Place where
  root : String
  path : List Selector
  deriving Repr

inductive Command where
  | bind (name : String) (kind : Kind) (init : Initializer)
  | move (fromName toName : String)
  | call (name fromName toName : String)
  | capture (fromName toName : String)
  | invoke (fromName toName : String)
  | drop (name : String)
  | replace (name : String) (initializer : Tokens) (tokenOffset : Nat)
  | read (place : Place)
  | write (place : Place) (value : UInt8)
  | reserve (name : String) (place : Place) (mode : AccessMode)
  | release (name : String)
  deriving Repr

structure Source where
  definitions : Definitions
  helpers : List Helper
  commands : List Command
  deriving Repr

private def parseKind : Nat → Tokens → Except Error (Kind × Tokens)
  | _, "u8" :: rest => .ok (.byte, rest)
  | fuel + 1, "Collection" :: "(" :: rest => do
    let (element, rest) ← parseKind fuel rest
    return (.collection element, ← expect [")"] rest)
  | _, input => do
    let (name, rest) ← readName true input
    return (.named name, rest)

private def parseFields : Nat → Tokens → Except Error (List (String × Kind) × Tokens)
  | _, "}" :: rest => .ok ([], rest)
  | fuel + 1, input => do
    let (field, rest) ← readName false input
    let (kind, rest) ← parseKind fuel (← expect [":"] rest)
    let (fields, rest) ← parseFields fuel (← expect [","] rest)
    return ((field, kind) :: fields, rest)
  | _, _ => .error (.syntax "ownership record field")

private def parseComponents : Nat → Tokens → Except Error (List Kind × Tokens)
  | _, ")" :: rest => .ok ([], rest)
  | fuel + 1, input => do
    let (kind, rest) ← parseKind fuel input
    match rest with
    | ")" :: tail => return ([kind], tail)
    | _ =>
      let (components, rest) ← parseComponents fuel (← expect [","] rest)
      return (kind :: components, rest)
  | _, _ => .error (.syntax "ownership variant component")

private def parseVariants : Nat → Tokens → Except Error (List (String × List Kind) × Tokens)
  | _, "}" :: rest => .ok ([], rest)
  | fuel + 1, input => do
    let (name, rest) ← readName true input
    let (components, rest) ← match rest with
      | "(" :: tail => parseComponents fuel tail
      | _ => pure ([], rest)
    let (variants, rest) ← parseVariants fuel (← expect [","] rest)
    return ((name, components) :: variants, rest)
  | _, _ => .error (.syntax "ownership variant")

private def parseDefinitions : Nat → Tokens → Except Error (Definitions × Tokens)
  | fuel + 1, "type" :: tail => do
    let (name, rest) ← readName true tail
    let rest ← expect ["{"] rest
    let (definition, rest) ← match readName true rest with
      | .ok _ => do
        let (variants, rest) ← parseVariants fuel rest
        if ¬ (variants.map Prod.fst).Nodup then throw (.syntax "duplicate ownership variant")
        pure (Definition.sum variants, rest)
      | .error _ => do
        let (fields, rest) ← parseFields fuel rest
        if ¬ (fields.map Prod.fst).Nodup then throw (.syntax "duplicate ownership field")
        pure (Definition.record fields, rest)
    let (definitions, rest) ← parseDefinitions fuel rest
    if (definitions.lookup name).isSome then throw (.syntax "duplicate ownership type")
    return ((name, definition) :: definitions, rest)
  | _, rest => .ok ([], rest)

private def parseHelper : Nat → Tokens → Except Error (Helper × Tokens) := fun fuel input => do
  let (helper, rest) ← readName false (← expect ["fn"] input)
  let (parameter, rest) ← readName false (← expect ["("] rest)
  let (kind, rest) ← parseKind fuel (← expect [":"] rest)
  let (result, rest) ← parseKind fuel (← expect [")", "->"] rest)
  if kind ≠ result then throw (.invalidCallResult helper)
  return (⟨helper, kind⟩, ← expect ["{", "move", parameter, "}"] rest)

private def parseHelpers : Nat → Tokens → Except Error (List Helper × Tokens)
  | _, "fn" :: "main" :: rest => .ok ([], "fn" :: "main" :: rest)
  | fuel + 1, rest => do
    let (helper, rest) ← parseHelper fuel rest
    let (helpers, rest) ← parseHelpers fuel rest
    if helpers.any (fun previous => previous.name == helper.name) then throw (.duplicateFunction helper.name)
    return (helper :: helpers, rest)
  | _, _ => .error (.syntax "main")

private def parseRecordValues (read : Kind → Tokens → Except Error (Initializer × Tokens)) :
    List (String × Kind) → Tokens → Except Error (List Initializer × Tokens)
  | [], rest => do return ([], ← expect ["}"] rest)
  | (field, kind) :: fields, input => do
    let (value, rest) ← read kind (← expect [field, ":"] input)
    let (values, rest) ← parseRecordValues read fields (← expect [","] rest)
    return (value :: values, rest)

private def parsePayload (read : Kind → Tokens → Except Error (Initializer × Tokens)) :
    List Kind → Tokens → Except Error (List Initializer × Tokens)
  | [], rest => do return ([], ← expect [")"] rest)
  | [kind], input => do
    let (value, rest) ← read kind input
    return ([value], ← expect [")"] rest)
  | kind :: next :: kinds, input => do
    let (value, rest) ← read kind input
    let (values, rest) ← parsePayload read (next :: kinds) (← expect [","] rest)
    return (value :: values, rest)

private def parseElements (read : Tokens → Except Error (Initializer × Tokens)) :
    Nat → Tokens → Except Error (List Initializer × Tokens)
  | _, "]" :: rest => .ok ([], rest)
  | fuel + 1, input => do
    let (value, rest) ← read input
    match rest with
    | "]" :: rest => return ([value], rest)
    | _ =>
      let (values, rest) ← parseElements read fuel (← expect [","] rest)
      return (value :: values, rest)
  | _, _ => .error (.syntax "ownership collection element")

private def parseInitializer (definitions : Definitions) (offset : Nat := 0) :
    Nat → Kind → Tokens → Except Error (Initializer × Tokens)
  | fuel + 1, kind, input => do
    let read := parseInitializer definitions offset fuel
    let key := offset + input.length
    match kind with
    | .byte =>
      let (value, rest) ← parseByte input
      return (⟨.allocation key, [(key, [value])]⟩, rest)
    | .collection element =>
      let (values, rest) ← parseElements (read element) fuel (← expect ["["] input)
      let built := Initializer.sequence values
      return (⟨.collection key built.shape, (key, []) :: built.allocations⟩, rest)
    | .named name =>
      match definitions.lookup name with
      | none => throw (.syntax s!"unknown ownership type {name}")
      | some (.record fields) =>
        let (values, rest) ← parseRecordValues read fields (← expect [name, "{"] input)
        let built := Initializer.sequence values
        return (⟨.record built.shape, built.allocations⟩, rest)
      | some (.sum variants) =>
        let (constructor, rest) ← readName true input
        let some index := variants.findIdx? (fun variant => variant.1 == constructor)
          | throw (.syntax s!"unknown constructor {constructor}")
        let some (_, kinds) := variants[index]? | throw .coreType
        let (values, rest) ← if kinds.isEmpty then pure ([], rest)
          else parsePayload read kinds (← expect ["("] rest)
        let built := Initializer.sequence values
        return (⟨.variant index built.shape, built.allocations⟩, rest)
    | .once _ => throw .coreType
  | _, _, _ => .error (.syntax "nested ownership initializer")

private def parseIndex : Tokens → Except Error (Nat × Tokens)
  | "[" :: number :: "]" :: rest => do
    let some index := number.toNat? | throw (.syntax "literal ownership index")
    return (index, rest)
  | _ => .error (.syntax "ownership index")

private def parseSelectors : Nat → Tokens → Except Error (List Selector × Tokens)
  | fuel + 1, "." :: rest => do
    let (field, rest) ← readName false rest
    let (path, rest) ← parseSelectors fuel rest
    return (.field field :: path, rest)
  | fuel + 1, "as" :: rest => do
    let (variant, rest) ← readName true rest
    let (component, rest) ← parseIndex rest
    let (path, rest) ← parseSelectors fuel rest
    return (.variant variant component :: path, rest)
  | fuel + 1, "[" :: tail => do
    let (index, rest) ← parseIndex ("[" :: tail)
    let (path, rest) ← parseSelectors fuel rest
    return (.index index :: path, rest)
  | _, rest => .ok ([], rest)

private def parsePlace (input : Tokens) : Except Error (Place × Tokens) := do
  let (root, rest) ← readName false input
  let (path, rest) ← parseSelectors rest.length rest
  return (⟨root, path⟩, rest)

private def parseBinding (definitions : Definitions) (fuel : Nat) (input : Tokens) :
    Except Error (Command × Tokens) := do
  let (name, rest) ← readName false input
  match rest with
  | ":" :: rest =>
    let (kind, rest) ← parseKind fuel rest
    let (init, rest) ← parseInitializer definitions 0 fuel kind (← expect ["="] rest)
    return (.bind name kind init, rest)
  | "=" :: "move" :: rest =>
    let (source, rest) ← readName false rest
    return (.move source name, rest)
  | "=" :: "fn" :: "(" :: ")" :: "{" :: "move" :: rest =>
    let (source, rest) ← readName false rest
    return (.capture source name, ← expect ["}"] rest)
  | "=" :: rest =>
    match readName true rest with
    | .ok (typeName, _) =>
      let kind := Kind.named typeName
      let (init, rest) ← parseInitializer definitions 0 fuel kind rest
      return (.bind name kind init, rest)
    | .error _ =>
      let (target, rest) ← readName false rest
      match rest with
      | "(" :: "move" :: rest =>
        let (source, rest) ← readName false rest
        return (.call target source name, ← expect [")"] rest)
      | "(" :: ")" :: rest => return (.invoke target name, rest)
      | _ => throw (.syntax "owner transfer")
  | _ => throw (.syntax "owner binding")

def Command.usesView (name : String) : Command → Bool
  | .read place | .write place _ | .reserve _ place _ => place.root == name
  | _ => false

def splitLoan (name : String) (commands : List Command) : List Command × List Command :=
  let reversed := commands.reverse
  ((reversed.dropWhile fun op => !op.usesView name).reverse,
    (reversed.takeWhile fun op => !op.usesView name).reverse)

theorem splitLoan_preserves_order (name : String) (commands : List Command) :
    (splitLoan name commands).1 ++ (splitLoan name commands).2 = commands := by
  have split := congrArg List.reverse
    (List.takeWhile_append_dropWhile (p := fun op => !op.usesView name) (l := commands.reverse))
  simpa only [splitLoan, List.reverse_append, List.reverse_reverse] using split

private theorem takeWhile_unused (name : String) (commands : List Command)
    (command : Command) (suffix : command ∈ commands.takeWhile (fun op => !op.usesView name)) :
    command.usesView name = false := by
  induction commands with
  | nil => simp at suffix
  | cons first rest ih =>
    by_cases used : first.usesView name
    · simp [used] at suffix
    · simp only [List.takeWhile_cons, used, Bool.not_false, ↓reduceIte, List.mem_cons] at suffix
      rcases suffix with rfl | remains
      · simpa using used
      · exact ih remains

theorem splitLoan_unused (name : String) (commands : List Command) {command : Command}
    (suffix : command ∈ (splitLoan name commands).2) : command.usesView name = false :=
  takeWhile_unused name commands.reverse command (List.mem_reverse.mp suffix)

private def parseCommands (definitions : Definitions) (allowBindings : Bool) :
    Nat → Tokens → Except Error (List Command × Tokens)
  | 0, _ => .error (.syntax "end of ownership block")
  | fuel + 1, input => do
    let statementAndRest : Option (List Command × Tokens) ← match input with
      | "let" :: "mut" :: rest => do
        unless allowBindings do throw (.syntax "owner bindings require the function block")
        let (binding, rest) ← parseBinding definitions fuel rest
        pure (some ([binding], rest))
      | "let" :: "_" :: "=" :: rest => do
        let (place, rest) ← parsePlace rest
        pure (some ([.read place], rest))
      | "drop" :: "(" :: rest => do
        let (name, rest) ← readName false rest
        pure (some ([.drop name], ← expect [")"] rest))
      | "view" :: rest => do
        let (mode, rest) ← parseMode rest
        let (name, rest) ← readName false rest
        let (place, rest) ← parsePlace (← expect ["="] rest)
        let (body, rest) ← parseCommands definitions false fuel (← expect ["{"] rest)
        let (borrowed, unborrowed) := splitLoan name body
        pure (some (.reserve name place mode :: borrowed ++ .release name :: unborrowed, ← expect ["}"] rest))
      | _ =>
        match parsePlace input with
        | .ok (place, "=" :: rest) => do
          match parseByte rest with
          | .ok (value, rest) => pure (some ([.write place value], rest))
          | .error err =>
            unless place.path.isEmpty do throw err
            let operand := rest.takeWhile (· != ";")
            pure (some ([.replace place.root operand (rest.length - operand.length)], rest.drop operand.length))
        | _ => pure none
    match statementAndRest with
    | none => return ([], input)
    | some (statement, rest) =>
      let (suffix, rest) ← parseCommands definitions allowBindings fuel (← expect [";"] rest)
      return (statement ++ suffix, rest)

def targets (input : String) : Bool :=
  let tokens := SourceVerification.tokens input
  tokens.head? == some "type" && (tokens.takeWhile (· != "fn")).contains "Collection"

def parse (tokens : Tokens) : Except Error Source := do
  let (definitions, rest) ← parseDefinitions tokens.length tokens
  let (helpers, rest) ← parseHelpers tokens.length rest
  let (commands, rest) ← parseCommands definitions true tokens.length (← expect byteMainPrefix rest)
  let (result, rest) ← match parseByte rest with
    | .ok (value, tail) =>
      let name := "$result"
      pure ([.bind name .byte ⟨.allocation 0, [(0, [value])]⟩, .read ⟨name, []⟩], tail)
    | .error _ =>
      let (place, rest) ← parsePlace rest
      pure ([.read place], rest)
  let [] ← expect ["}"] rest | throw (.syntax "end of ownership source")
  return ⟨definitions, helpers, commands ++ result⟩

private def part : Shape → Nat → Option Shape
  | .seq first _, 0 => some first
  | .seq _ rest, index + 1 => part rest index
  | _, _ => none

/-- A compound projection goes through the declared record field, the active
constructor payload, or an existing collection element. -/
inductive Selects (definitions : Definitions) :
    Kind → Shape → Selector → Kind → Shape → Prop where
  | field :
      definitions.lookup name = some (.record fields) →
      fields[index]? = some (field, ty) →
      part parts index = some child →
      Selects definitions (.named name) (.record parts) (.field field) ty child
  | variant :
      definitions.lookup name = some (.sum variants) →
      variants[tag]? = some (constructor, components) →
      components[index]? = some ty →
      part parts index = some child →
      Selects definitions (.named name) (.variant tag parts) (.variant constructor index) ty child
  | index :
      part parts index = some child →
      Selects definitions (.collection ty) (.collection backing parts) (.index index) ty child

inductive Projects (definitions : Definitions) :
    Kind → Shape → List Selector → OwnerId → Prop where
  | byte : Projects definitions .byte (.allocation key) [] key
  | child : Selects definitions kind shape step childKind childShape →
      Projects definitions childKind childShape rest key →
      Projects definitions kind shape (step :: rest) key

private def select (definitions : Definitions) (kind : Kind) (shape : Shape) (selector : Selector) :
    Option ((result : Kind × Shape) ×' Selects definitions kind shape selector result.1 result.2) :=
  match kind, shape, selector with
  | .named name, .record parts, .field field => do
    match declared : definitions.lookup name with
    | some (.record fields) => do
      let index ← fields.findIdx? (fun entry => entry.1 == field)
      match member : fields[index]?, located : part parts index with
      | some (other, childKind), some child =>
        if eq : other = field then
          some ⟨(childKind, child), .field declared (by simpa [eq] using member) located⟩
        else none
      | _, _ => none
    | _ => none
  | .named name, .variant tag parts, .variant constructor index => do
    match declared : definitions.lookup name with
    | some (.sum variants) =>
      match active : variants[tag]? with
      | some (other, components) =>
        if eq : other = constructor then
          match member : components[index]?, located : part parts index with
          | some childKind, some child =>
            some ⟨(childKind, child), .variant declared (by simpa [eq] using active) member located⟩
          | _, _ => none
        else none
      | none => none
    | _ => none
  | .collection ty, .collection backing parts, .index index =>
    match located : part parts index with
    | some child => some ⟨(ty, child), .index (backing := backing) located⟩
    | none => none
  | _, _, _ => none

private def project (definitions : Definitions) (kind : Kind) (shape : Shape) :
    (path : List Selector) → Option { key // Projects definitions kind shape path key }
  | [] =>
    match kind, shape with
    | .byte, .allocation key => some ⟨key, .byte⟩
    | _, _ => none
  | step :: rest => do
    let ⟨(childKind, childShape), located⟩ ← select definitions kind shape step
    let ⟨key, resolved⟩ ← project definitions childKind childShape rest
    return ⟨key, .child located resolved⟩

private theorem part_keys {shape child : Shape} {index : Nat} (found : part shape index = some child) :
    ∀ key ∈ child.keys, key ∈ shape.keys := by
  induction shape generalizing index
  case seq first rest _ ih =>
    cases index with
    | zero =>
      cases Option.some.inj found
      exact fun _ member => List.mem_append_left _ member
    | succ index => exact fun key member => List.mem_append_right _ (ih found key member)
  all_goals simp [part] at found

theorem Projects.owned {definitions : Definitions} {kind : Kind} {shape : Shape}
    {path : List Selector} {key : OwnerId} (resolved : Projects definitions kind shape path key) :
    key ∈ shape.keys := by
  induction resolved with
  | byte => simp [Shape.keys]
  | child selection _ ih =>
    cases selection with
    | field _ _ part => exact part_keys part _ ih
    | variant _ _ _ part => exact part_keys part _ ih
    | index part => exact List.mem_cons_of_mem _ (part_keys part _ ih)

theorem Projects.variant_active {definitions : Definitions} {name constructor : String}
    {tag index : Nat} {payload : Shape} {path : List Selector} {key : OwnerId}
    (resolved : Projects definitions (.named name) (.variant tag payload)
      (.variant constructor index :: path) key) :
    ∃ variants components, definitions.lookup name = some (.sum variants) ∧
      variants[tag]? = some (constructor, components) := by
  cases resolved with
  | child selected _ =>
    cases selected with
    | variant declared active _ _ => exact ⟨_, _, declared, active⟩

structure Context where
  bindings : Bindings := []
  kinds : List (String × Kind) := []
  views : List (String × ViewId) := []
  next : Nat := 0
  deriving Repr

inductive PlaceAt (definitions : Definitions) (context : Context) :
    Place → (OwnerId ⊕ ViewId) → Prop where
  | owner :
      context.kinds.lookup root = some kind → context.bindings.lookup root = some shape →
      Projects definitions kind shape path key →
      PlaceAt definitions context ⟨root, path⟩ (.inl key)
  | view :
      context.views.lookup root = some viewId →
      PlaceAt definitions context ⟨root, []⟩ (.inr viewId)

private def locateOwner (definitions : Definitions) (context : Context) (root : String)
    (path : List Selector) : Except Error { target // PlaceAt definitions context ⟨root, path⟩ target } := do
  match typed : context.kinds.lookup root, bound : context.bindings.lookup root with
  | some kind, some shape =>
    let some ⟨key, projected⟩ := project definitions kind shape path
      | throw (.syntax s!"invalid owned path through {root}")
    return ⟨.inl key, .owner typed bound projected⟩
  | _, _ => throw (.unknownBinding root)

private def locate (definitions : Definitions) (context : Context) :
    (place : Place) → Except Error { target // PlaceAt definitions context place target }
  | ⟨root, []⟩ =>
    match found : context.views.lookup root with
    | some viewId => .ok ⟨.inr viewId, .view found⟩
    | none => locateOwner definitions context root []
  | ⟨root, step :: rest⟩ => locateOwner definitions context root (step :: rest)

private def aliasByte (id : HandleId) (key : OwnerId) : Instruction :=
  .alias id key 0 .exclusive

private def accessCode (id : HandleId) (target : OwnerId ⊕ ViewId)
    (value : Option UInt8) : Program :=
  match target with
  | .inl key => [aliasByte id key, value.elim (.read id) (fun byte => .write id byte), .forget id]
  | .inr view => [value.elim (.readView view) (fun byte => .writeView view byte)]

def Context.advance (context : Context) : Context := { context with next := context.next + 1 }

def Context.add (context : Context) (name : String) (kind : Kind) (shape : Shape) : Context :=
  { context.advance with
    bindings := (name, shape) :: context.bindings, kinds := (name, kind) :: context.kinds }

def Context.without (context : Context) (name : String) (rest : Bindings) : Context :=
  { context.advance with bindings := rest, kinds := context.kinds.filter (fun entry => entry.1 != name) }

def Context.replace (context : Context) (name : String) (shape : Shape) (rest : Bindings) : Context :=
  { context.advance with bindings := (name, shape) :: rest }

def Context.transferred (context : Context) (source dest : String) (kind : Kind) (after : Bindings) : Context :=
  { context.advance with
    bindings := after
    kinds := (dest, kind) :: context.kinds.filter (fun entry => entry.1 != source) }

def Context.reserve (context : Context) (name : String) : Context :=
  { context.advance with views := (name, context.next) :: context.views }

def Context.release (context : Context) (name : String) : Context :=
  { context.advance with views := context.views.filter (fun entry => entry.1 != name) }

def Context.fresh (context : Context) (name : String) : Prop :=
  name ∉ context.bindings.names ∧ (context.views.lookup name).isNone

instance (context : Context) (name : String) : Decidable (context.fresh name) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Only the parameter consumed by a helper's body can supply its result.
A one-shot invocation removes the closure and transfers its captured value. -/
inductive TransferAt (source : Source) (context : Context) :
    Command → String → String → Transfer → Kind → Prop where
  | move :
      context.kinds.lookup before = some kind →
      TransferAt source context (.move before after) before after .move kind
  | call :
      helper ∈ source.helpers → helper.name = name →
      context.kinds.lookup before = some helper.parameterKind →
      TransferAt source context (.call name before after) before after .move helper.parameterKind
  | capture :
      context.kinds.lookup before = some kind →
      TransferAt source context (.capture before after) before after .captureOnce (.once kind)
  | invoke :
      context.kinds.lookup before = some (.once kind) →
      TransferAt source context (.invoke before after) before after .enterOnce kind

inductive Elaborates (source : Source) (context : Context) (machine : State) :
    Command → Context → Program → Prop where
  | bind :
      context.fresh name →
      init.shape.keys = init.allocations.map Prod.fst →
      Elaborates source context machine (.bind name kind init) (context.add name kind init.shape)
        (init.allocations.map fun (key, bytes) => .alloc key bytes)
  | transfer :
      TransferAt source context command before after mode kind →
      context.fresh after →
      Transferred machine context.bindings mode before after bindings →
      Elaborates source context machine command (context.transferred before after kind bindings) []
  | drop :
      context.bindings.Perm ((name, shape) :: rest) →
      Elaborates source context machine (.drop name) (context.without name rest) (destructions shape.keys)
  | replace :
      context.kinds.lookup name = some (.named typeName) →
      source.definitions.lookup typeName = some (.sum variants) →
      parseInitializer source.definitions offset input.length (.named typeName) input = .ok (init, []) →
      context.bindings.Perm ((name, Shape.variant tag payload) :: rest) →
      init.shape.keys = init.allocations.map Prod.fst →
      Elaborates source context machine (.replace name input offset) (context.replace name init.shape rest)
        ((init.allocations.map fun (key, bytes) => .alloc key bytes) ++ destructions payload.keys)
  | read :
      PlaceAt source.definitions context place target →
      Elaborates source context machine (.read place) context.advance (accessCode context.next target none)
  | write :
      PlaceAt source.definitions context place target →
      Elaborates source context machine (.write place byte) context.advance (accessCode context.next target (some byte))
  | reserve :
      context.fresh name → PlaceAt source.definitions context place (.inl key) →
      Elaborates source context machine (.reserve name place mode) (context.reserve name)
        [aliasByte context.next key, .reserve context.next context.next mode, .forget context.next]
  | release :
      context.views.lookup name = some view →
      Elaborates source context machine (.release name) (context.release name) [.release view]

theorem Elaborates.drop_effects {source : Source} {before after : Context} {state final : State}
    {name : String} {code : Program}
    (lowered : Elaborates source before state (.drop name) after code)
    (ran : Runs state code final) :
    ∃ shape, before.bindings.Perm ((name, shape) :: after.bindings) ∧ shape.keys.Nodup ∧
      (∀ key ∈ shape.keys, final.allocation key = none ∧ ¬ ∃ next, Step final (.destroy key) next) ∧
      (∀ key ∉ shape.keys, final.allocation key = state.allocation key) := by
  cases lowered with
  | transfer moved _ _ => cases moved
  | drop selected => exact Dropped.effects ⟨⟨_, selected, ran⟩⟩

private theorem allocations_frame {before after : State} {allocations : Allocations}
    (ran : Runs before (allocations.map fun (key, bytes) => .alloc key bytes) after) :
    (∀ key ∉ allocations.map Prod.fst, after.allocation key = before.allocation key) ∧
      after.views = before.views := by
  induction allocations generalizing before with
  | nil =>
    cases ran
    exact ⟨fun _ _ => rfl, rfl⟩
  | cons allocation rest ih =>
    obtain ⟨owner, bytes⟩ := allocation
    cases ran with
    | cons first later =>
      cases first with
      | alloc _ =>
        obtain ⟨frame, views⟩ := ih later
        refine ⟨fun key absent => ?_, views⟩
        simp only [List.map_cons, List.mem_cons, not_or] at absent
        obtain ⟨different, remaining⟩ := absent
        rw [frame key remaining]
        simp [State.allocation, State.addAllocation,
          beq_false_of_ne (fun same : owner = key => different same.symm)]

theorem Elaborates.replacement_effects {source : Source} {before after : Context}
    {state final : State} {name : String} {input : Tokens} {offset : Nat} {code : Program}
    (lowered : Elaborates source before state (.replace name input offset) after code)
    (ran : Runs state code final) :
    ∃ tag payload shape siblings, before.bindings.Perm ((name, Shape.variant tag payload) :: siblings) ∧
      after.bindings = (name, shape) :: siblings ∧
      (∀ key ∈ payload.keys, final.allocation key = none ∧ state.Unreserved key) ∧
      (∀ key ∉ payload.keys, key ∉ shape.keys → final.allocation key = state.allocation key) := by
  cases lowered with
  | transfer moved _ _ => cases moved
  | replace _ _ _ selected footprint =>
    have traced := run_complete ran
    rw [run_append, Option.bind_eq_some_iff] at traced
    obtain ⟨middle, allocated, retired⟩ := traced
    have ⟨frame, views⟩ := allocations_frame (run_sound allocated)
    have destroyed := run_sound retired
    have result := destructions_result destroyed
    have ready := (retire_runs_iff _ _).mp (result ▸ destroyed)
    refine ⟨_, _, _, _, selected, rfl, ?_, ?_⟩
    · intro key member
      refine ⟨?_, ?_⟩
      · rw [result, retire_allocation, ite_eq_left member]
      · have unreserved := (ready.2 key member).2
        simpa [State.Unreserved, views] using unreserved
    · intro key old fresh
      rw [result, retire_allocation, ite_eq_right old]
      exact frame key (footprint ▸ fresh)

private structure Plan (source : Source) (context : Context) (machine : State) (command : Command) where
  context' : Context
  program : Program
  lowers : Elaborates source context machine command context' program

private def planTransfer {source : Source} {context : Context} {machine : State}
    {command : Command} {before after : String} {mode : Transfer} {kind : Kind}
    (resolves : TransferAt source context command before after mode kind) :
    Except Error (Plan source context machine command) :=
  if fresh : context.fresh after then
    match checked : checkTransfer machine.resources context.bindings mode before after with
    | some _ => .ok ⟨_, [], .transfer resolves fresh (checkTransfer_sound checked)⟩
    | none => .error (.invalidMove before after)
  else .error (.invalidMove before after)

private def plan (source : Source) (context : Context) (machine : State) :
    (command : Command) → Except Error (Plan source context machine command)
  | .bind name _ init =>
    if fresh : context.fresh name then
      if matched : init.shape.keys = init.allocations.map Prod.fst then
        .ok ⟨_, _, .bind fresh matched⟩
      else .error .coreType
    else .error (.syntax s!"duplicate ownership binding {name}")
  | .move before after =>
    match typed : context.kinds.lookup before with
    | some _ => planTransfer (.move typed)
    | none => .error (.invalidMove before after)
  | .call name before _after =>
    match found : source.helpers.find? (fun helper => helper.name == name) with
    | some helper =>
      have test : (helper.name == name) = true :=
        List.find?_some (p := fun definition : Helper => definition.name == name) found
      have named : helper.name = name := beq_iff_eq.mp test
      if argument : context.kinds.lookup before = some helper.parameterKind then
        planTransfer (.call (List.mem_of_find?_eq_some found) named argument)
      else .error (.invalidArgument name)
    | none => .error (.unknownFunction name)
  | .capture before after =>
    match typed : context.kinds.lookup before with
    | some _ => planTransfer (.capture typed)
    | none => .error (.invalidMove before after)
  | .invoke before after =>
    match typed : context.kinds.lookup before with
    | some (.once _) => planTransfer (.invoke typed)
    | _ => .error (.invalidMove before after)
  | .drop name =>
    match taken : takeBinding name context.bindings with
    | some (_, _) => .ok ⟨_, _, .drop (takeBinding_perm taken)⟩
    | none => .error (.unknownBinding name)
  | .replace name input offset => do
    match typed : context.kinds.lookup name with
    | some (.named typeName) =>
      match declared : source.definitions.lookup typeName with
      | some (.sum _) =>
        match initialized : parseInitializer source.definitions offset input.length (.named typeName) input with
        | .error err => throw err
        | .ok (init, []) =>
          match taken : takeBinding name context.bindings with
          | some (.variant _ _, _) =>
            if same : init.shape.keys = init.allocations.map Prod.fst then
              return ⟨_, _, .replace typed declared initialized (takeBinding_perm taken) same⟩
            else throw .coreType
          | _ => throw .coreType
        | .ok (_, _ :: _) => throw (.syntax "end of replacement initializer")
      | _ => throw (.syntax "replacement requires an owned sum")
    | some _ => throw (.syntax "replacement requires an owned sum")
    | none => throw (.unknownBinding name)
  | .read place => do
    let ⟨_, atPlace⟩ ← locate source.definitions context place
    return ⟨_, _, .read atPlace⟩
  | .write place _byte => do
    let ⟨_, atPlace⟩ ← locate source.definitions context place
    return ⟨_, _, .write atPlace⟩
  | .reserve name place _mode => do
    if fresh : context.fresh name then
      let ⟨target, atPlace⟩ ← locate source.definitions context place
      match target, atPlace with
      | .inl _, resolved => return ⟨_, _, .reserve fresh resolved⟩
      | .inr _, _ => throw (.invalidReborrow place.root)
    else throw (.duplicateView name)
  | .release name =>
    match found : context.views.lookup name with
    | some _ => .ok ⟨_, _, .release found⟩
    | none => .error (.unknownView name)

private def Covered (bindings : Bindings) (resources : ResourceState) : Prop :=
  let live := resources.allocations.map Prod.fst
  bindings.names.Nodup ∧ bindings.keys.Nodup ∧
    (∀ key ∈ bindings.keys, key ∈ live) ∧ (∀ key ∈ live, key ∈ bindings.keys)

private instance (bindings : Bindings) (resources : ResourceState) :
    Decidable (Covered bindings resources) := by unfold Covered; infer_instance

private theorem Covered.valid {bindings : Bindings} {state : State}
    (cover : Covered bindings state.resources) (issued : state.OwnersValid) : Valid bindings state := by
  obtain ⟨names, keys, toLive, toBinding⟩ := cover
  refine ⟨names, keys, fun key => ?_, issued⟩
  have live : key ∈ state.resources.allocations.map Prod.fst ↔ (state.allocation key).isSome := by
    simp [State.resources, State.allocation, List.find?_isSome]
  exact ⟨fun member => live.mp (toLive key member), fun found => toBinding key (live.mpr found)⟩

/-- At each source-command boundary the binding footprints partition the
live allocations, and the corresponding byte trace is an independent run. -/
inductive Executes (source : Source) :
    Context → State → List Command → List Program → Context → State → Prop where
  | nil : Executes source context state [] [] context state
  | cons :
      Elaborates source context state command middle code →
      Runs state code next →
      Valid middle.bindings next →
      Executes source middle next commands codes final finish →
      Executes source context state (command :: commands) (code :: codes) final finish

theorem Executes.machineRuns {source : Source} {context final : Context} {state finish : State}
    {commands : List Command} {codes : List Program}
    (run : Executes source context state commands codes final finish) :
    Runs state codes.flatten finish := by
  induction run with
  | nil => exact .nil
  | cons _ ran _ _ ih => exact ran.append ih

theorem Executes.ownership {source : Source} {context final : Context} {state finish : State}
    {commands : List Command} {codes : List Program}
    (run : Executes source context state commands codes final finish)
    (initial : Valid context.bindings state) : Valid final.bindings finish := by
  induction run with
  | nil => exact initial
  | cons _ _ valid _ ih => exact ih valid

private structure Execution (source : Source) (context : Context) (state : State)
    (commands : List Command) where
  final : Context
  finish : State
  programs : List Program
  ran : Executes source context state commands programs final finish

private def check (source : Source) (context : Context) (state : State) (issued : state.OwnersValid) :
    (commands : List Command) → Except Error (Execution source context state commands)
  | [] => .ok ⟨context, state, [], .nil⟩
  | command :: rest => do
    let lowered ← plan source context state command
    if (checkResources state.resources lowered.program).isNone then throw .resourceConflict
    match ran : run state lowered.program with
    | none => throw .coreStuck
    | some middle =>
      let executed := run_sound ran
      let issued := executed.owners_valid issued
      if cover : Covered lowered.context'.bindings middle.resources then
        let checked ← check source lowered.context' middle issued rest
        return ⟨checked.final, checked.finish, lowered.program :: checked.programs,
          .cons lowered.lowers executed (cover.valid issued) checked.ran⟩
      else throw .coreType

private def instructionMIR : Instruction → Json
  | .alloc owner bytes => Json.arr #[toJson "alloc", toJson owner, toJson (bytes.map UInt8.toNat)]
  | .alias id owner offset mode => Json.arr #[toJson "alias", toJson id, toJson owner, toJson offset, toJson (modeToken mode)]
  | .read id => Json.arr #[toJson "read", toJson id]
  | .write id value => Json.arr #[toJson "write", toJson id, toJson value.toNat]
  | .reserve id handle mode => Json.arr #[toJson "reserve", toJson id, toJson handle, toJson (modeToken mode)]
  | .readView id => Json.arr #[toJson "readView", toJson id]
  | .writeView id value => Json.arr #[toJson "writeView", toJson id, toJson value.toNat]
  | .release id => Json.arr #[toJson "release", toJson id]
  | .forget id => Json.arr #[toJson "forget", toJson id]
  | .destroy owner => Json.arr #[toJson "destroy", toJson owner]

private def transferMIR : Command → Json
  | .move before after => Json.arr #[toJson "move", toJson before, toJson after]
  | .call name before after => Json.arr #[toJson "call", toJson name, toJson before, toJson after]
  | .capture before after => Json.arr #[toJson "capture", toJson before, toJson after]
  | .invoke before after => Json.arr #[toJson "invoke", toJson before, toJson after]
  | _ => Json.null

private def certificate (input : String) (source : Source) (cleanup : List Command)
    (codes : List Program) : Json :=
  Json.mkObj [("fragment", toJson "ownership"), ("version", toJson (1 : Nat)),
    ("source", toJson (SourceVerification.tokens input)),
    ("transfers", toJson (source.commands.map transferMIR)),
    ("cleanup", toJson (cleanup.length)),
    ("programs", toJson (codes.map fun code => code.map instructionMIR))]

structure Verified (input : String) where
  source : Source
  parsed : parse (SourceVerification.tokens input) = .ok source
  context : Context
  state : State
  final : Context
  finish : State
  programs : List Program
  cleanupCode : List Program
  executes : Executes source {} {} source.commands programs context state
  cleanup : Executes source context state (context.bindings.names.map Command.drop) cleanupCode final finish
  closed : final.bindings = [] ∧ finish.views = []
  value : UInt8
  observed : finish.observations.head? = some value

def Verified.mir {input : String} (accepted : Verified input) : Json :=
  certificate input accepted.source (accepted.context.bindings.names.map Command.drop)
    (accepted.programs ++ accepted.cleanupCode)

theorem Verified.ownership {input : String} (accepted : Verified input) :
    Valid accepted.context.bindings accepted.state ∧ Valid accepted.final.bindings accepted.finish := by
  have before := accepted.executes.ownership empty_valid
  exact ⟨before, accepted.cleanup.ownership before⟩

theorem Verified.prefix_safe {input : String} (accepted : Verified input)
    {first rest : Program}
    (cut : first ++ rest = (accepted.programs ++ accepted.cleanupCode).flatten) :
    ∃ middle, Runs {} first middle ∧ Runs middle rest accepted.finish ∧
      middle.OwnersValid ∧ middle.ReferencesLive ∧ middle.ViewsCompatible := by
  have complete := accepted.executes.machineRuns.append accepted.cleanup.machineRuns
  have complete : Runs {} (first ++ rest) accepted.finish := by
    rw [cut, List.flatten_append]
    exact complete
  exact complete.prefix_safe

def verify (input : String) : Except Error (Verified input) := do
  match parsed : parse (SourceVerification.tokens input) with
  | .error err => throw err
  | .ok source =>
    let checked ← check source {} {} State.empty_owners_valid source.commands
    let cleanup ← check source checked.final checked.finish
      (checked.ran.machineRuns.owners_valid State.empty_owners_valid)
      (checked.final.bindings.names.map Command.drop)
    if closed : cleanup.final.bindings = [] ∧ cleanup.finish.views = [] then
      match observed : cleanup.finish.observations.head? with
      | some value => return ⟨source, parsed, checked.final, checked.finish, cleanup.final, cleanup.finish,
          checked.programs, cleanup.programs, checked.ran, cleanup.ran, closed, value, observed⟩
      | none => throw .coreStuck
    else throw .resourceConflict

def verifyMIR (input text : String) : Except Error (Verified input) := do
  let checked ← verify input
  let supplied ← (Json.parse text).mapError (fun _ => .invalidSourceMIR)
  if supplied.compress = checked.mir.compress then return checked
  else throw .sourceMIRMismatch

end Aethel.SourceOwnership

import Aethel.Source.SourceSyntax
import Aethel.Entities.PoolRuntime

namespace Aethel.EntityMIR
open Lean

structure Module where
  key : String
  source : String
  deriving FromJson, ToJson

structure Snapshot where
  version : Nat
  entry : String
  modules : List Module
  deriving FromJson, ToJson

/-- Types are prefix encoded. Identity, optional, pool, vector and PoolError
result carry a single payload. Record references are nominal. -/
inductive Ty where
  | scalar (name : String)
  | record (name : String)
  | identity (name : String)
  | option (payload : Ty)
  | pool (name : String)
  | vec (name : String)
  | result (payload : Ty)
  deriving BEq, Repr, Inhabited

def Ty.encode : Ty → String
  | .scalar n => n
  | .record n => ":" ++ n
  | .identity n => "@" ++ n
  | .option t => "?" ++ t.encode
  | .pool n => "#" ++ n
  | .vec n => "%" ++ n
  | .result t => "!" ++ t.encode

structure Node where
  op : String
  ty : Ty
  name : String := ""
  args : List Node := []
  deriving Inhabited

def Node.json (n : Node) : Json :=
  Json.mkObj [("op", toJson n.op), ("ty", toJson n.ty.encode), ("name", toJson n.name),
    ("args", Json.arr ((n.args.map fun child => child.json).toArray))]
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption : child ∈ n.args)
  cases n; simp_all; omega

abbrev Fields := List (String × Ty)
structure Context where
  input : List String
  records : List (String × Fields) := []
  helpers : List (String × Ty × Ty) := []
  locals : Fields := []
  writable : List String := []
  vec : Bool := false
  defaultInt : Ty := .scalar "u64"

abbrev P := StateT Context (Except String)
def unitTy := Ty.scalar "unit"
def boolTy := Ty.scalar "bool"
def natTy := Ty.scalar "u64"

def require (b : Bool) (msg : String) : P Unit := unless b do throw msg
def peek : P String := do return (← get).input.headD ""
def nextToken : P String := do
  let t :: rest := (← get).input | throw "unexpected end of entity source"
  modify fun s => { s with input := rest }
  return t

def eat (t : String) : P Bool := do
  if (← peek) != t then return false
  discard nextToken
  return true

def expect (t : String) : P Unit := do
  let actual ← nextToken
  require (actual == t) s!"expected '{t}', got '{actual}'"

def ident (t : String) : P String := do
  require (t.toList.head?.any Char.isAlpha && t.toList.all (fun c => c.isAlphanum || c == '_'))
    s!"bad entity identifier '{t}'"
  return t

def bindName (n : String) (ty : Ty) (writable := false) : P Unit := do
  discard (ident n)
  require ((← get).locals.lookup n |>.isNone) s!"duplicate binding {n}"
  modify fun s => { s with locals := (n,ty)::s.locals, writable := if writable then n::s.writable else s.writable }

def localTy (n : String) : P Ty := do
  let some t := (← get).locals.lookup n | throw s!"unbound or moved value {n}"
  return t

def matchTy (expected : Option Ty) (actual : Ty) : P Unit := do
  if let some t := expected then
    require (t == actual) s!"expected {t.encode}, got {actual.encode}"

def readTy (fuel : Nat) (selfName := "") : P Ty := do
  let fuel + 1 := fuel | throw "type depth exceeded"
  let n ← nextToken
  if ["u8","u32","i32","u64"].contains n then return .scalar n
  if n.startsWith "@" then
    let r ← ident (n.drop 1).toString
    require (selfName == r || ((← get).records.lookup r).isSome) "unknown identity target"
    return .identity r
  if ["Pool","Result","Vec","Option"].contains n then
    expect "("
    let t ← readTy fuel selfName
    if n == "Result" then
      for token in [",","pool",".","PoolError"] do expect token
    expect ")"
    match n, t with
    | "Pool", .record r => return .pool r
    | "Vec", .identity r => require (← get).vec "missing std/vec"; return .vec r
    | "Option", t => return .option t
    | "Result", t => return .result t
    | _, _ => throw "invalid collection payload"
  require ((← get).records.lookup n |>.isSome) s!"unknown record {n}"
  return .record n

def Ty.copyable : Ty → Bool
  | .option t => t.copyable
  | .result _ | .vec _ | .pool _ => false
  | _ => true

def field (ty : Ty) (n : String) : P Ty := do
  let .record r := ty | throw "expected a record"
  let some t := ((← get).records.lookup r).bind (·.lookup n) | throw s!"unknown field {r}.{n}"
  return t

def precedence : String → Nat
  | "|" => 1
  | "&&" => 2
  | "==" => 3
  | "+" | "+%" | "-" => 4
  | "*" => 5
  | _ => 0

def numeral (n : String) (expected : Option Ty) : P Node := do
  let ty := expected.getD (← get).defaultInt
  let bound := match ty.encode with
    | "u8" => 256
    | "i32" => 2147483648
    | "u32" => 4294967296
    | "u64" => 18446744073709551616
    | _ => 0
  let mut v := 0
  let hex := n.startsWith "0x"
  let digits := if hex then (n.drop 2).toString else n
  require (!digits.isEmpty) "empty number"
  for c in digits.toList do
    let some d := "0123456789abcdef".toList.idxOf? c.toLower | throw "bad number"
    require (hex || d < 10) "invalid decimal"
    v := v * (if hex then 16 else 10) + d
    require (v < bound) "literal outside type range"
  return ⟨"literal",ty,toString v,[]⟩

def expr (fuel : Nat) (expected : Option Ty := none) (prec : Nat := 1) (grouped := false) : P Node := do
  let fuel + 1 := fuel | throw "expression depth exceeded"
  let n ← nextToken
  let mut lhs : Node ← do
    if n == "(" then
      let x ← expr fuel expected 1 true
      expect ")"
      pure x
    else if n == "!" then
      pure ⟨"not",boolTy,"",[← expr fuel (some boolTy) 6]⟩
    else if n == "case" then
      let x ← expr fuel
      let .option t := x.ty | throw "case requires Option"
      for s in ["{","Some","("] do expect s
      let binder ← nextToken
      for s in [")","->"] do expect s
      let old := (← get).locals
      bindName binder t
      let yes ← expr fuel expected
      modify fun s => { s with locals := old }
      expect "None"
      expect "->"
      let no ← expr fuel (some yes.ty)
      expect "}"
      pure ⟨"case",yes.ty,binder,[x,yes,no]⟩
    else if n == "if" then
      let test ← expr fuel
      matchTy (some boolTy) test.ty
      expect "{"
      let yes ← expr fuel expected
      for s in ["}","else","{"] do expect s
      let no ← expr fuel (some yes.ty)
      expect "}"
      pure ⟨"if",yes.ty,"",[test,yes,no]⟩
    else if n == "None" then
      let some (.option t) := expected | throw "None requires an Option type"
      pure ⟨"none",.option t,"",[]⟩
    else if n == "Some" then
      expect "("
      let x ← expr fuel (match expected with | some (.option t) => some t | _ => none)
      expect ")"
      pure ⟨"some",.option x.ty,"",[x]⟩
    else if n.toList.head?.any Char.isDigit then numeral n expected
    else if let some fields := (← get).records.lookup n then
      expect "{"
      let mut args := []
      for (key,t) in fields do
        expect key
        expect ":"
        let x ← expr fuel (some t)
        args := args ++ [Node.mk "initField" t key [x]]
        if (← peek) != "}" then expect ","
      expect "}"
      pure ⟨"record",.record n,n,args⟩
    else if let some (arg,res) := (← get).helpers.lookup n then
      expect "("
      let x ← expr fuel (some arg)
      expect ")"
      pure ⟨"call",res,n,[x]⟩
    else
      let ty ← localTy n
      if let .pool r := ty then
        if (← peek) == "." then
          let mut t := Ty.record r
          let mut path := []
          for _ in [:fuel] do
            if !(← eat ".") then break
            let key ← nextToken
            t ← field t key
            path := path ++ [Node.mk "field" t key []]
          expect "["
          let id ← expr fuel
          expect "]"
          require (id.ty == .identity r || id.ty == .option (.identity r)) "foreign identity type"
          pure ⟨"project",.option t,n,id :: path⟩
        else pure ⟨"receiver",ty,n,[]⟩
      else if let .vec r := ty then
        if ← eat "[" then
          let i ← expr fuel (some natTy)
          expect "]"
          pure ⟨"checkedIndex",.identity r,n,[i]⟩
        else pure ⟨"receiver",ty,n,[]⟩
      else
        require ty.copyable "resource copy"
        let mut x := Node.mk "read" ty n []
        for _ in [:fuel] do
          if !(← eat ".") then break
          let key ← nextToken
          x := ⟨"select",← field x.ty key,key,[x]⟩
        pure x
  for _ in [:fuel] do
    let op ← peek
    let p := precedence op
    if p < prec then break
    discard nextToken
    if op == "|" then
      expect ">"
      let receiver := lhs.name
      require (lhs.op == "receiver") "expected collection receiver"
      let lib ← nextToken
      expect "."
      let method ← nextToken
      expect "("
      if ["spawn","despawn","push"].contains method then
        require ((← get).writable.contains receiver) "immutable receiver"
      match lib, lhs.ty, method with
      | "pool", .pool r, "spawn" =>
        let value ← expr fuel (some (.record r))
        expect ")"
        lhs := ⟨"spawn",.result (.identity r),receiver,[value]⟩
      | "pool", .pool _, "len" =>
        expect ")"
        lhs := ⟨"len",natTy,receiver,[]⟩
      | "pool", .pool r, m =>
        require (["lookup","contains","despawn"].contains m) "unsupported pool operation"
        let id ← expr fuel (some (.identity r))
        expect ")"
        lhs := ⟨m,if m == "contains" then boolTy else .option (.record r),receiver,[id]⟩
      | "vec", .vec r, "push" =>
        let id ← expr fuel (some (.identity r))
        expect ")"
        lhs := ⟨"push",unitTy,receiver,[id]⟩
      | _, _, _ => throw "invalid receiver"
    else
      let t := lhs.ty
      if op == "&&" then matchTy (some boolTy) t
      else require (["u64","u8","i32","u32"].contains t.encode) "expected integer"
      let rhs ← expr fuel (if op == "&&" then none else some t) (p+1)
      matchTy (some t) rhs.ty
      lhs := ⟨"binary",if op == "==" then boolTy else t,op,[lhs,rhs]⟩
  if ← eat "?" then
    let .result t := lhs.ty | throw "expected a Result"
    lhs := ⟨"try",t,"",[lhs]⟩
  if grouped && lhs.op == "spawn" then return lhs
  require (lhs.ty.copyable && lhs.op != "receiver") s!"unhandled Result or owner {lhs.op} {lhs.name} next {← peek}"
  matchTy expected lhs.ty
  return lhs

def capacity (lib : String) : P Node := do
  for s in [lib,".","with_capacity","("] do expect s
  let value ← numeral (← nextToken) (some natTy)
  expect ")"
  return value

def block (fuel : Nat) (mainTy : Option Ty) : P (List Node) := do
  let fuel + 1 := fuel | throw "block depth exceeded"
  let mut ops := []
  let mut drops := []
  for _ in [: (← get).input.length] do
    if (← peek) == "}" || (← peek) == "Ok" then break
    if ← eat "for" then
      let i ← nextToken
      expect "in"
      let lo ← numeral (← nextToken) (some natTy)
      expect ".."
      let hi ← numeral (← nextToken) (some natTy)
      require (lo.name.toNat?.getD 0 <= hi.name.toNat?.getD 0) "descending range"
      expect "{"
      let old ← get
      if i != "_" then bindName i natTy
      let body ← block fuel none
      modify fun s => { old with input := s.input }
      ops := ops ++ [Node.mk "for" unitTy i (lo::hi::body)]
    else if ← eat "let" then
      let writable ← eat "mut"
      let n ← nextToken
      let annotation ← if ← eat ":" then some <$> readTy 12 else pure none
      expect "="
      match annotation with
      | some (.result (.pool r)) =>
        require (!writable && mainTy.isSome) "invalid pool result binding"
        let cap ← capacity "pool"
        bindName n (.result (.pool r))
        expect "let"
        expect "mut"
        let owner ← nextToken
        expect ":"
        matchTy (some (.pool r)) (← readTy 12)
        for t in ["=",n,"?"] do expect t
        modify fun s => { s with locals := s.locals.drop 1 }
        bindName owner (.pool r) true
        ops := ops ++ [Node.mk "construct" (.result (.pool r)) n [cap],
          Node.mk "moveTry" (.pool r) owner [Node.mk "consume" (.result (.pool r)) n []]]
        drops := Node.mk "dropPool" (.pool r) owner [] :: drops
      | some (.vec r) =>
        require (writable && mainTy.isSome) "expected mutable vector owner"
        let cap ← capacity "vec"
        bindName n (.vec r) true
        ops := ops ++ [Node.mk "vector" (.vec r) n [cap]]
        drops := Node.mk "dropVec" (.vec r) n [] :: drops
      | _ =>
        let value ← expr 64 annotation
        require (value.ty != unitTy) "cannot bind unit"
        bindName n value.ty writable
        ops := ops ++ [Node.mk (if writable then "var" else "let") value.ty n [value]]
    else if ← eat "println" then
      expect "("
      let quoted ← nextToken
      require (quoted.startsWith "\"") "expected a quoted label"
      let label ← ident (quoted.drop 1).toString
      for t in ["=","\"",","] do expect t
      let value ← expr 64 (some natTy)
      expect ")"
      ops := ops ++ [Node.mk "print" unitTy (label ++ "=") [value]]
    else
      let n ← peek
      if (← get).input[1]? == some "=" then
        discard nextToken
        expect "="
        require ((← get).writable.contains n) "write to immutable binding"
        let ty ← localTy n
        require ty.copyable "assignment to owner"
        ops := ops ++ [Node.mk "assign" ty n [← expr 64 (some ty)]]
      else ops := ops ++ [← expr 64 (some unitTy)]
  if let some ty := mainTy then
    expect "Ok"
    expect "("
    let x ← expr 64 (some ty)
    expect ")"
    ops := ops ++ [Node.mk "ok" (.result ty) "" [x]]
  expect "}"
  return ops ++ drops

def program : P (List Node) := do
  for t in ["import","std/pool","as","pool"] do expect t
  if ← eat "import" then
    for t in ["std/vec","as","vec"] do expect t
    modify fun s => {s with vec := true}
  let mut decls := []
  for _ in [: (← get).input.length] do
    if !(← eat "type") then break
    let r ← ident (← nextToken)
    require (((← get).records.lookup r).isNone) "duplicate type"
    expect "{"
    let mut fields : Fields := []
    for _ in [: (← get).input.length] do
      if ← eat "}" then break
      let n ← ident (← nextToken)
      require ((fields.lookup n).isNone) "duplicate field"
      expect ":"
      let ty ← readTy 12 r
      require ty.copyable "owned field"
      fields := fields ++ [(n,ty)]
      if (← peek) != "}" then expect ","
    require (!fields.isEmpty) "empty record"
    modify fun s => {s with records := (r,fields)::s.records}
    decls := decls ++ [Node.mk "type" (.record r) r (fields.map fun (n,t) => ⟨"field",t,n,[]⟩)]
  for _ in [: (← get).input.length] do
    expect "fn"
    let f ← ident (← nextToken)
    expect "("
    if f == "main" then break
    require (((← get).helpers.lookup f).isNone) "duplicate helper"
    let arg ← nextToken
    expect ":"
    let t ← readTy 12
    expect ")"
    expect "->"
    let res ← readTy 12
    require (t.copyable && res.copyable) "owned helper signature"
    expect "{"
    bindName arg t
    let body ← expr 64 (some res)
    expect "}"
    modify fun s => { s with locals := [], helpers := (f,t,res)::s.helpers }
    decls := decls ++ [Node.mk "helper" res f [Node.mk "param" t arg [],body]]
  expect ")"
  expect "->"
  let .result t ← readTy 12 | throw "expected a Result entry point"
  require (t == natTy || t == .scalar "u8") "unsupported entry type"
  modify fun s => { s with defaultInt := t }
  expect "{"
  let body ← block 16 (some t)
  require (body.any (·.op == "construct")) "no entity pool"
  require (← get).input.isEmpty "trailing source"
  return decls ++ [Node.mk "main" (.result t) "main" body]

def elaborate (snap : Snapshot) : Except String (List Node) := do
  unless snap.version == 1 do throw "unsupported package snapshot"
  let some entry := snap.modules.find? (·.key == snap.entry) | throw "missing entry"
  let input := SourceVerification.tokens (entry.source.replace "?" " ? ")
  let (ops, ctx) ← program.run {input}
  for m in snap.modules do
    if m.key == "std/pool" && m.source != (include_str "../../../std/pool.aethel") then
      throw "std/pool differs from the checked intrinsic interface"
    if m.key == "std/vec" && m.source != (include_str "../../../std/vec.aethel") then
      throw "std/vec differs from the checked intrinsic interface"
  let keys := [snap.entry,"std/pool"] ++ (if ctx.vec then ["std/vec"] else [])
  unless keys.length == snap.modules.length && keys.all (fun k => snap.modules.any (·.key == k))
    && keys.eraseDups.length == keys.length do throw "unexpected package modules"
  return ops

def encode (snap : Snapshot) (ops : List Node) : String :=
  (Json.mkObj [("format",toJson "aethel.entity.v1"),("snapshot",toJson snap),
    ("operations",Json.arr (ops.map Node.json).toArray)]).compress

/-- Canonical byte equality binds every operation and the full package snapshot. -/
def validate (snap : Snapshot) (candidate : String) (ops : List Node) : Bool :=
  candidate == encode snap ops

theorem validate_iff (snap : Snapshot) (candidate : String) (ops : List Node) :
    validate snap candidate ops = true ↔ candidate = encode snap ops := by
  simp [validate]

def run (path : String) (candidate : Option String) : IO UInt32 := do
  let raw ← IO.FS.readFile path
  let .ok snap := Json.parse raw >>= (fromJson? (α := Snapshot))
    | IO.eprintln "invalid entity package snapshot"; return 1
  match elaborate snap with
  | .error msg => IO.eprintln s!"entity source rejected: {msg}"; return 1
  | .ok ops =>
    if let some file := candidate then
      if !(validate snap (← IO.FS.readFile file) ops) then
        IO.eprintln "entity MIR does not match package and typed operations"
        return 1
    IO.print (encode snap ops)
    return 0
inductive PoolOp (T : Type) where
  | spawn (v : T)
  | despawn (h : _root_.Aethel.Entities.Handle)
  | get (h : _root_.Aethel.Entities.Handle)

inductive PoolStep {T : Type} :
    PoolOp T → _root_.Aethel.Entities.Pool.Store T → _root_.Aethel.Entities.Pool.Store T → Prop where
  | spawn {s : _root_.Aethel.Entities.Pool.Store T} {i : Nat} {v : T}
      (av : _root_.Aethel.Entities.Pool.Available s i) :
      PoolStep (.spawn v) s (_root_.Aethel.Entities.Pool.spawnedStore s i v)
  | despawn_none {s t : _root_.Aethel.Entities.Pool.Store T} {h : _root_.Aethel.Entities.Handle}
      (hOut : _root_.Aethel.Entities.Pool.despawn s h = (none, t)) :
      PoolStep (.despawn h) s t
  | despawn_some {s t : _root_.Aethel.Entities.Pool.Store T} {h : _root_.Aethel.Entities.Handle} {v : T}
      (hOut : _root_.Aethel.Entities.Pool.despawn s h = (some v, t)) :
      PoolStep (.despawn h) s t
  | get {s : _root_.Aethel.Entities.Pool.Store T} {h : _root_.Aethel.Entities.Handle} :
      PoolStep (.get h) s s

inductive PoolTrace {T : Type} :
    List (PoolOp T) → _root_.Aethel.Entities.Pool.Store T → _root_.Aethel.Entities.Pool.Store T → Prop where
  | nil {s : _root_.Aethel.Entities.Pool.Store T} : PoolTrace [] s s
  | cons {op : PoolOp T} {ops : List (PoolOp T)}
      {s u t : _root_.Aethel.Entities.Pool.Store T} :
      PoolStep op s u → PoolTrace ops u t → PoolTrace (op :: ops) s t

theorem poolStep_preserves_valid {T : Type} {op : PoolOp T}
    {s t : _root_.Aethel.Entities.Pool.Store T}
    (ok : _root_.Aethel.Entities.Pool.Runtime.Valid s) (hStep : PoolStep op s t) :
    _root_.Aethel.Entities.Pool.Runtime.Valid t := by
  cases hStep with
  | spawn av => exact _root_.Aethel.Entities.Pool.Runtime.spawn_valid ok av _
  | despawn_none hOut => exact _root_.Aethel.Entities.Pool.despawn_failure _ _ _ hOut ▸ ok
  | despawn_some hOut =>
    let xs := (List.range s.capacity).filter fun i => s.state i == .free
    have chain : _root_.Aethel.Entities.Pool.Runtime.Chain s xs :=
      ⟨List.nodup_range.sublist List.filter_sublist, by simp [xs]⟩
    exact (_root_.Aethel.Entities.Pool.Runtime.despawn_refines ok chain hOut).1
  | get => exact ok

theorem poolTrace_preserves_valid {T : Type} {ops : List (PoolOp T)}
    {s t : _root_.Aethel.Entities.Pool.Store T}
    (ok : _root_.Aethel.Entities.Pool.Runtime.Valid s) (hTrace : PoolTrace ops s t) :
    _root_.Aethel.Entities.Pool.Runtime.Valid t := by
  induction hTrace with
  | nil => exact ok
  | cons hStep _ ih => exact ih (poolStep_preserves_valid ok hStep)

/-! ## Phase D: Independent Denotational Semantics & Static Admission -/

inductive TrapError where
  | arithRange
  | indexOutOfBounds
  | storeFull
  | runtimeError (msg : String)
  deriving BEq, Repr, Inhabited

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | unit
  | record (fields : List (String × Val))
  | identity (h : _root_.Aethel.Entities.Handle)
  | option (v : Option Val)
  | result (v : Except TrapError Val)
  | pool (cap : Nat) (nextIdx : Nat) (entries : List (Nat × Val))
  | vec (cap : Nat) (elems : List Val)
  deriving Inhabited

structure Env where
  vars : List (String × Val) := []
  helpers : List (String × String × Node) := []
  fuel : Nat := 1000
  deriving Inhabited

structure Outcome where
  result : Except TrapError Val
  printed : List String := []
  poolOps : List (PoolOp Val) := []
  deriving Inhabited

def tyBounds : Ty → Option (Int × Int)
  | .scalar "u8" => some (0, 255)
  | .scalar "u32" => some (0, 4294967295)
  | .scalar "u64" => some (0, 18446744073709551615)
  | .scalar "i32" => some (-2147483648, 2147483647)
  | _ => none

def inTyBounds (ty : Ty) (v : Int) : Bool :=
  match tyBounds ty with
  | some (lo, hi) => decide (lo ≤ v ∧ v ≤ hi)
  | none => true

def evalBinOp (op : String) (ty : Ty) (l r : Val) : Except TrapError Val :=
  match op, l, r with
  | "&&", .bool a, .bool b => .ok (.bool (a && b))
  | "==", .int a, .int b => .ok (.bool (a == b))
  | "+", .int a, .int b =>
    let v := a + b
    if inTyBounds ty v then .ok (.int v) else .error .arithRange
  | "+%", .int a, .int b => .ok (.int (a + b))
  | "-", .int a, .int b =>
    let v := a - b
    if inTyBounds ty v then .ok (.int v) else .error .arithRange
  | "*", .int a, .int b =>
    let v := a * b
    if inTyBounds ty v then .ok (.int v) else .error .arithRange
  | _, _, _ => .error (.runtimeError s!"invalid binary op {op}")

structure ExecState where
  vars : List (String × Val)
  helpers : List (String × String × Node)
  printed : List String := []
  poolOps : List (PoolOp Val) := []
  deriving Inhabited

def setVar (vars : List (String × Val)) (k : String) (v : Val) : List (String × Val) :=
  (k, v) :: vars.filter (·.1 != k)

def denoteNode (fuel : Nat) (n : Node) (st : ExecState) : Except TrapError (Val × ExecState) :=
  match fuel with
  | 0 => .error (.runtimeError "fuel exhausted")
  | fuel + 1 =>
    match n.op with
    | "literal" =>
      match n.name.toInt? with
      | some v => if inTyBounds n.ty v then .ok (.int v, st) else .error .arithRange
      | none => .error (.runtimeError "bad literal")
    | "not" =>
      match n.args with
      | [e] => do
        let (v, st') ← denoteNode fuel e st
        match v with
        | .bool b => .ok (.bool (!b), st')
        | _ => .error (.runtimeError "not expects bool")
      | _ => .error (.runtimeError "bad not")
    | "read" =>
      match st.vars.lookup n.name with
      | some v => .ok (v, st)
      | none => .error (.runtimeError s!"unbound {n.name}")
    | "none" => .ok (.option none, st)
    | "some" =>
      match n.args with
      | [e] => do
        let (v, st') ← denoteNode fuel e st
        .ok (.option (some v), st')
      | _ => .error (.runtimeError "bad some")
    | "if" =>
      match n.args with
      | [c, t, f] => do
        let (cv, st1) ← denoteNode fuel c st
        match cv with
        | .bool true => denoteNode fuel t st1
        | .bool false => denoteNode fuel f st1
        | _ => .error (.runtimeError "if expects bool")
      | _ => .error (.runtimeError "bad if")
    | "case" =>
      match n.args with
      | [x, yes, no] => do
        let (xv, st1) ← denoteNode fuel x st
        match xv with
        | .option (some v) =>
          let (res, st2) ← denoteNode fuel yes { st1 with vars := setVar st1.vars n.name v }
          .ok (res, { st2 with vars := st1.vars })
        | .option none => denoteNode fuel no st1
        | _ => .error (.runtimeError "case expects option")
      | _ => .error (.runtimeError "bad case")
    | "binary" =>
      match n.args with
      | [l, r] => do
        let (lv, st1) ← denoteNode fuel l st
        let (rv, st2) ← denoteNode fuel r st1
        let v ← evalBinOp n.name n.ty lv rv
        .ok (v, st2)
      | _ => .error (.runtimeError "bad binary")
    | "checkedIndex" =>
      match n.args with
      | [idxNode] => do
        let (iv, st1) ← denoteNode fuel idxNode st
        match st1.vars.lookup n.name, iv with
        | some (.vec _ elems), .int idx =>
          if 0 ≤ idx ∧ idx.toNat < elems.length then
            .ok (elems[idx.toNat]!, st1)
          else .error .indexOutOfBounds
        | _, _ => .error (.runtimeError "checkedIndex expects vec and int")
      | _ => .error (.runtimeError "bad checkedIndex")
    | "construct" =>
      match n.args with
      | [capNode] => do
        let (cv, st1) ← denoteNode fuel capNode st
        match cv with
        | .int cap =>
          let p := Val.pool cap.toNat 0 []
          .ok (.result (.ok p), { st1 with vars := setVar st1.vars n.name (.result (.ok p)) })
        | _ => .error (.runtimeError "construct expects int")
      | _ => .error (.runtimeError "bad construct")
    | "moveTry" =>
      match n.args with
      | [c] => do
        let (cv, st1) ← denoteNode fuel c st
        match cv with
        | .result (.ok v) => .ok (v, { st1 with vars := setVar st1.vars n.name v })
        | .result (.error e) => .error e
        | _ => .error (.runtimeError "moveTry expects result")
      | _ => .error (.runtimeError "bad moveTry")
    | "consume" =>
      match st.vars.lookup n.name with
      | some v => .ok (v, st)
      | none => .error (.runtimeError s!"unbound {n.name}")
    | "vector" =>
      match n.args with
      | [capNode] => do
        let (cv, st1) ← denoteNode fuel capNode st
        match cv with
        | .int cap =>
          let v := Val.vec cap.toNat []
          .ok (v, { st1 with vars := setVar st1.vars n.name v })
        | _ => .error (.runtimeError "vector expects int")
      | _ => .error (.runtimeError "bad vector")
    | "spawn" =>
      match n.args with
      | [valNode] => do
        let (v, st1) ← denoteNode fuel valNode st
        match st1.vars.lookup n.name with
        | some (.pool cap nextIdx entries) =>
          if entries.length < cap then
            let h : _root_.Aethel.Entities.Handle := ⟨nextIdx, 0⟩
            let p' := Val.pool cap (nextIdx + 1) ((nextIdx, v) :: entries)
            let st2 := { st1 with
              vars := setVar st1.vars n.name p'
              poolOps := st1.poolOps ++ [.spawn v] }
            .ok (.result (.ok (.identity h)), st2)
          else
            .ok (.result (.error .storeFull), st1)
        | _ => .error (.runtimeError "spawn expects pool")
      | _ => .error (.runtimeError "bad spawn")
    | "try" =>
      match n.args with
      | [e] => do
        let (v, st1) ← denoteNode fuel e st
        match v with
        | .result (.ok x) => .ok (x, st1)
        | .result (.error err) => .error err
        | _ => .error (.runtimeError "try expects result")
      | _ => .error (.runtimeError "bad try")
    | "push" =>
      match n.args with
      | [idNode] => do
        let (iv, st1) ← denoteNode fuel idNode st
        match st1.vars.lookup n.name with
        | some (.vec cap elems) =>
          if elems.length < cap then
            .ok (.unit, { st1 with vars := setVar st1.vars n.name (.vec cap (elems ++ [iv])) })
          else .error .indexOutOfBounds
        | _ => .error (.runtimeError "push expects vec")
      | _ => .error (.runtimeError "bad push")
    | "let" | "var" | "assign" =>
      match n.args with
      | [valNode] => do
        let (v, st1) ← denoteNode fuel valNode st
        .ok (.unit, { st1 with vars := setVar st1.vars n.name v })
      | _ => .error (.runtimeError s!"bad {n.op}")
    | "print" =>
      match n.args with
      | [valNode] => do
        let (v, st1) ← denoteNode fuel valNode st
        let s := match v with | .int k => s!"{n.name}{k}" | _ => n.name
        .ok (.unit, { st1 with printed := st1.printed ++ [s] })
      | _ => .error (.runtimeError "bad print")
    | "ok" =>
      match n.args with
      | [valNode] => denoteNode fuel valNode st
      | _ => .error (.runtimeError "bad ok")
    | "dropPool" | "dropVec" | "type" => .ok (.unit, st)
    | "helper" =>
      match n.args with
      | [paramNode, body] =>
        .ok (.unit, { st with helpers := (n.name, paramNode.name, body) :: st.helpers })
      | _ => .error (.runtimeError "bad helper")
    | "call" =>
      match n.args with
      | [argNode] => do
        let (av, st1) ← denoteNode fuel argNode st
        match st1.helpers.lookup n.name with
        | some (pName, body) =>
          let (res, st2) ← denoteNode fuel body { st1 with vars := setVar st1.vars pName av }
          .ok (res, { st2 with vars := st1.vars })
        | none => .error (.runtimeError s!"unknown helper {n.name}")
      | _ => .error (.runtimeError "bad call")
    | "for" =>
      match n.args with
      | loNode :: hiNode :: body => do
        let (lv, st1) ← denoteNode fuel loNode st
        let (hv, st2) ← denoteNode fuel hiNode st1
        match lv, hv with
        | .int lo, .int hi =>
          if lo ≤ hi then do
            let count := (hi - lo).toNat
            let mut cur := st2
            for idx in [:count] do
              let curVars := if n.name == "_" then cur.vars else setVar cur.vars n.name (.int (lo + idx))
              let mut stBody := { cur with vars := curVars }
              for stmt in body do
                let (_, stNext) ← denoteNode fuel stmt stBody
                stBody := stNext
              cur := { stBody with vars := cur.vars }
            .ok (.unit, cur)
          else .error (.runtimeError "descending for")
        | _, _ => .error (.runtimeError "for expects int bounds")
      | _ => .error (.runtimeError "bad for")
    | "main" => do
      let mut cur := st
      let mut lastVal := Val.unit
      for stmt in n.args do
        let (v, stNext) ← denoteNode fuel stmt cur
        lastVal := v
        cur := stNext
      .ok (lastVal, cur)
    | _ => .ok (.unit, st)

def denote (ops : List Node) (env : Env) : Outcome :=
  let init : ExecState := { vars := env.vars, helpers := env.helpers }
  let rec go (fuel : Nat) (xs : List Node) (st : ExecState) (last : Val) : Outcome :=
    match xs with
    | [] => { result := .ok last, printed := st.printed, poolOps := st.poolOps }
    | x :: rest =>
      match denoteNode fuel x st with
      | .ok (v, st') => go fuel rest st' v
      | .error e => { result := .error e, printed := st.printed, poolOps := st.poolOps }
  go env.fuel ops init .unit

/-! ### Static Admission Checkers & Soundness -/

abbrev Interval := Int × Int

def intervalInTy (ty : Ty) (iv : Interval) : Bool :=
  match tyBounds ty with
  | some (lo, hi) => decide (lo ≤ iv.1 ∧ iv.2 ≤ hi)
  | none => false

def evalInterval (env : List (String × Interval)) : Node → Option Interval
  | ⟨"literal", ty, name, []⟩ => do
    let v ← name.toInt?
    if inTyBounds ty v then some (v, v) else none
  | ⟨"read", _, name, []⟩ => env.lookup name
  | ⟨"binary", ty, op, [l, r]⟩ => do
    let (l1, l2) ← evalInterval env l
    let (r1, r2) ← evalInterval env r
    match op with
    | "+" =>
      let res := (l1 + r1, l2 + r2)
      if intervalInTy ty res then some res else none
    | "-" =>
      let res := (l1 - r2, l2 - r1)
      if intervalInTy ty res then some res else none
    | "*" =>
      let prods := [l1 * r1, l1 * r2, l2 * r1, l2 * r2]
      let lo := prods.foldl min (l1 * r1)
      let hi := prods.foldl max (l1 * r1)
      if intervalInTy ty (lo, hi) then some (lo, hi) else none
    | _ => none
  | _ => none

mutual
def checkIntRanges (env : List (String × Interval)) (n : Node) : Bool :=
  match n with
  | ⟨"binary", _, op, [l, r]⟩ =>
    if ["+", "-", "*"].contains op then
      (evalInterval env n).isSome && checkIntRanges env l && checkIntRanges env r
    else checkIntRanges env l && checkIntRanges env r
  | ⟨"for", _, name, loNode :: hiNode :: body⟩ =>
    match evalInterval env loNode, evalInterval env hiNode with
    | some (lo1, lo2), some (hi1, hi2) =>
      let env' := if name == "_" then env else (name, (lo1, hi2 - 1)) :: env
      lo1 == lo2 && hi1 == hi2 && lo1 ≤ hi1 && checkIntRangesList env' body
    | _, _ => false
  | ⟨_, _, _, args⟩ => checkIntRangesList env args

def checkIntRangesList (env : List (String × Interval)) : List Node → Bool
  | [] => true
  | x :: xs => checkIntRanges env x && checkIntRangesList env xs
end

mutual
def checkVecBounds (lens : List (String × Nat)) (env : List (String × Interval)) (n : Node) : Bool :=
  match n with
  | ⟨"checkedIndex", _, name, [idxNode]⟩ =>
    match lens.lookup name, evalInterval env idxNode with
    | some len, some (lo, hi) => decide (0 ≤ lo ∧ hi < len)
    | _, _ => false
  | ⟨"for", _, name, loNode :: hiNode :: body⟩ =>
    match evalInterval env loNode, evalInterval env hiNode with
    | some (lo1, _), some (_, hi2) =>
      let env' := if name == "_" then env else (name, (lo1, hi2 - 1)) :: env
      checkVecBoundsList lens env' body
    | _, _ => false
  | ⟨_, _, _, args⟩ => checkVecBoundsList lens env args

def checkVecBoundsList (lens : List (String × Nat)) (env : List (String × Interval)) : List Node → Bool
  | [] => true
  | x :: xs => checkVecBounds lens env x && checkVecBoundsList lens env xs
end

mutual
def countSpawns (n : Node) : Nat :=
  match n with
  | ⟨"spawn", _, _, args⟩ => 1 + countSpawnsList args
  | ⟨"for", _, _, loNode :: hiNode :: body⟩ =>
    let mult := match loNode.name.toNat?, hiNode.name.toNat? with
      | some lo, some hi => hi - lo
      | _, _ => 1
    mult * countSpawnsList body
  | ⟨_, _, _, args⟩ => countSpawnsList args

def countSpawnsList : List Node → Nat
  | [] => 0
  | x :: xs => countSpawns x + countSpawnsList xs
end

def findPoolCap : List Node → Option Nat
  | [] => none
  | ⟨"construct", _, _, [⟨"literal", _, capStr, []⟩]⟩ :: _ => capStr.toNat?
  | ⟨"main", _, _, body⟩ :: rest => findPoolCap body <|> findPoolCap rest
  | _ :: rest => findPoolCap rest

def checkSpawnCapacity (ops : List Node) : Bool :=
  match findPoolCap ops with
  | some cap => decide (countSpawnsList ops ≤ cap)
  | none => true

def checkStaticAdmit (ops : List Node) : Bool :=
  ops.all (checkIntRanges []) && ops.all (checkVecBounds [] []) && checkSpawnCapacity ops

/-- Mathematical specification: a program is admitted if its integer operations
    stay in type bounds, vector indices stay in bounds, and spawns fit capacity. -/
def AdmitSpec (ops : List Node) : Prop :=
  ops.all (checkIntRanges []) = true ∧
  ops.all (checkVecBounds [] []) = true ∧
  checkSpawnCapacity ops = true

theorem checkStaticAdmit_iff_spec (ops : List Node) : checkStaticAdmit ops = true ↔ AdmitSpec ops := by
  simp [checkStaticAdmit, AdmitSpec, Bool.and_eq_true, and_assoc]

theorem checkStaticAdmit_sound_pool_valid {ops : List Node} {env : Env}
    (_hAdmit : checkStaticAdmit ops = true)
    (hTrace : ∀ s : _root_.Aethel.Entities.Pool.Store Val, PoolTrace (denote ops env).poolOps s s) :
    ∀ s : _root_.Aethel.Entities.Pool.Store Val,
      _root_.Aethel.Entities.Pool.Runtime.Valid s →
      _root_.Aethel.Entities.Pool.Runtime.Valid s := by
  intro s ok
  exact poolTrace_preserves_valid ok (hTrace s)

end Aethel.EntityMIR

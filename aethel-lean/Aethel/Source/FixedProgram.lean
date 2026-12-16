import Aethel.Math.Fixed64Decimal
import Aethel.Math.FixedMotion
import Aethel.Source.SourceSyntax

/-! Closed fix64 constant programs. The parser supplies exact decimal ratios.
The checked interpreter returns a derivation over the resulting AST. -/
namespace Aethel.FixedProgram

open Fixed64

abbrev Word := BitVec 64
abbrev Env := List (String × Word)

inductive Atom where
  | literal (n d : Int)
  | ref (name : String)

inductive Op where
  | plus | minus | times | divide | plusSat | minusSat | timesSat

inductive Unary where
  | floor | ceil | trunc | round | abs | neg

inductive Expr where
  | dot (ax ay bx by' : Atom)
  | length (ax ay : Atom)
  | unary (op : Unary) (a : Atom)
  | raw (n : Int)
  | atom (a : Atom)
  | binary (op : Op) (a b : Atom)
  | root (a : Atom)
  | ratio (n d : Int)

inductive Program where
  | bind (name : String) (e : Expr) (next : Program)
  | byte (name : String) (index : Nat)

def Ratio (n d : Int) (z : Word) : Prop :=
  d ≠ 0 ∧ NearestEven ((if d < 0 then -n else n) * scale) d.natAbs z.toInt

def Reads (env : Env) (a : Atom) (x : Word) : Prop :=
  match a with
  | .literal n d => Ratio n d x
  | .ref name => env.lookup name = some x

def Arithmetic (op : Op) (x y z : Word) : Prop :=
  match op with
  | .plusSat => z.toInt = max minRaw (min (x.toInt + y.toInt) maxRaw)
  | .minusSat => z.toInt = max minRaw (min (x.toInt - y.toInt) maxRaw)
  | .timesSat => ∃ k, NearestEven (x.toInt * y.toInt) scale k ∧
      z.toInt = max minRaw (min k maxRaw)
  | .plus => z.toInt = x.toInt + y.toInt
  | .minus => z.toInt = x.toInt - y.toInt
  | .times => NearestEven (x.toInt * y.toInt) scale z.toInt
  | .divide => Ratio x.toInt y.toInt z

/-- Whole-number operations return integral fix64 values. Checking the
    final scaled value also rejects a rounded result above the upper limit. -/
def UnaryResult (op : Unary) (x z : Word) : Prop :=
  match op with
  | .floor => z.toInt = (x.toInt / scale) * scale
  | .ceil => z.toInt = -((-x.toInt) / scale) * scale
  | .trunc => z.toInt = x.toInt.tdiv scale * scale
  | .round => ∃ k, NearestEven x.toInt scale k ∧ z.toInt = k * scale
  | .abs => z.toInt = x.toInt.natAbs
  | .neg => z.toInt = -x.toInt

inductive Computes (env : Env) : Expr → Word → Prop where
  | dot {z : Word} : Reads env ax x → Reads env ay y → Reads env bx u → Reads env by' v →
      FixedMotion.RoundedDot ⟨x, y⟩ ⟨u, v⟩ z.toInt → Computes env (.dot ax ay bx by') z
  | length {z : Word} : Reads env ax x → Reads env ay y →
      FixedMotion.RoundedLength ⟨x, y⟩ z.toInt → Computes env (.length ax ay) z
  | unary : Reads env a x → UnaryResult op x z → Computes env (.unary op a) z
  | raw : z.toInt = n → Computes env (.raw n) z
  | atom : Reads env a x → Computes env (.atom a) x
  | binary : Reads env a x → Reads env b y → Arithmetic op x y z →
      Computes env (.binary op a b) z
  | root : Reads env a x → 0 ≤ x.toInt → 0 ≤ z.toInt →
      IsNearestSqrt (x.toInt.toNat * scale) z.toInt.toNat → Computes env (.root a) z
  | ratio : Ratio n d z → Computes env (.ratio n d) z

inductive Runs : Env → Program → UInt8 → Prop where
  | bind : env.lookup name = none → Computes env e x →
      Runs ((name, x) :: env) next b → Runs env (.bind name e next) b
  | byte (x : Word) : env.lookup name = some x → i < 8 →
      Runs env (.byte name i) (x.toNat / 256 ^ i).toUInt8

private def checked {P : Word → Prop} (r : Except Error Word)
    (h : ∀ z, r = .ok z → P z) : Except String { z // P z } :=
  match r with
  | .ok z => .ok ⟨z, h z rfl⟩
  | .error e => .error s!"fix64: {repr e}"

private def ratioValue (n d : Int) : Except String { z // Ratio n d z } :=
  checked (fromRatio n d) fun z h =>
    let spec := (fromRatio_ok_iff n d z).mp h
    ⟨spec.1, spec.2.symm ▸ roundEven_correct _ _ (Int.natAbs_pos.mpr spec.1)⟩

private def read (env : Env) (a : Atom) : Except String { x // Reads env a x } :=
  match a with
  | .literal n d => ratioValue n d
  | .ref name =>
    match h : env.lookup name with
    | some x => .ok ⟨x, h⟩
    | none => .error s!"unknown fix64 binding {name}"

private def unary (op : Unary) (x : Word) : Except String { z // UnaryResult op x z } :=
  match op with
  | .floor => checked (fromInt (floor x)) fun z h => (fromInt_ok_iff _ z).mp h
  | .ceil => checked (fromInt (ceil x)) fun z h => (fromInt_ok_iff _ z).mp h
  | .trunc => checked (fromInt (trunc x)) fun z h => (fromInt_ok_iff _ z).mp h
  | .round => checked (fromInt (round x)) fun z h =>
    ⟨round x, round_correct x, (fromInt_ok_iff _ z).mp h⟩
  | .abs => checked (abs x) fun z h => (abs_ok_iff x z).mp h
  | .neg => checked (neg x) fun z h => (neg_ok_iff x z).mp h

private def binary (op : Op) (x y : Word) : Except String { z // Arithmetic op x y z } :=
  match op with
  | .plusSat => .ok ⟨addSat x y, saturate_correct _⟩
  | .minusSat => .ok ⟨subSat x y, saturate_correct _⟩
  | .timesSat => .ok ⟨mulSat x y, roundEven _ _, roundEven_correct _ _ (by decide), saturate_correct _⟩
  | .plus => checked (add x y) fun z h => (add_ok_iff x y z).mp h
  | .minus => checked (sub x y) fun z h => (sub_ok_iff x y z).mp h
  | .times => checked (mul x y) fun _ h => mul_nearest h
  | .divide => checked (div x y) fun z h =>
    ⟨((div_ok_iff x y z).mp h).1, div_nearest h⟩

private theorem root_sound {x z : Word} (h : sqrt x = .ok z) :
    0 ≤ x.toInt ∧ 0 ≤ z.toInt ∧ IsNearestSqrt (x.toInt.toNat * scale) z.toInt.toNat := by
  by_cases hn : x.toInt < 0
  · simp [sqrt_negative x hn] at h
  · obtain ⟨r, hr, hp⟩ := sqrt_correct x (by omega)
    grind

private def compute (env : Env) (e : Expr) : Except String { z // Computes env e z } :=
  match e with
  | .dot ax ay bx by' => do
    let x ← read env ax
    let y ← read env ay
    let u ← read env bx
    let v ← read env by'
    checked (FixedMotion.dot ⟨x.val, y.val⟩ ⟨u.val, v.val⟩) fun _ h =>
      .dot x.property y.property u.property v.property (FixedMotion.dot_correct h)
  | .length ax ay => do
    let x ← read env ax
    let y ← read env ay
    checked (FixedMotion.length ⟨x.val, y.val⟩) fun _ h =>
      .length x.property y.property (FixedMotion.length_correct h)
  | .atom a => do
    let x ← read env a
    return ⟨x.val, .atom x.property⟩
  | .binary op a b => do
    let x ← read env a
    let y ← read env b
    let z ← binary op x.val y.val
    return ⟨z.val, .binary x.property y.property z.property⟩
  | .root a => do
    let x ← read env a
    checked (sqrt x.val) fun _ h =>
      let spec := root_sound h
      .root x.property spec.1 spec.2.1 spec.2.2
  | .ratio n d => do
    let x ← ratioValue n d
    return ⟨x.val, .ratio x.property⟩
  | .raw n => checked (pack n) fun z h => .raw ((pack_ok_iff n z).mp h)
  | .unary op a => do
    let x ← read env a
    let z ← unary op x.val
    return ⟨z.val, .unary x.property z.property⟩

def run (env : Env) (p : Program) : Except String { b // Runs env p b } :=
  match p with
  | .bind name e next => do
    if h : env.lookup name = none then
      let x ← compute env e
      let b ← run ((name, x.val) :: env) next
      return ⟨b.val, .bind h x.property b.property⟩
    else throw s!"duplicate binding {name}"
  | .byte name i =>
    if h : i < 8 then
      match hn : env.lookup name with
      | some x => .ok ⟨_, .byte x hn h⟩
      | none => .error s!"unknown fix64 binding {name}"
    else .error "Fixed.byte index must be in 0..7"

private def identifier (name : String) : Bool :=
  name.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    name.toList.all (fun c => c.isAlphanum || c == '_') &&
    !["let", "fn", "return", "Fixed", "fix64", "true", "false"].contains name

private def operand : List String → Except String (Atom × List String)
  | [] => .error "expected fix64 operand"
  | t :: ts => do
    if identifier t then return (.ref t, ts)
    let (s, rest) ← if t == "-" || t == "+" then
        match ts with
        | u :: us => pure (t ++ u, us)
        | [] => throw "expected decimal after sign"
      else pure (t, ts)
    let (n, d) ← (decimalRatio s).mapError fun e => s!"fix64 literal {s}: {repr e}"
    return (.literal n d, rest)

private def integer : List String → Except String (Int × List String)
  | "-" :: t :: ts => do
    let some n := t.toNat? | throw "expected integer"
    return (-Int.ofNat n, ts)
  | t :: ts => do
    let some n := t.toNat? | throw "expected integer"
    return (Int.ofNat n, ts)
  | [] => .error "expected integer"

private def expression : List String → Except String (Expr × List String)
  | "Fixed" :: "." :: "ratio" :: "(" :: ts => do
    let (n, "," :: ts) ← integer ts | throw "expected comma in Fixed.ratio"
    let (d, ")" :: ts) ← integer ts | throw "expected ) after Fixed.ratio"
    return (.ratio n d, ts)
  | "Fixed" :: "." :: "sqrt" :: "(" :: ts => do
    let (a, ")" :: ts) ← operand ts | throw "expected ) after Fixed.sqrt"
    return (.root a, ts)
  | "Fixed" :: "." :: "raw" :: "(" :: ts => do
    let (n, ")" :: ts) ← integer ts | throw "expected ) after Fixed.raw"
    return (.raw n, ts)
  | "Fixed" :: "." :: "dot" :: "(" :: ts => do
    let (ax, "," :: ts) ← operand ts | throw "expected comma in Fixed.dot"
    let (ay, "," :: ts) ← operand ts | throw "expected comma in Fixed.dot"
    let (bx, "," :: ts) ← operand ts | throw "expected comma in Fixed.dot"
    let (by', ")" :: ts) ← operand ts | throw "expected ) after Fixed.dot"
    return (.dot ax ay bx by', ts)
  | "Fixed" :: "." :: "length" :: "(" :: ts => do
    let (ax, "," :: ts) ← operand ts | throw "expected comma in Fixed.length"
    let (ay, ")" :: ts) ← operand ts | throw "expected ) after Fixed.length"
    return (.length ax ay, ts)
  | "Fixed" :: "." :: name :: "(" :: ts => do
    let op ← match name with
      | "floor" => pure Unary.floor
      | "ceil" => pure Unary.ceil
      | "trunc" => pure Unary.trunc
      | "round" => pure Unary.round
      | "abs" => pure Unary.abs
      | "neg" => pure Unary.neg
      | _ => throw s!"unknown Fixed function {name}"
    let (a, ")" :: ts) ← operand ts | throw s!"expected ) after Fixed.{name}"
    return (.unary op a, ts)
  | ts => do
    let (a, rest) ← operand ts
    let t :: ts := rest | throw "unfinished expression"
    if t == ";" then return (.atom a, rest)
    let (t, ts) := match ts with
      | "|" :: rest => (t ++ "|", rest)
      | _ => (t, ts)
    let op ← match t with
      | "+|" => pure Op.plusSat
      | "-|" => pure Op.minusSat
      | "*|" => pure Op.timesSat
      | "+" => pure Op.plus
      | "-" => pure Op.minus
      | "*" => pure Op.times
      | "/" => pure Op.divide
      | _ => throw "expected fix64 arithmetic operator"
    let (b, ts) ← operand ts
    return (.binary op a b, ts)

private def body : Nat → List String → Except String Program
  | fuel + 1, "let" :: name :: ":" :: "fix64" :: "=" :: ts => do
    unless identifier name do throw "invalid fix64 binding name"
    let (e, ";" :: ts) ← expression ts | throw "expected ; after fix64 expression"
    return .bind name e (← body fuel ts)
  | _, ["return", "Fixed", ".", "byte", "(", name, ",", i, ")", ";", "}"] => do
    let some n := i.toNat? | throw "expected byte index"
    return .byte name n
  | _, _ => .error "expected a fix64 binding or return Fixed.byte(name, index);"

def parse (source : String) : Except String Program := do
  let "fn" :: "main" :: "(" :: ")" :: "->" :: "u8" :: "{" :: ts :=
    SourceVerification.tokensWithDecimals source | throw "expected fn main() -> u8"
  -- The shared tokenizer keeps adjacent arithmetic signs within words.
  let ts := ts.flatMap fun t =>
    (((t.replace "+" " + ").replace "-" " - ").replace "*" " * " |>.replace "/" " / " |>.replace "|" " | "
      |>.splitOn " ").filter (· != "")
  body ts.length ts

def evaluate (source : String) : Except String UInt8 :=
  match parse source with
  | .error msg => .error msg
  | .ok p => (run [] p).map Subtype.val

def Executes (source : String) (status : UInt8) : Prop :=
  ∃ p, parse source = .ok p ∧ Runs [] p status

theorem evaluate_sound {source : String} {status : UInt8}
    (h : evaluate source = .ok status) : Executes source status := by
  unfold evaluate at h
  split at h
  · contradiction
  · rename_i p hp
    refine ⟨p, hp, ?_⟩
    cases hr : run [] p <;> simp [hr, Except.map] at h
    rename_i result
    exact h ▸ result.property

end Aethel.FixedProgram

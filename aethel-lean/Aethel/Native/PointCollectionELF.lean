import Aethel.Native.LinuxX86
import Aethel.Laws.Companion
import Aethel.Laws.PointMIR

namespace Aethel.PointCollectionELF
open NativeLinuxX86 PointPackage PointCollections

private structure Outcome (eval : ArrState → Option Nat → Prop) where
  state : ArrState
  result : Option Nat
  proof : eval state result

/-- Bounded proof search. In particular a while loop can only fall through
    with a false guard, never because its execution budget ran out. -/
private def derive : Nat → (f : ArrFlow) → (s : ArrState) →
    Option (Outcome (f.Evaluates s))
  | 0, _, _ => none
  | _ + 1, .ret v, s => some ⟨s, some (v.eval s), .ret⟩
  | _ + 1, .cont, s => some ⟨s, none, .cont⟩
  | _ + 1, .unreachable, _ => none
  | n + 1, .bind i v k, s => do
    let ⟨t, r, h⟩ ← derive n k (updateEnv s.1 i (v.eval s), s.2)
    return ⟨t, r, .bind h⟩
  | n + 1, .branch g y z, s => do
    match hg : g.evalBool s with
    | true =>
      let ⟨t, r, h⟩ ← derive n y s
      return ⟨t, r, .branch_true hg h⟩
    | false =>
      let ⟨t, r, h⟩ ← derive n z s
      return ⟨t, r, .branch_false hg h⟩
  | n + 1, .ifJoin g y z k, s => do
    match hg : g.evalBool s with
    | true =>
      match ← derive n y s with
      | ⟨t, some v, h⟩ => return ⟨t, some v, .ifJoin_true_ret hg h⟩
      | ⟨m, none, h⟩ =>
        let ⟨t, r, hk⟩ ← derive n k m
        return ⟨t, r, .ifJoin_true_cont hg h hk⟩
    | false =>
      match ← derive n z s with
      | ⟨t, some v, h⟩ => return ⟨t, some v, .ifJoin_false_ret hg h⟩
      | ⟨m, none, h⟩ =>
        let ⟨t, r, hk⟩ ← derive n k m
        return ⟨t, r, .ifJoin_false_cont hg h hk⟩
  | n + 1, .whileLoop g inv measure b u a k, s => do
    match hg : g.evalBool s with
    | false =>
      let ⟨t, r, h⟩ ← derive n k s
      return ⟨t, r, .whileLoop_false hg h⟩
    | true =>
      match ← derive n b s with
      | ⟨t, some v, h⟩ => return ⟨t, some v, .whileLoop_step_ret hg h⟩
      | ⟨m, none, h⟩ =>
        let ⟨t, r, hk⟩ ← derive n (.whileLoop g inv measure b u a k)
          (applyArrScalarUpdates u m, applyArrEnvUpdates a m.2)
        return ⟨t, r, .whileLoop_step_cont hg h hk⟩
  | n + 1, .forRange i lo hi _ b u a k, s => do
    let rec run : (steps : Nat) → (e : ArrState) →
        Option (Outcome (ArrFlow.ForEvaluates i b u a steps e))
      | 0, e => some ⟨e, none, .zero⟩
      | j + 1, e => do
        match ← derive n b e with
        | ⟨t, some v, h⟩ => return ⟨t, some v, .step_ret h⟩
        | ⟨m, none, h⟩ =>
          let ⟨t, r, hk⟩ ← run j
            (applyArrScalarUpdates ((i, .add (.var i) (.const 1)) :: u) m, applyArrEnvUpdates a m.2)
          return ⟨t, r, .step_cont h hk⟩
    let steps := hi.eval s - lo.eval s
    guard (steps ≤ n)
    match ← run steps (updateEnv s.1 i (lo.eval s), s.2) with
    | ⟨t, some v, h⟩ => return ⟨t, some v, .forRange_ret h⟩
    | ⟨m, none, h⟩ =>
      let ⟨t, r, hk⟩ ← derive n k m
      return ⟨t, r, .forRange_cont h hk⟩
  | n + 1, .obligations _ k, s => do
    let ⟨t, r, h⟩ ← derive n k s
    return ⟨t, r, .obligations h⟩
  | n + 1, .assert _ k, s => do
    let ⟨t, r, h⟩ ← derive n k s
    return ⟨t, r, .assert h⟩
  | n + 1, .arrayInit i vs k, s => do
    let ⟨t, r, h⟩ ← derive n k (s.1, updateArrEnv s.2 i (ArrVal.ofList (vs.map (·.eval s))))
    return ⟨t, r, .arrayInit h⟩
  | n + 1, .arrayCopy d i k, s => do
    let ⟨t, r, h⟩ ← derive n k (s.1, updateArrEnv s.2 d (s.2 i))
    return ⟨t, r, .arrayCopy h⟩
  | n + 1, .arrayRead d i x k, s => do
    if hx : x.eval s < (s.2 i).len then
      let ⟨t, r, h⟩ ← derive n k (updateEnv s.1 d ((s.2 i).data (x.eval s)), s.2)
      return ⟨t, r, .arrayRead hx h⟩
    else none
  | n + 1, .arrayWrite d i x v k, s => do
    if hx : x.eval s < (s.2 i).len then
      let ⟨t, r, h⟩ ← derive n k (s.1, updateArrEnv s.2 d ((s.2 i).write (x.eval s) (v.eval s)))
      return ⟨t, r, .arrayWrite hx h⟩
    else none
  | n + 1, .arraySwap d i x y k, s => do
    if hx : x.eval s < (s.2 i).len then
      if hy : y.eval s < (s.2 i).len then
        let ⟨t, r, h⟩ ← derive n k (s.1, updateArrEnv s.2 d ((s.2 i).swap (x.eval s) (y.eval s)))
        return ⟨t, r, .arraySwap hx hy h⟩
      else none
    else none
  | n + 1, .call _ xs ys id outputs _ _ b k, s => do
    match ← derive n b (arrCallInputState xs ys s) with
    | ⟨_, none, h⟩ =>
      let ⟨t, r, hk⟩ ← derive n k s
      return ⟨t, r, .call_body_cont h hk⟩
    | ⟨m, some v, h⟩ =>
      let ⟨t, r, hk⟩ ← derive n k (arrCallOutputState id outputs v s m)
      return ⟨t, r, .call_body_ret h hk⟩

def initial : ArrState := (fun _ => 0, fun _ => ArrVal.ofList [])

structure Entry (pkg : CheckedSnapshot) (candidate : String) where
  admitted : AdmittedCollection pkg
  parsed : Lean.Json
  final : ArrState
  val : Nat
  admission : admitCollectionProofSource pkg = .ok admitted
  isMain : (admitted.function.name == "main" && admitted.function.params.isEmpty &&
    admitted.function.resultBits == 8) = true
  mirParsed : Lean.Json.parse candidate = .ok parsed
  mirMatched : parsed.compress = (collectionMir admitted).compress
  evaluated : admitted.function.flow.Evaluates initial final (some val)
  fits : val < 256

def entry (pkg : CheckedSnapshot) (candidate : String) : Except String (Entry pkg candidate) := do
  match ha : admitCollectionProofSource pkg with
  | .error msg => throw msg
  | .ok admitted =>
    if hm : (admitted.function.name == "main" && admitted.function.params.isEmpty &&
        admitted.function.resultBits == 8) = true then
      match hp : Lean.Json.parse candidate with
      | .error msg => throw s!"invalid proof MIR: {msg}"
      | .ok parsed =>
        if he : parsed.compress = (collectionMir admitted).compress then
          match derive 4096 admitted.function.flow initial with
          | none => throw "invalid collection execution or execution budget exhausted"
          | some ⟨_, none, _⟩ => throw "collection entry did not return"
          | some ⟨t, some v, h⟩ =>
            if hv : v < 256 then return ⟨admitted, parsed, t, v, ha, hm, hp, he, h, hv⟩
            else throw "entry result exceeds u8"
        else throw "proof MIR differs from the checked collection source"
    else throw "native collection proof source requires fn main() -> u8"

def lower (pkg : CheckedSnapshot) (candidate : String) : Except String String := do
  let e ← entry pkg candidate
  return "pub export fn _start() callconv(.naked) noreturn {\n" ++
    "    asm volatile (\"movl $60, %%eax; movl $" ++ toString e.val ++
    ", %%edi; syscall\" : : : .{.memory=true});\n}\n"

structure Accepted (source candidate : String) (file : ByteArray) where
  pkg : CheckedSnapshot
  e : Entry pkg candidate
  image : Image
  decoded : decode source = .ok pkg
  goals : checkNamedGoals pkg = .ok ()
  loaded : NativeLinuxX86.parse file = some image
  checked : checkImage image file (UInt8.ofNat e.val) = true

def check (source candidate : String) (file : ByteArray) :
    Except String (Accepted source candidate file) := do
  match hd : decode source with
  | .error msg => throw msg
  | .ok pkg =>
    unless isCollectionSource pkg do throw "expected a collection proof source"
    match hg : checkNamedGoals pkg with
    | .error msg => throw msg
    | .ok () =>
      let e ← entry pkg candidate
      match hl : NativeLinuxX86.parse file with
      | none => throw "unsupported static x86-64 ELF image"
      | some image =>
        if hc : checkImage image file (UInt8.ofNat e.val) = true then
          return ⟨pkg, e, image, hd, hg, hl, hc⟩
        else throw "machine code disagrees with collection source exit status"

theorem correspondence {source candidate : String} {file : ByteArray}
    (a : Accepted source candidate file) :
    decode source = .ok a.pkg ∧ checkNamedGoals a.pkg = .ok () ∧
    admitCollectionProofSource a.pkg = .ok a.e.admitted ∧
    Lean.Json.parse candidate = .ok a.e.parsed ∧
    a.e.parsed.compress = (collectionMir a.e.admitted).compress ∧
    a.e.admitted.function.flow.Evaluates initial a.e.final (some a.e.val) ∧
    a.e.val < 256 ∧ NativeLinuxX86.parse file = some a.image ∧
    ∀ rax rdi, Runs a.image file ⟨a.image.entry, rax, rdi⟩ (UInt8.ofNat a.e.val) :=
  ⟨a.decoded, a.goals, a.e.admission, a.e.mirParsed, a.e.mirMatched, a.e.evaluated,
   a.e.fits, a.loaded, checkImage_sound a.checked⟩

end Aethel.PointCollectionELF

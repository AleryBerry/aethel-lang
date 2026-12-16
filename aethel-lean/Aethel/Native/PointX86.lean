import Aethel.Native.LinuxX86
import Aethel.Laws.Companion
import Aethel.Laws.PointMIR

namespace Aethel.PointX86

open Aethel.NativeLinuxX86
open Aethel.PointPackage Aethel.PointLaws

/-- Bounded proof search for the independent execution relation. Exhaustion
    rejects the image and never supplies a fallback result. -/
private def derive (fnEnv : FnEnv) : Nat → (f : Flow) → (env : Env) →
    Option {r : ExecResult Env // Flow.Evaluates fnEnv f env r}
  | 0, _, _ => none
  | _ + 1, .ret value, env => some ⟨.ret (value.eval env), .ret⟩
  | _ + 1, .cont, env => some ⟨.cont env, .cont⟩
  | _ + 1, .unreachable _, _ | _ + 1, .floatBin .., _ => none
  | n + 1, .bind id value next, env => do
    let ⟨r, h⟩ ← derive fnEnv n next (update env id (value.eval env))
    return ⟨r, .bind h⟩
  | n + 1, .castWidth id src dst value next, env => do
    let ⟨r, h⟩ ← derive fnEnv n next (update env id (castWidthValue src dst (value.eval env)))
    return ⟨r, .castWidth h⟩
  | n + 1, .callBind id callee args next, env => do
    let ⟨r, h⟩ ← derive fnEnv n next (update env id (fnEnv callee (args.map (·.eval env))))
    return ⟨r, .callBind h⟩
  | n + 1, .branch g yes no, env => do
    match hg : g.evalBool env with
    | true =>
      let ⟨r, h⟩ ← derive fnEnv n yes env
      return ⟨r, .branch_true hg h⟩
    | false =>
      let ⟨r, h⟩ ← derive fnEnv n no env
      return ⟨r, .branch_false hg h⟩
  | n + 1, .ifJoin g yes no next, env => do
    match hg : g.evalBool env with
    | true =>
      match ← derive fnEnv n yes env with
      | ⟨.ret v, h⟩ => return ⟨.ret v, .ifJoin_true_ret hg h⟩
      | ⟨.cont e, h⟩ =>
        let ⟨r, hn⟩ ← derive fnEnv n next e
        return ⟨r, .ifJoin_true_cont hg h hn⟩
    | false =>
      match ← derive fnEnv n no env with
      | ⟨.ret v, h⟩ => return ⟨.ret v, .ifJoin_false_ret hg h⟩
      | ⟨.cont e, h⟩ =>
        let ⟨r, hn⟩ ← derive fnEnv n next e
        return ⟨r, .ifJoin_false_cont hg h hn⟩
  | n + 1, .whileLoop g m inv meas body updates next, env => do
    match hg : g.evalBool env with
    | false =>
      let ⟨r, h⟩ ← derive fnEnv n next env
      return ⟨r, .whileLoop_false hg h⟩
    | true =>
      match ← derive fnEnv n body env with
      | ⟨.ret v, h⟩ => return ⟨.ret v, .whileLoop_step_ret hg h⟩
      | ⟨.cont e, h⟩ =>
        let ⟨r, hn⟩ ← derive fnEnv n (.whileLoop g m inv meas body updates next) (applyUpdates updates e)
        return ⟨r, .whileLoop_step_cont hg h hn⟩
  | _ + 1, .whileUnmeasured .., _ => none
  | n + 1, .forRange idx lo hi _ _ body updates next, env => do
    let rec run : (steps : Nat) → (e : Env) →
        Option {r : ExecResult Env // Flow.ForEvaluates fnEnv idx body updates steps e r}
      | 0, e => some ⟨.cont e, .zero⟩
      | k + 1, e => do
        match ← derive fnEnv n body e with
        | ⟨.ret v, h⟩ => return ⟨.ret v, .step_ret h⟩
        | ⟨.cont e', h⟩ =>
          let ⟨r, hn⟩ ← run k (applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) e')
          return ⟨r, .step_cont h hn⟩
    let steps := hi.eval env - lo.eval env
    guard (steps ≤ n)
    match ← run steps (update env idx (lo.eval env)) with
    | ⟨.ret v, h⟩ => return ⟨.ret v, .forRange_ret h⟩
    | ⟨.cont e, h⟩ =>
      let ⟨r, hn⟩ ← derive fnEnv n next e
      return ⟨r, .forRange_cont h hn⟩
  | n + 1, .obligations _ next, env => do
    let ⟨r, h⟩ ← derive fnEnv n next env
    return ⟨r, .obligations h⟩
  | n + 1, .assertion _ _ next, env => do
    let ⟨r, h⟩ ← derive fnEnv n next env
    return ⟨r, .assertion h⟩
  | n + 1, .application _ _ _ _ next, env => do
    let ⟨r, h⟩ ← derive fnEnv n next env
    return ⟨r, .application h⟩

structure Accepted (source candidate : String) (file : ByteArray) where
  package : CheckedSnapshot
  admitted : Admitted package
  parsed : Lean.Json
  val : Nat
  status : UInt8
  image : Image
  decoded : decode source = .ok package
  goalsChecked : checkNamedGoals package = .ok ()
  admission : admitProofSource package = .ok admitted
  isMain : (admitted.function.name == "main" &&
    admitted.function.parameters.isEmpty &&
    admitted.function.result == .u8) = true
  mirParsed : Lean.Json.parse candidate = .ok parsed
  mirMatched : parsed.compress = admitted.mir.compress
  evaluated : Flow.Evaluates admitted.fnEnv admitted.function.flow (fun _ => 0) (.ret val)
  fitsByte : val < 256
  statusDef : status = UInt8.ofNat val
  loaded : NativeLinuxX86.parse file = some image
  checked : checkImage image file status = true

def checkNative (source candidate : String) (file : ByteArray) :
    Except String (Accepted source candidate file) := do
  match decoded : decode source with
  | .error msg => throw s!"invalid proof source package: {msg}"
  | .ok package =>
    match goalsChecked : checkNamedGoals package with
    | .error msg => throw s!"named law goal check failed: {msg}"
    | .ok () =>
      match admission : admitProofSource package with
      | .error msg => throw s!"proof source rejected: {msg}"
      | .ok admitted =>
        if isMain : (admitted.function.name == "main" &&
            admitted.function.parameters.isEmpty &&
            admitted.function.result == .u8) = true then
          match mirParsed : Lean.Json.parse candidate with
          | .error msg => throw s!"invalid proof MIR: {msg}"
          | .ok parsed =>
            if mirMatched : parsed.compress = admitted.mir.compress then
              match derive admitted.fnEnv 4096 admitted.function.flow (fun _ => 0) with
              | none => throw "unsupported native entry or execution budget exhausted"
              | some ⟨.cont _, _⟩ => throw "proof source did not return an exit status"
              | some ⟨.ret val, evaluated⟩ =>
                if fitsByte : val < 256 then
                  let status := UInt8.ofNat val
                  match loaded : NativeLinuxX86.parse file with
                  | none => throw "unsupported static x86-64 ELF image"
                  | some image =>
                    if checked : checkImage image file status = true then
                      return ⟨package, admitted, parsed, val, status, image,
                        decoded, goalsChecked, admission, isMain, mirParsed, mirMatched,
                        evaluated, fitsByte, rfl, loaded, checked⟩
                    else
                      throw "machine code disagrees with proof source exit status"
                else throw "entry result exceeds u8"
            else
              throw "proof MIR differs from the checked source and imported laws"
        else
          throw "native proof source requires fn main() -> u8"

theorem correspondence {source candidate : String} {file : ByteArray}
    (accepted : Accepted source candidate file) :
    decode source = .ok accepted.package ∧
    checkNamedGoals accepted.package = .ok () ∧
    accepted.parsed.compress = accepted.admitted.mir.compress ∧
    admitProofSource accepted.package = .ok accepted.admitted ∧
    Flow.Evaluates accepted.admitted.fnEnv accepted.admitted.function.flow (fun _ => 0) (.ret accepted.val) ∧
    accepted.val < 256 ∧ accepted.status = UInt8.ofNat accepted.val ∧
    NativeLinuxX86.parse file = some accepted.image ∧
    ∀ rax rdi, NativeLinuxX86.Runs accepted.image file ⟨accepted.image.entry, rax, rdi⟩ accepted.status :=
  ⟨accepted.decoded, accepted.goalsChecked, accepted.mirMatched, accepted.admission,
   accepted.evaluated, accepted.fitsByte, accepted.statusDef,
   accepted.loaded, checkImage_sound accepted.checked⟩

end Aethel.PointX86

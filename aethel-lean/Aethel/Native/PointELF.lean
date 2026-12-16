import Aethel.Native.PointX86

namespace Aethel.PointELF
open Aethel.NativeLinuxX86 Aethel.PointPackage

/-- Zig specializes a closed scalar entry at compile time. The executable must
    satisfy the same instruction semantics as the direct LLVM profile. -/
structure Accepted (source candidate : String) (file : ByteArray) where
  machine : PointX86.Accepted source candidate file
  block : ZigBlock
  lowered : lowerFlow true "" none machine.admitted.function.flow = .ok block

def checkPointELF (source candidate : String) (file : ByteArray) :
    Except String (Accepted source candidate file) := do
  let machine ← PointX86.checkNative source candidate file
  match lowered : lowerFlow true "" none machine.admitted.function.flow with
  | .error msg => throw s!"unsupported ZigLite entry: {msg}"
  | .ok block => return ⟨machine, block, lowered⟩

/-- Machine execution and source evaluation are unconditional for a checked
    artifact. The separate ZigLite simulation requires the lowering theorem's
    arithmetic and state hypotheses. -/
theorem correspondence {source candidate : String} {file : ByteArray}
    (a : Accepted source candidate file) :
    decode source = .ok a.machine.package ∧
    admitProofSource a.machine.package = .ok a.machine.admitted ∧
    a.machine.parsed.compress = a.machine.admitted.mir.compress ∧
    lowerFlow true "" none a.machine.admitted.function.flow = .ok a.block ∧
    Flow.Evaluates a.machine.admitted.fnEnv a.machine.admitted.function.flow
      (fun _ => 0) (.ret a.machine.val) ∧
    NativeLinuxX86.parse file = some a.machine.image ∧
    (∀ rax rdi, Runs a.machine.image file ⟨a.machine.image.entry, rax, rdi⟩ (UInt8.ofNat a.machine.val)) ∧
    (∀ target : ZigLiteState, target.AgreesFlow "" (fun _ => 0) →
      target.AgreesFnEnv a.machine.admitted.fnEnv →
      FlowSafe true a.machine.admitted.function.flow (fun _ => 0) →
      ∃ final, ZigLiteBlockExec target a.block final (.returned a.machine.val)) :=
  ⟨a.machine.decoded, a.machine.admission, a.machine.mirMatched, a.lowered, a.machine.evaluated,
   a.machine.loaded, a.machine.statusDef ▸ checkImage_sound a.machine.checked,
   fun target agree fns safe =>
     (lowerFlow_correct true "" none a.machine.admitted.fnEnv a.machine.admitted.function.flow
       (fun _ => 0) (.ret a.machine.val) target agree fns safe a.machine.evaluated a.block a.lowered).imp
       (fun _ h => h.1)⟩

end Aethel.PointELF

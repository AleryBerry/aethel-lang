import Aethel.Native.LinuxX86
import Aethel.Laws.PointRecordSource

namespace Aethel.PointRecordELF
open PointPackage PointRecords SourceVerification NativeLinuxX86

/-- Recheck assertion sites and recover the same erased record source and MIR
    for both closed-entry generation and independent linked-image validation. -/
def runtime (source candidate : String) : Except String (String × String) := do
  let package ← decode source
  let mir ← validateRecordProofMIR package candidate
  let (erased, _) ← eraseRecordSource package
  return (erased, encodeMIR mir)

def lower (source candidate : String) : Except String String := do
  let (erased, _) ← runtime source candidate
  let record ← (verify erased).mapError fun e => s!"record rejected: {repr e}"
  let some status := execute record | throw "record did not return a byte"
  return "pub export fn _start() callconv(.naked) noreturn {\n" ++
    "    asm volatile (\"movl $60, %%eax; movl $" ++ toString status ++
    ", %%edi; syscall\" : : : .{.memory=true});\n}\n"

structure Accepted (source candidate : String) (file : ByteArray) where
  erased : String
  mir : String
  matched : runtime source candidate = .ok (erased, mir)
  machine : NativeLinuxX86.Accepted erased mir file

def check (source candidate : String) (file : ByteArray) :
    Except String (Accepted source candidate file) := do
  match h : runtime source candidate with
  | .error msg => throw msg
  | .ok (erased, mir) => return ⟨erased, mir, h, ← checkNative erased mir file⟩

theorem correspondence {source candidate : String} {file : ByteArray}
    (a : Accepted source candidate file) :
    runtime source candidate = .ok (a.erased, a.mir) ∧
    (∀ rax rdi, Runs a.machine.image file ⟨a.machine.image.entry, rax, rdi⟩ a.machine.status) ∧
    ∃ steps final, (ReferenceSource.record a.machine.record).MachineExecution none
      (toString a.machine.status) steps final ∧ ReferenceMachineRun steps final :=
  ⟨a.matched, a.machine.correspondence⟩

end Aethel.PointRecordELF

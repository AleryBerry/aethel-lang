import Aethel.Source.FixedProgram
import Aethel.Native.LinuxX86

namespace Aethel.FixedProgram

open NativeLinuxX86

/-- Only the observed byte survives constant folding. Bind the entire source
snapshot so that even a different program with the same exit byte is rejected. -/
def artifact (source : String) (status : UInt8) : String :=
  (Lean.Json.mkObj [
    ("version", Lean.toJson 16), ("fixedSource", Lean.toJson source),
    ("contract", Lean.toJson "aethel-fix64-v1"),
    ("fields", Lean.toJson [("answer", status.toNat)]),
    ("result", Lean.toJson 0), ("body", Lean.toJson "done")]).compress

def matchesArtifact (source candidate : String) (status : UInt8) : Prop :=
  candidate.trimAscii.toString = artifact source status

structure Accepted (source candidate : String) (file : ByteArray) where
  status : UInt8
  image : Image
  evaluated : evaluate source = .ok status
  bound : matchesArtifact source candidate status
  loaded : NativeLinuxX86.parse file = some image
  checked : checkImage image file status = true

def checkNative (source candidate : String) (file : ByteArray) :
    Except String (Accepted source candidate file) := do
  match evaluated : evaluate source with
  | .error msg => throw msg
  | .ok status =>
    if bound : candidate.trimAscii.toString = artifact source status then
      match loaded : NativeLinuxX86.parse file with
      | none => throw "unsupported fixed-point ELF image"
      | some image =>
        if checked : checkImage image file status = true then
          return ⟨status, image, evaluated, bound, loaded, checked⟩
        else throw "machine code disagrees with fix64 observation"
    else throw "fixed-point MIR differs from the checked source"

theorem Accepted.correspondence {source candidate : String} {file : ByteArray}
    (a : Accepted source candidate file) :
    Executes source a.status ∧ matchesArtifact source candidate a.status ∧
    NativeLinuxX86.parse file = some a.image ∧
    ∀ rax rdi, NativeLinuxX86.Runs a.image file ⟨a.image.entry, rax, rdi⟩ a.status :=
  ⟨evaluate_sound a.evaluated, a.bound, a.loaded, checkImage_sound a.checked⟩

/-- Even different accepted binaries must implement the same observation. -/
theorem Accepted.same_status {source m₁ m₂ : String} {f₁ f₂ : ByteArray}
    (a : Accepted source m₁ f₁) (b : Accepted source m₂ f₂) :
    a.status = b.status :=
  Except.ok.inj (a.evaluated.symm.trans b.evaluated)

end Aethel.FixedProgram

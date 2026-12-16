import Aethel.Native.FixedExit

/-! Exit-only AArch64 correspondence for closed fix64 programs. Assume Linux
loads the admitted 4 KiB page profile at its declared addresses and honors
the exit syscall. All fetched instructions are aligned little-endian words. -/
namespace Aethel.FixedArm

open NativeLinuxX86 (Image parseFor)
open FixedProgram (artifact matchesArtifact evaluate evaluate_sound Executes)

structure Registers where
  pc : Nat
  x0 : Nat
  x8 : Nat

def fetch (image : Image) (file : ByteArray) (pc : Nat) : Option Nat := do
  if pc % 4 != 0 then return ← none
  let some [a, b, c, d] := image.fetch file pc 4 | none
  return a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat

/-- MOVZ Wd, #imm16 writes the zero-extended immediate to Xd.
    SVC #0 with X8 = 93 exits with the low byte of X0. -/
inductive Step (image : Image) (file : ByteArray) :
    Registers → (Registers ⊕ UInt8) → Prop where
  | movW0 {r : Registers} (imm : UInt16)
      (code : fetch image file r.pc = some (0x52800000 + 32 * imm.toNat)) :
      Step image file r (.inl { r with pc := r.pc + 4, x0 := imm.toNat })
  | movW8 {r : Registers} (imm : UInt16)
      (code : fetch image file r.pc = some (0x52800008 + 32 * imm.toNat)) :
      Step image file r (.inl { r with pc := r.pc + 4, x8 := imm.toNat })
  | exit {r : Registers}
      (code : fetch image file r.pc = some 0xd4000001)
      (number : r.x8 = 93) : Step image file r (.inr r.x0.toUInt8)

inductive Runs (image : Image) (file : ByteArray) : Registers → UInt8 → Prop where
  | exit : Step image file r (.inr status) → Runs image file r status
  | next : Step image file r (.inl s) → Runs image file s status → Runs image file r status

def checkImage (image : Image) (file : ByteArray) (status : UInt8) : Bool :=
  fetch image file image.entry == some (0x52800000 + 32 * status.toNat) &&
  fetch image file (image.entry + 4) == some 0x52800ba8 &&
  fetch image file (image.entry + 8) == some 0xd4000001

theorem checkImage_sound {image : Image} {file : ByteArray} {status : UInt8}
    (checked : checkImage image file status = true) (x0 x8 : Nat) :
    Runs image file ⟨image.entry, x0, x8⟩ status := by
  simp only [checkImage, Bool.and_eq_true, beq_iff_eq] at checked
  refine .next (.movW0 status.toUInt16 ?_) (.next (.movW8 93 checked.1.2) (.exit ?_))
  · simpa using checked.1.1
  · simpa using (@Step.exit image file ⟨image.entry + 8, status.toNat, 93⟩ checked.2 rfl)

structure Accepted (source candidate : String) (file : ByteArray) where
  status : UInt8
  image : Image
  evaluated : evaluate source = .ok status
  bound : matchesArtifact source candidate status
  loaded : parseFor 183 file = some image
  checked : checkImage image file status = true

def checkNative (source candidate : String) (file : ByteArray) :
    Except String (Accepted source candidate file) := do
  match evaluated : evaluate source with
  | .error msg => throw msg
  | .ok status =>
    if bound : candidate.trimAscii.toString = artifact source status then
      match loaded : parseFor 183 file with
      | none => throw "unsupported AArch64 Linux ELF image"
      | some image =>
        if checked : checkImage image file status = true then
          return ⟨status, image, evaluated, bound, loaded, checked⟩
        else throw "AArch64 instructions disagree with fix64 observation"
    else throw "fixed-point MIR differs from the checked source"

theorem Accepted.correspondence {source candidate : String} {file : ByteArray}
    (a : Accepted source candidate file) :
    Executes source a.status ∧ matchesArtifact source candidate a.status ∧
    parseFor 183 file = some a.image ∧
    ∀ x0 x8, Runs a.image file ⟨a.image.entry, x0, x8⟩ a.status :=
  ⟨evaluate_sound a.evaluated, a.bound, a.loaded, checkImage_sound a.checked⟩

theorem Accepted.same_status_x86 {source m₁ m₂ : String} {f₁ f₂ : ByteArray}
    (a : Accepted source m₁ f₁) (b : FixedProgram.Accepted source m₂ f₂) :
    a.status = b.status :=
  Except.ok.inj (a.evaluated.symm.trans b.evaluated)

end Aethel.FixedArm

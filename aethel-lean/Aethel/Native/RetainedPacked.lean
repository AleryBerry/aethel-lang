import Aethel.Native.TraceX86

namespace Aethel.NativeLinuxX86

namespace PackedPair

def layout : PackedMIR.LayoutClaim :=
  ⟨1, 1, [⟨[0], 0, some 0, 4, 1⟩, ⟨[1], 0, some 4, 4, 1⟩]⟩

private def unsignedNibble : Option AutomaticLayout.PackedType → Bool
  | some (.range width false 0 15) => width.bits == 4
  | _ => false

def profile (mir : PackedMIR.Module) : Bool :=
  unsignedNibble (mir.schema.typeAt [0]) && unsignedNibble (mir.schema.typeAt [1]) &&
  mir.initial == [([0], 3), ([1], 10)] &&
  match mir.operations with
  | [.openScope 0 [] .exclusive, .store 0 [0] [0] 6, .load 0 [1] [0], .closeScope 0] => true
  | _ => false

def update (a : UInt8) : UInt8 := (a &&& 0xf0) ||| 6

theorem update_fields (a : UInt8) :
    update a >>> 4 = a >>> 4 ∧ update a &&& 15 = 6 := by
  constructor <;> apply UInt8.toBitVec_inj.mp <;> simp [update] <;> ext i hi <;>
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

def operands (owner : Nat) : List Core.ByteAccess :=
  [.read ⟨owner, 0⟩, .write ⟨owner, 0⟩ (update 0xa3), .read ⟨owner, 0⟩]

def events : List Trace.Access :=
  [.write 0 0xa3, .read 0 0xa3, .write 0 (update 0xa3), .read 0 (update 0xa3)]

/-- Slot zero is the one-byte interval [entry RSP - 1, entry RSP).
No other allocation or byte offset has a native address in this profile. -/
def stackSlot (owner : Nat) (loc : ByteLocation) : Option Nat :=
  if loc.allocation = owner ∧ loc.offset < 1 then some loc.offset else none

end PackedPair

open PackedPair

structure RetainedPacked (source candidate : String) (file : ByteArray) where
  matched : SourcePacked.Matched source candidate
  image : Image
  admission : SourcePacked.verifyMIR source candidate = .ok matched
  shape : profile matched.accepted.mir = true
  placement : matched.accepted.mir.layout = layout
  initial : matched.accepted.checked.initial.heap.allocation matched.accepted.checked.record.owner =
    some ⟨matched.accepted.checked.record.owner, [0xa3]⟩
  final : matched.accepted.checked.final.memory.heap.allocation matched.accepted.checked.record.owner =
    some ⟨matched.accepted.checked.record.owner, [update 0xa3]⟩
  accesses : matched.accepted.checked.kernelOperands = some (operands matched.accepted.checked.record.owner)
  result : matched.accepted.code = 10
  loaded : parse file = some image
  machine : Trace.run 32 image file (Trace.initial image 1) = some (events, 10)

def checkRetainedPacked (source candidate : String) (file : ByteArray) :
    Except String (RetainedPacked source candidate file) := do
  match admission : SourcePacked.verifyMIR source candidate with
  | .error e => throw s!"packed source MIR admission failed: {repr e}"
  | .ok matched =>
    let checked := matched.accepted.checked
    let owner := checked.record.owner
    if shape : profile matched.accepted.mir = true then
      if placement : matched.accepted.mir.layout = layout then
        if initial : checked.initial.heap.allocation owner = some ⟨owner, [0xa3]⟩ then
          if final : checked.final.memory.heap.allocation owner = some ⟨owner, [update 0xa3]⟩ then
            if accesses : checked.kernelOperands = some (operands owner) then
              if result : matched.accepted.code = 10 then
                match loaded : parse file with
                | none => throw "unsupported ELF image"
                | some image =>
                  if machine : Trace.run 32 image file (Trace.initial image 1) = some (events, 10) then
                    return ⟨matched, image, admission, shape, placement, initial, final, accesses,
                      result, loaded, machine⟩
                  else throw "native packed execution, byte trace or exit differs from checked source"
              else throw "packed result differs"
            else throw "packed byte operands differ"
          else throw "packed final byte differs"
        else throw "packed initial byte differs"
      else throw "unsupported packed layout"
    else throw "unsupported packed program"

theorem RetainedPacked.correspondence {source candidate : String} {file : ByteArray}
    (accepted : RetainedPacked source candidate file) :
    let verified := accepted.matched.accepted
    let checked := verified.checked
    let owner := checked.record.owner
    SourcePacked.verifyMIR source candidate = .ok accepted.matched ∧
    layout.Describes checked.record ∧
    Trace.Runs accepted.image file (Trace.initial accepted.image 1) events 10 ∧
    checked.initial.heap.allocation owner = some ⟨owner, [0xa3]⟩ ∧
    checked.final.memory.heap.allocation owner = some ⟨owner, [update 0xa3]⟩ ∧
    (update 0xa3 >>> 4 = (0xa3 : UInt8) >>> 4 ∧ update 0xa3 &&& 15 = 6) ∧
    checked.final.observations.head? = some 10 ∧
    (∀ access ∈ operands owner, stackSlot owner access.location = some 0) ∧
    ∃ (image : AutomaticLayout.Image checked.record.layout.size), ∃ body reached,
      ReferenceMachineRun (.alloc owner image.toBytes :: body ++ [.destroy owner]) checked.dropped ∧
      Core.ByteOperands checked.initial.heap body (operands owner) reached ∧
      reached.withoutObservations = checked.final.memory.heap.withoutObservations := by
  let checked := accepted.matched.accepted.checked
  have placement := (PackedMIR.describe_correct checked.record layout).mp
    (checked.placement.trans accepted.placement)
  refine ⟨accepted.admission, placement, Trace.run_sound accepted.machine, accepted.initial,
    accepted.final, update_fields _, accepted.matched.accepted.agreement.trans
      (congrArg some accepted.result), ?_, ?_⟩
  · intro access member
    simp [operands] at member
    rcases member with rfl | rfl | rfl <;> simp [stackSlot, Core.ByteAccess.location]
  · obtain ⟨image, body, actual, reached, program, accesses, bytes, final, _, _⟩ :=
      checked.kernelOperands_correct
    obtain ⟨steps, computed, runs⟩ := checked.kernelProgram_correct
    have same := Option.some.inj (computed.symm.trans program)
    have agree := Option.some.inj (accesses.symm.trans accepted.accesses)
    exact ⟨image, body, reached, .ofStorageRun (same ▸ runs), agree ▸ bytes, final⟩

end Aethel.NativeLinuxX86

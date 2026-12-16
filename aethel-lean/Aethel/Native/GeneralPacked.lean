import Aethel.Native.TraceX86

namespace Aethel.NativeLinuxX86

namespace GeneralPacked

/-- Slot zero is at RSP - 1. Place byte zero at RSP - 128 so that increasing
logical offsets correspond to increasing addresses in the private stack. -/
def slot (offset : Nat) : Nat := 127 - offset

theorem slot_address {rsp size offset alignment : Nat}
    (room : 128 ≤ rsp) (entry : 16 ∣ rsp) (aligned : alignment ∣ 16)
    (fits : size ≤ 128) (inside : offset < size) :
    alignment ∣ rsp - 128 ∧ slot offset < 128 ∧
    rsp - 1 - slot offset = rsp - 128 + offset ∧
    rsp - 128 + offset < rsp - 128 + size := by
  refine ⟨Nat.dvd_trans aligned (Nat.dvd_sub entry (by decide)), ?_⟩
  unfold slot
  omega

def initialWrites (bytes : List UInt8) : List Trace.Access :=
  bytes.zipIdx.map fun (value, offset) => .write (slot offset) value

/-- Each reference operand corresponds to exactly one physical access. Reads
observe the latest contents and stores change only the addressed byte. -/
inductive Matches (owner : Nat) :
    List UInt8 → List Core.ByteAccess → List Trace.Access → List UInt8 → Prop
  | nil : Matches owner bytes [] [] bytes
  | read (live : bytes[offset]? = some value)
      (rest : Matches owner bytes accesses events final) :
      Matches owner bytes (.read ⟨owner, offset⟩ :: accesses)
        (.read (slot offset) value :: events) final
  | write (live : offset < bytes.length)
      (rest : Matches owner (bytes.set offset value) accesses events final) :
      Matches owner bytes (.write ⟨owner, offset⟩ value :: accesses)
        (.write (slot offset) value :: events) final

def replay (owner : Nat) (bytes : List UInt8) :
    List Core.ByteAccess → Option (List Trace.Access × List UInt8)
  | [] => some ([], bytes)
  | .read loc :: rest => do
    guard (loc.allocation = owner)
    let value ← bytes[loc.offset]?
    let (tail, final) ← replay owner bytes rest
    return (.read (slot loc.offset) value :: tail, final)
  | .write loc value :: rest => do
    guard (loc.allocation = owner ∧ loc.offset < bytes.length)
    let (tail, final) ← replay owner (bytes.set loc.offset value) rest
    return (.write (slot loc.offset) value :: tail, final)

theorem replay_sound {owner bytes accesses events final}
    (computed : replay owner bytes accesses = some (events, final)) :
    Matches owner bytes accesses events final := by
  induction accesses generalizing bytes events with
  | nil => cases computed; exact .nil
  | cons head rest ih =>
    cases head with
    | read loc =>
      obtain ⟨id, offset⟩ := loc
      by_cases same : id = owner
      · subst id
        simp [replay, guard, bind, Option.bind_eq_some_iff] at computed
        obtain ⟨_, live, _, tail, rfl⟩ := computed
        exact .read live (ih tail)
      · simp [replay, guard, same, failure] at computed
    | write loc value =>
      obtain ⟨id, offset⟩ := loc
      by_cases live : id = owner ∧ offset < bytes.length
      · obtain ⟨rfl, bound⟩ := live
        simp [replay, guard, bound, bind, Option.bind_eq_some_iff] at computed
        obtain ⟨_, tail, rfl⟩ := computed
        exact .write bound (ih tail)
      · simp [replay, guard, live, failure] at computed

theorem replay_complete {owner bytes accesses events final}
    (matched : Matches owner bytes accesses events final) :
    replay owner bytes accesses = some (events, final) := by
  induction matched with
  | nil => rfl
  | read live _ ih => simp [replay, guard, live, ih]
  | write live _ ih => simp [replay, guard, live, ih]

end GeneralPacked

open GeneralPacked

def sequentialPacked (mir : PackedMIR.Module) : Bool :=
  mir.operations.all fun op => match op with
    | .fork .. => false
    | _ => true

structure GeneralPacked (source candidate : String) (file : ByteArray) where
  matched : SourcePacked.Matched source candidate
  image : Image
  initial : List UInt8
  final : List UInt8
  accesses : List Core.ByteAccess
  events : List Trace.Access
  result : Int
  admission : SourcePacked.verifyMIR source candidate = .ok matched
  sequential : sequentialPacked matched.accepted.mir = true
  fits : matched.accepted.checked.record.layout.size ≤ 128
  aligned : matched.accepted.checked.record.layout.alignment ∣ 16
  allocated : matched.accepted.checked.initial.heap.allocation matched.accepted.checked.record.owner =
    some ⟨matched.accepted.checked.record.owner, initial⟩
  finished : matched.accepted.checked.final.memory.heap.allocation matched.accepted.checked.record.owner =
    some ⟨matched.accepted.checked.record.owner, final⟩
  operands : matched.accepted.checked.kernelOperands = some accesses
  agreement : replay matched.accepted.checked.record.owner initial accesses = some (events, final)
  observed : matched.accepted.result = some result
  loaded : parse file = some image
  machine : Trace.run 100000 image file (Trace.initial image 128) =
    some (initialWrites initial ++ events, UInt8.ofInt result)

private def requirePacked (p : Prop) [Decidable p] (error : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error error

private def packedValue {α : Type} (value : Option α) (error : String) :
    Except String {x // value = some x} :=
  match value with
  | none => .error error
  | some x => .ok ⟨x, rfl⟩

def checkGeneralPacked (source candidate : String) (file : ByteArray) :
    Except String (GeneralPacked source candidate file) := do
  match admission : SourcePacked.verifyMIR source candidate with
  | .error e => throw s!"packed source MIR admission failed: {repr e}"
  | .ok matched =>
    let checked := matched.accepted.checked
    let owner := checked.record.owner
    let layout := checked.record.layout
    let ⟨sequential⟩ ← requirePacked (sequentialPacked matched.accepted.mir = true)
      "packed fork is outside the sequential profile"
    let ⟨fits⟩ ← requirePacked (layout.size ≤ 128) "packed allocation exceeds the private stack"
    let ⟨aligned⟩ ← requirePacked (layout.alignment ∣ 16) "unsupported packed alignment"
    let ⟨start, allocated⟩ ← packedValue (checked.initial.heap.allocation owner) "missing initial allocation"
    let ⟨finish, finished⟩ ← packedValue (checked.final.memory.heap.allocation owner) "missing final allocation"
    let ⟨sameStart⟩ ← requirePacked (start.owner = owner) "wrong initial owner"
    let ⟨sameEnd⟩ ← requirePacked (finish.owner = owner) "wrong final owner"
    let ⟨accesses, operands⟩ ← packedValue checked.kernelOperands "missing packed byte operands"
    let ⟨⟨events, final⟩, agreement⟩ ← packedValue (replay owner start.bytes accesses)
      "invalid packed byte operands"
    let ⟨same⟩ ← requirePacked (final = finish.bytes) "packed byte replay differs from final allocation"
    let ⟨result, observed⟩ ← packedValue matched.accepted.result "missing packed result"
    let ⟨image, loaded⟩ ← packedValue (parse file) "unsupported ELF image"
    let ⟨machine⟩ ← requirePacked (Trace.run 100000 image file (Trace.initial image 128) =
      some (initialWrites start.bytes ++ events, UInt8.ofInt result))
      "native packed execution, byte trace or exit differs from checked source"
    return ⟨matched, image, start.bytes, finish.bytes, accesses, events, result, admission,
      sequential, fits, aligned, allocated.trans (congrArg (fun o => some (Core.Allocation.mk o start.bytes)) sameStart),
      finished.trans (congrArg (fun o => some (Core.Allocation.mk o finish.bytes)) sameEnd), operands, same ▸ agreement, observed, loaded, machine⟩

private theorem allocation_bytes {mir : PackedMIR.Module} (checked : PackedMIR.Accepted mir)
    {initial bytes : List UInt8} {body : Core.Program}
    (allocated : checked.initial.heap.allocation checked.record.owner =
      some ⟨checked.record.owner, initial⟩)
    (program : checked.kernelProgram = some (.alloc checked.record.owner bytes :: body ++
      [.destroy checked.record.owner])) : bytes = initial := by
  simp [PackedMIR.Accepted.kernelProgram, AutomaticLayout.PackedRecord.Memory.allocationInstruction,
    allocated, bind, Option.bind_eq_some_iff] at program
  exact program.2.symm

theorem GeneralPacked.correspondence {source candidate : String} {file : ByteArray}
    (accepted : GeneralPacked source candidate file) :
    let verified := accepted.matched.accepted
    let checked := verified.checked
    let owner := checked.record.owner
    let layout := checked.record.layout
    SourcePacked.verifyMIR source candidate = .ok accepted.matched ∧
    verified.mir.layout.Describes checked.record ∧
    parse file = some accepted.image ∧
    Trace.Runs accepted.image file (Trace.initial accepted.image 128)
      (initialWrites accepted.initial ++ accepted.events) (UInt8.ofInt accepted.result) ∧
    verified.result = some accepted.result ∧
    checked.final.memory.heap.allocation owner = some ⟨owner, accepted.final⟩ ∧
    Matches owner accepted.initial accepted.accesses accepted.events accepted.final ∧
    accepted.initial.length = layout.size ∧
    (∀ rsp, 128 ≤ rsp → 16 ∣ rsp → ∀ offset, offset < layout.size →
      layout.alignment ∣ rsp - 128 ∧ slot offset < 128 ∧
      rsp - 1 - slot offset = rsp - 128 + offset ∧
      rsp - 128 + offset < rsp - 128 + layout.size) ∧
    (∀ access ∈ accepted.accesses, access.location.allocation = owner ∧
      access.location.offset < layout.size) ∧
    ∃ body reached,
      ReferenceMachineRun (.alloc owner accepted.initial :: body ++ [.destroy owner]) checked.dropped ∧
      Core.ByteOperands checked.initial.heap body accepted.accesses reached ∧
      reached.withoutObservations = checked.final.memory.heap.withoutObservations := by
  let checked := accepted.matched.accepted.checked
  obtain ⟨image, body, actual, reached, program, accesses, bytes, final, _, bounds⟩ :=
    checked.kernelOperands_correct
  obtain ⟨steps, computed, runs⟩ := checked.kernelProgram_correct
  have allocated := allocation_bytes checked accepted.allocated program
  have agree := Option.some.inj (accesses.symm.trans accepted.operands)
  have same := Option.some.inj (computed.symm.trans program)
  refine ⟨accepted.admission, (PackedMIR.describe_correct _ _).mp checked.placement,
    accepted.loaded, Trace.run_sound accepted.machine, accepted.observed, accepted.finished,
    replay_sound accepted.agreement, ?_, fun _ room entry _ inside =>
      slot_address room entry accepted.aligned accepted.fits inside,
    agree ▸ bounds, body, reached, ?_, agree ▸ bytes, final⟩
  · rw [← allocated]
    simp [AutomaticLayout.Image.toBytes, checked]
  · rw [allocated] at same
    exact .ofStorageRun (same ▸ runs)

end Aethel.NativeLinuxX86

import Aethel.Native.TraceX86

namespace Aethel.NativeLinuxX86

namespace MixedStack

/-- The first six descending stack slots hold three two-byte records.
The packed allocation grows from slot 127 toward slot six in ascending address order. -/
def location (slot : Nat) : ByteLocation :=
  if slot < 6 then ⟨slot / 2, slot % 2⟩ else ⟨3, 127 - slot⟩

theorem separate (owner offset index : Nat) (record : owner < 3) (field : offset < 2)
    (bounded : index < 122) :
    location (2 * owner + offset) = ⟨owner, offset⟩ ∧
    location (127 - index) = ⟨3, index⟩ ∧ 2 * owner + offset < 127 - index := by
  simp [location, show 2 * owner + offset < 6 by omega, show ¬127 - index < 6 by omega] <;> omega

def project (size : Nat) (events : List Trace.Access) : Option (List Core.ByteAccess) :=
  events.mapM fun
    | .read slot _ => if slot < 6 ∨ 128 - size ≤ slot ∧ slot < 128 then some (.read (location slot)) else none
    | .write slot byte => if slot < 6 ∨ 128 - size ≤ slot ∧ slot < 128 then some (.write (location slot) byte) else none
    | .call _ _ | .ret => none

def writes (owner : Nat) (bytes : List UInt8) : List Core.ByteAccess :=
  bytes.zipIdx.map fun (byte, offset) => .write ⟨owner, offset⟩ byte

def records {source : String} (v : MixedSource.Verified source) : List (List UInt8) :=
  v.producer.mir.records.map fun record => record.2.map Prod.snd

def initWrites {source : String} (v : MixedSource.Verified source) : List Core.ByteAccess :=
  (records v).zipIdx.flatMap fun (bytes, owner) => writes owner bytes

structure Evidence {source : String} (v : MixedSource.Verified source) (image : Image)
    (file : ByteArray) where
  producer : List Core.ByteAccess
  initial : List UInt8
  packed : List Core.ByteAccess
  events : List Trace.Access
  shape : (records v).map List.length = [2, 2, 2]
  owner : v.replay.record.owner = 3
  alignment : v.packed.mir.layout.alignment = 1
  resultLocation : v.entry.handle.location = ⟨0, 1⟩
  producerTrace : Core.traceByteOperands ({} : Core.State).resources v.entry.program = some producer
  allocation : v.replay.initial.heap.allocation 3 = some ⟨3, initial⟩
  bounded : initial.length ≤ 122
  packedTrace : v.packedOperands = some packed
  result : v.packed.result = some v.entry.value.toNat
  machine : Trace.run 256 image file (Trace.initial image 128) =
    some (events, v.entry.value)
  handoff : events[(initWrites v).length + producer.length]? = some (.read 1 v.entry.value)
  agreement : project initial.length events = some (initWrites v ++ producer ++ [.read v.entry.handle.location] ++
    writes 3 initial ++ packed)

end MixedStack

structure RetainedMixed (source candidate : String) (file : ByteArray) where
  matched : MixedSource.Matched source candidate
  image : Image
  admission : MixedSource.verifyMIR source candidate = .ok matched
  loaded : parse file = some image
  evidence : MixedStack.Evidence matched.accepted image file

open MixedStack

private def mixedEvidence {source : String} (v : MixedSource.Verified source)
    (image : Image) (file : ByteArray) : Except String (Evidence v image file) := do
  if profile : (records v).map List.length = [2, 2, 2] ∧ v.replay.record.owner = 3 ∧
      v.packed.mir.layout.alignment = 1 ∧ v.entry.handle.location = ⟨0, 1⟩ ∧
      v.packed.result = some v.entry.value.toNat then
    match producerTrace : Core.traceByteOperands ({} : Core.State).resources v.entry.program,
        allocation : v.replay.initial.heap.allocation 3, packedTrace : v.packedOperands with
    | some producer, some ⟨3, initial⟩, some packed =>
      if bounded : initial.length ≤ 122 then
        match machine : Trace.run 256 image file (Trace.initial image 128) with
        | none => throw "unsupported or unsafe mixed native execution"
        | some (events, status) =>
          if same : status = v.entry.value ∧
              events[(initWrites v).length + producer.length]? = some (.read 1 v.entry.value) ∧
              project initial.length events = some (initWrites v ++ producer ++
                [.read v.entry.handle.location] ++ writes 3 initial ++ packed) then
            return ⟨producer, initial, packed, events, profile.1, profile.2.1, profile.2.2.1,
              profile.2.2.2.1, producerTrace, allocation, bounded, packedTrace, profile.2.2.2.2,
              same.1 ▸ machine, same.2.1, same.2.2⟩
          else throw "mixed byte trace, handoff or exit differs from checked source"
      else throw "mixed stack allocations overlap"
    | _, _, _ => throw "missing mixed allocation or byte trace"
  else throw "unsupported mixed profile"

def checkRetainedMixed (source candidate : String) (file : ByteArray) :
    Except String (RetainedMixed source candidate file) := do
  match admission : MixedSource.verifyMIR source candidate with
  | .error error => throw s!"mixed source MIR admission failed: {repr error}"
  | .ok matched =>
    match loaded : parse file with
    | none => throw "unsupported ELF image"
    | some image =>
      return ⟨matched, image, admission, loaded, ← mixedEvidence matched.accepted image file⟩

theorem RetainedMixed.correspondence {source candidate : String} {file : ByteArray}
    (accepted : RetainedMixed source candidate file) :
    let v := accepted.matched.accepted
    let e := accepted.evidence
    MixedSource.verifyMIR source candidate = .ok accepted.matched ∧
    parse file = some accepted.image ∧
    Trace.Runs accepted.image file (Trace.initial accepted.image 128) e.events v.entry.value ∧
    v.producer.value = some v.entry.value ∧
    v.readState.observations.head? = some v.entry.value ∧
    v.packed.result = some v.entry.value.toNat ∧
    v.replay.final.observations.head? = some v.packed.code ∧
    v.final.allocations = [] ∧
    e.events[(initWrites v).length + e.producer.length]? = some (.read 1 v.entry.value) ∧
    project e.initial.length e.events = some (initWrites v ++ e.producer ++
      [.read v.entry.handle.location] ++ writes 3 e.initial ++ e.packed) ∧
    (∀ a b i, a < 3 → b < 2 → i < e.initial.length →
      location (2 * a + b) = ⟨a, b⟩ ∧ location (127 - i) = ⟨3, i⟩ ∧ 2 * a + b < 127 - i) ∧
    v.replay.initial.heap.allocation 3 = some ⟨3, e.initial⟩ ∧
    Core.ByteOperands {} v.entry.program e.producer v.entry.before ∧
    ∃ (allocated : AutomaticLayout.Image v.replay.record.layout.size), ∃ body reached,
      Core.ByteOperands v.replay.initial.heap body e.packed reached ∧
      ReferenceMachineRun
        ((v.entry.program ++ [.read v.producer.mir.result, .alloc 3 allocated.toBytes]) ++
          body ++ (.destroy 3 :: v.producer.mir.cleanup.tail)) v.final := by
  let v := accepted.matched.accepted
  let e := accepted.evidence
  obtain ⟨value, _, handoff, _⟩ := v.byteHeap_execution
  refine ⟨accepted.admission, accepted.loaded, Trace.run_sound e.machine, value, handoff,
    e.result, v.replay.agrees, v.closed, e.handoff, e.agreement,
    fun a b i ha hb hi => separate a b i ha hb (Nat.lt_of_lt_of_le hi e.bounded),
    e.allocation, ?_, ?_⟩
  · obtain ⟨accesses, operands⟩ := v.entry.execution.byteOperands
    exact Option.some.inj (operands.computes.symm.trans e.producerTrace) ▸ operands
  · obtain ⟨body, accesses, reached, program, trace, operands⟩ := v.packedOperands_correct
    obtain ⟨steps, computed, run⟩ := v.replay.runs.kernel_trace
    have same := Option.some.inj (computed.symm.trans program)
    have agree := Option.some.inj (trace.symm.trans e.packedTrace)
    obtain ⟨image, allocated⟩ := AutomaticLayout.PackedRecord.allocate_kernel v.replay.allocated
    have started := v.entry.execution.append (.cons v.read (.cons allocated .nil))
    have stopped := (Core.Runs.cons v.replay.cleanup v.cleanup).onStorage
    have safe := ReferenceMachineRun.ofStorageRun ((started.onStorage.append run).append stopped)
    exact ⟨image, body, reached, agree ▸ operands, e.owner ▸ same ▸ safe⟩

end Aethel.NativeLinuxX86

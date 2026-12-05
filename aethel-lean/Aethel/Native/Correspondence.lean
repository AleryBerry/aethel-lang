import Aethel.Native.ReferenceTrace
import Aethel.Native.TraceX86

namespace Aethel.NativeLinuxX86

open SourceVerification

/-- Elision is allowed for the original exit-only profile. Other record
programs must match their retained physical accesses. -/
def Operations.exitOnly : Operations → Bool
  | .done => true
  | .assign (.field _) _ rest | .copy (.field _) (.field _) rest => exitOnly rest
  | _ => false

def exitOnly (record : SourceMIR) : Bool :=
  record.functions.isEmpty && record.scopedHelpers.isEmpty && Operations.exitOnly record.body

/-- Stack slots beyond the record are private counters or temporary bytes.
Calls have separate admission evidence and cannot enter a record trace. -/
def projectRecord (width : Nat) : List Trace.Access → Option (List Core.ByteAccess)
  | [] => some []
  | first :: rest => do
    let tail ← projectRecord width rest
    match first with
    | .read slot _ => return if slot < width then .read ⟨0, slot⟩ :: tail else tail
    | .write slot value => return if slot < width then .write ⟨0, slot⟩ value :: tail else tail
    | .call _ _ | .ret => none

def traceFuel : Nat := 100000

structure RetainedRecord (source candidate : String) (file : ByteArray) where
  record : Verified source
  image : Image
  expected : List Core.ByteAccess
  actual : List Trace.Access
  status : UInt8
  admission : checkReferenceSource source (some candidate) = .ok (.record record)
  loaded : parse file = some image
  reference : NativeReference.recordTrace record = some (expected, status)
  machine : Trace.run traceFuel image file (Trace.initial image 128) = some (actual, status)
  agreement : projectRecord record.mir.fields.length actual = some expected

def checkRetainedRecord (source candidate : String) (file : ByteArray) :
    Except String (RetainedRecord source candidate file) := do
  match admission : checkReferenceSource source (some candidate) with
  | .error error => throw s!"source MIR admission failed: {repr error}"
  | .ok (.record record) =>
    match loaded : parse file with
    | none => throw "unsupported ELF image"
    | some image =>
      match reference : NativeReference.recordTrace record with
      | none => throw "reference execution did not produce a byte trace"
      | some (expected, status) =>
        match machine : Trace.run traceFuel image file (Trace.initial image 128) with
        | none => throw "unsupported, unsafe, or nonterminating native execution"
        | some (actual, returned) =>
          if same : returned = status then
            if agreement : projectRecord record.mir.fields.length actual = some expected then
              return ⟨record, image, expected, actual, status, admission, loaded, reference,
                same ▸ machine, agreement⟩
            else throw "native record access trace differs from checked source"
          else throw "native exit status differs from checked source"
  | .ok _ => throw "native correspondence requires byte-record MIR"

theorem RetainedRecord.correspondence {source candidate : String} {file : ByteArray}
    (accepted : RetainedRecord source candidate file) :
    Trace.Runs accepted.image file (Trace.initial accepted.image 128) accepted.actual accepted.status ∧
    ∃ steps final body,
      Structured.Executes Functional.Env.empty {} accepted.record.mir.code steps final ∧
      Core.ByteOperands {} steps body final ∧
      projectRecord accepted.record.mir.fields.length accepted.actual =
        some (NativeReference.recordInitialWrites accepted.record.mir ++ body) ∧
      final.observations.head? = some accepted.status ∧ ReferenceMachineRun steps final := by
  refine ⟨Trace.run_sound accepted.machine, ?_⟩
  obtain ⟨steps, final, body, execution, bytes, access, observed, safe⟩ :=
    NativeReference.recordTrace_sound accepted.reference
  exact ⟨steps, final, body, execution, bytes, access ▸ accepted.agreement, observed, safe⟩

inductive ForeignObservation where
  | byte (access : Core.ByteAccess)
  | call (slot : Nat)
  | ret
  deriving DecidableEq

private def projectForeign (width : Nat) : List Trace.Access → List ForeignObservation :=
  List.filterMap fun
    | .read slot _ => if slot < width then some (.byte (.read ⟨0, slot⟩)) else none
    | .write slot value => if slot < width then some (.byte (.write ⟨0, slot⟩ value)) else none
    | .call _ slot => some (.call slot)
    | .ret => some .ret

/-- Each call on this ABI profile passes a single exclusive byte by pointer and length. -/
private def expectedCall (call : NativeReference.ForeignEvent) : Option (List ForeignObservation) := do
  let [slice] := call.slices | none
  if slice.owner != 0 || slice.len != 1 || slice.elemSize != 1 || slice.mode != .exclusive then
    none
  else
    return [.call slice.byteOffset] ++ call.accesses.map .byte ++ [.ret]

private def expectedForeign (trace : NativeReference.ForeignTrace) : Option (List ForeignObservation) := do
  let calls ← trace.calls.mapM expectedCall
  return trace.before.map .byte ++ calls.flatten ++ trace.after.map .byte

structure RetainedForeign (source candidate : String) (file : ByteArray) (modelText : String) where
  accepted : VerifiedRustSource source
  model : RustModels
  image : Image
  expected : NativeReference.ForeignTrace
  actual : List Trace.Access
  observations : List ForeignObservation
  admission : checkReferenceSource source (some candidate) = .ok (.rust accepted)
  decoded : decodeRustModels modelText = .ok model
  loaded : parse file = some image
  reference : NativeReference.rustTrace accepted model = some expected
  machine : Trace.run traceFuel image file (Trace.initial image 128) = some (actual, expected.status)
  contract : expectedForeign expected = some observations
  agreement : projectForeign accepted.record.mir.fields.length actual = observations

def checkRetainedForeign (source candidate : String) (file : ByteArray) (modelText : String) :
    Except String (RetainedForeign source candidate file modelText) := do
  match admission : checkReferenceSource source (some candidate) with
  | .error error => throw s!"source MIR admission failed: {repr error}"
  | .ok (.rust accepted) =>
    match decoded : decodeRustModels modelText with
    | .error error => throw error
    | .ok model =>
      match loaded : parse file with
      | none => throw "unsupported ELF image"
      | some image =>
        match reference : NativeReference.rustTrace accepted model with
        | none => throw "foreign model rejected by source verification"
        | some expected =>
          match contract : expectedForeign expected with
          | none => throw "unsupported foreign call profile"
          | some observations =>
            match machine : Trace.run traceFuel image file (Trace.initial image 128) with
            | none => throw "unsupported, unsafe, or nonterminating native execution"
            | some (actual, returned) =>
              if same : returned = expected.status then
                if agreement : projectForeign accepted.record.mir.fields.length actual = observations then
                  return ⟨accepted, model, image, expected, actual, observations, admission, decoded,
                    loaded, reference, same ▸ machine, contract, agreement⟩
                else throw "native call and access trace differs from checked foreign model"
              else throw "native exit status differs from checked foreign model"
  | .ok _ => throw "native foreign correspondence requires Rust source MIR"

theorem RetainedForeign.correspondence {source candidate : String} {file : ByteArray} {modelText : String}
    (result : RetainedForeign source candidate file modelText) :
    Trace.Runs result.image file (Trace.initial result.image 128) result.actual result.expected.status ∧
    RustSourceExecutes result.accepted result.model result.expected.status ∧
    expectedForeign result.expected =
      some (projectForeign result.accepted.record.mir.fields.length result.actual) :=
  ⟨Trace.run_sound result.machine, (NativeReference.rustTrace_sound result.reference).1,
    result.agreement ▸ result.contract⟩

end Aethel.NativeLinuxX86

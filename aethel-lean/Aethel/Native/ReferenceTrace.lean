import Aethel.Source.SequentialVerification

namespace Aethel.NativeReference

open Core SourceVerification

def recordInitialWrites (mir : SourceMIR) : List ByteAccess :=
  mir.fields.zipIdx.map fun ((_, value), offset) => .write ⟨0, offset⟩ value

/-- Each observed initialization write corresponds to the byte of the
actual reference allocation at entry. -/
theorem recordInitialWrites_initialized (mir : SourceMIR) {entry : State}
    (entered : Core.run {} mir.entry = some entry) {access : ByteAccess}
    (member : access ∈ recordInitialWrites mir) :
    ∃ offset value, access = .write ⟨0, offset⟩ value ∧ entry.byte ⟨0, offset⟩ = some value := by
  obtain ⟨⟨⟨name, value⟩, offset⟩, field, rfl⟩ := List.mem_map.mp member
  exact ⟨offset, value, rfl, (mir.entry_initialized entered (List.mk_mem_zipIdx_iff_getElem?.mp field)).2⟩

/-- Resolve the operations of the actual checked source execution. Allocation
initialization is projected to one native store per byte, in field order. -/
def recordTrace {input : String} (record : SourceVerification.Verified input) :
    Option (List ByteAccess × UInt8) := do
  let (steps, final) ← Structured.runCode Functional.Env.empty {} record.mir.code
  let accesses ← traceByteOperands ({} : State).resources steps
  let result ← final.observations.head?
  return (recordInitialWrites record.mir ++ accesses, result)

theorem recordTrace_sound {input : String} {record : SourceVerification.Verified input}
    {accesses : List ByteAccess} {result : UInt8}
    (checked : recordTrace record = some (accesses, result)) :
    ∃ steps final body,
      Structured.Executes Functional.Env.empty {} record.mir.code steps final ∧
      ByteOperands {} steps body final ∧
      accesses = recordInitialWrites record.mir ++ body ∧
      final.observations.head? = some result ∧ ReferenceMachineRun steps final := by
  simp only [recordTrace, bind, Option.bind_eq_some_iff, pure] at checked
  obtain ⟨⟨steps, final⟩, ran, body, projected, value, observed, agreed⟩ := checked
  cases agreed
  have executes := Structured.runCode_sound ran
  obtain ⟨expected, byteRun⟩ := executes.trace.byteOperands
  have same := Option.some.inj (projected.symm.trans byteRun.computes)
  subst expected
  exact ⟨_, _, _, executes, byteRun, rfl, observed, .ofRun executes.trace⟩

open RustFFI

structure ForeignEvent where
  name : String
  target : RustSymbol
  slices : List RustSliceSpec
  accesses : List ByteAccess
  deriving Repr, DecidableEq

private def callProgram (state : State) (slices : List RustSliceSpec)
    (accesses : Program) : Program :=
  let loans := rustCallViews state slices
  acquireViews state.freshHandle loans ++ accesses ++ releaseViews (loans.reverse.map View.id)

private theorem callProgram_runs {state final : State} {slices : List RustSliceSpec}
    {accesses : Program} (ran : RustBorrowedExec state slices accesses final) :
    Runs state (callProgram state slices accesses) final := by
  obtain ⟨_, _, _, _, entered, accessed, released⟩ := ran
  exact (entered.append accessed).append released

def foreignEvents {checked : CheckedRecord} {imports : List RustImport} {calls : List RustCall}
    (model : RustModels) : CheckedRustCalls checked imports calls → State →
    Option (List ForeignEvent × State)
  | .nil, state => some ([], state)
  | .cons call rest, state => do
    let supplied ← model call.decl.target
    let lowered ← lowerRustAdapterTrace call.slices state.freshView supplied
    let next ← runRustBorrowedCall state call.slices lowered
    let accesses ← traceByteOperands state.resources (callProgram state call.slices lowered)
    let (events, final) ← foreignEvents model rest next
    return (⟨call.decl.name, call.decl.target, call.slices, accesses⟩ :: events, final)

/-- Each event identifies the admitted import, the actual slice arguments, and
the authorized operands of its modeled foreign execution. -/
inductive ForeignExecutes {checked : CheckedRecord} {imports : List RustImport} (model : RustModels) :
    {calls : List RustCall} → CheckedRustCalls checked imports calls → State →
    List ForeignEvent → State → Prop where
  | nil : ForeignExecutes model .nil state [] state
  | cons {call : CheckedRustCall checked imports c} {rest : CheckedRustCalls checked imports cs}
      (supplied : model call.decl.target = some trace)
      (lowered : RustAdapterTraceLowers call.slices state.freshView trace program)
      (ran : RustBorrowedExec state call.slices program next)
      (bytes : ByteOperands state (callProgram state call.slices program) accesses next)
      (tail : ForeignExecutes model rest next events final) :
      ForeignExecutes model (.cons call rest) state
        (⟨call.decl.name, call.decl.target, call.slices, accesses⟩ :: events) final

theorem foreignEvents_sound {checked : CheckedRecord} {imports : List RustImport}
    {calls : List RustCall} {accepted : CheckedRustCalls checked imports calls} {model : RustModels}
    {state final : State} {events : List ForeignEvent}
    (computed : foreignEvents model accepted state = some (events, final)) :
    ForeignExecutes model accepted state events final := by
  induction accepted generalizing state final events with
  | nil =>
    cases computed
    exact .nil
  | cons call rest ih =>
    simp only [foreignEvents, bind, Option.bind_eq_some_iff, pure] at computed
    obtain ⟨trace, supplied, program, lowered, next, ran, accesses, projected,
      ⟨tail, endpoint⟩, continued, same⟩ := computed
    cases same
    have execution := (runRustBorrowedCall_correct ..).mp ran
    obtain ⟨expected, byteRun⟩ := (callProgram_runs execution).byteOperands
    have exactEffects := Option.some.inj (projected.symm.trans byteRun.computes)
    subst expected
    exact .cons supplied ((lowerRustAdapterTrace_correct ..).mp lowered) execution byteRun (ih continued)

theorem ForeignExecutes.calls {checked : CheckedRecord} {imports : List RustImport}
    {cs : List RustCall} {accepted : CheckedRustCalls checked imports cs} {model : RustModels}
    {state final : State} {events : List ForeignEvent}
    (ran : ForeignExecutes model accepted state events final) :
    RustCallsExecute model accepted state final := by
  induction ran with
  | nil => exact .nil
  | cons supplied lowered executed _ _ ih => exact .cons supplied lowered executed ih

structure ForeignTrace where
  before : List ByteAccess
  calls : List ForeignEvent
  after : List ByteAccess
  status : UInt8
  deriving Repr, DecidableEq

def rustTrace {input : String} (accepted : VerifiedRustSource input)
    (model : RustModels) : Option ForeignTrace := do
  let mir := accepted.record.mir
  let entry ← Core.run {} mir.entry
  let (steps, body) ← Structured.runCode Functional.Env.empty entry
    (mir.body.toCode 0 (fun _ => .finish) [])
  let before ← traceByteOperands entry.resources steps
  let (calls, returned) ← foreignEvents model accepted.calls body
  let after ← traceByteOperands returned.resources mir.exit
  let final ← Core.run returned mir.exit
  let status ← final.observations.head?
  return ⟨recordInitialWrites mir ++ before, calls, after, status⟩

theorem rustTrace_sound {input : String} {accepted : VerifiedRustSource input} {model : RustModels}
    {trace : ForeignTrace} (computed : rustTrace accepted model = some trace) :
    RustSourceExecutes accepted model trace.status ∧
    ∃ entry steps body returned final before,
      Runs {} accepted.record.mir.entry entry ∧
      Structured.Executes Functional.Env.empty entry
        (accepted.record.mir.body.toCode 0 (fun _ => .finish) []) steps body ∧
      ByteOperands entry steps before body ∧
      trace.before = recordInitialWrites accepted.record.mir ++ before ∧
      ForeignExecutes model accepted.calls body trace.calls returned ∧
      ByteOperands returned accepted.record.mir.exit trace.after final ∧
      final.observations.head? = some trace.status := by
  simp only [rustTrace, bind, Option.bind_eq_some_iff, pure] at computed
  obtain ⟨entry, entered, ⟨steps, body⟩, executed, before, projectedBefore,
    ⟨calls, returned⟩, called, after, projectedAfter, final, finished, status, observed, same⟩ := computed
  cases same
  have bodyRun := Structured.runCode_sound executed
  have callsRun := foreignEvents_sound called
  have exitRun := run_sound finished
  obtain ⟨bodyBytes, tracedBody⟩ := bodyRun.trace.byteOperands
  obtain ⟨exitBytes, tracedExit⟩ := exitRun.byteOperands
  have sameBefore := Option.some.inj (projectedBefore.symm.trans tracedBody.computes)
  have sameAfter := Option.some.inj (projectedAfter.symm.trans tracedExit.computes)
  subst bodyBytes
  subst exitBytes
  exact ⟨⟨_, _, _, _, _, run_sound entered, bodyRun, callsRun.calls, exitRun, observed⟩,
    _, _, _, _, _, _, run_sound entered, bodyRun, tracedBody, rfl, callsRun, tracedExit, observed⟩

end Aethel.NativeReference

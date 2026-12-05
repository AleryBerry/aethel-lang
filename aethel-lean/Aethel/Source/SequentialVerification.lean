import Aethel.Core.ByteHeapSimulation
import Aethel.Source.SourcePure
import Aethel.Source.SourceRustCall

namespace Aethel

inductive ReferenceSource (input : String) where
  | record (verified : SourceVerification.Verified input)
  | twoRecords (source : SourceVerification.Source)
      (parsed : SourceVerification.parseSource (SourceVerification.tokens input) = .ok source)
      (verified : SourceVerification.TwoRecordReturn.Verified source)
  | pure (verified : SourceVerification.VerifiedPure input)
  | recursive (verified : SourceVerification.RecursiveByte.Verified input)
  | collection (verified : SourceVerification.VerifiedCollection input)
  | ownership (verified : SourceOwnership.Verified input)
  | rust (verified : SourceVerification.VerifiedRustSource input)

def checkReferenceSource (input : String) (candidate : Option String) :
    Except SourceVerification.Error (ReferenceSource input) := do
  if SourceOwnership.targets input then
    match candidate with
    | none => return .ownership (← SourceOwnership.verify input)
    | some text => return .ownership (← SourceOwnership.verifyMIR input text)
  match (SourceVerification.tokens input).head? with
  | some "@external" =>
    match candidate with
    | none => return .rust (← SourceVerification.verifyRustSource input)
    | some text => return .rust (← SourceVerification.verifyRustMIR input text).accepted
  | some "@layout" =>
    match candidate with
    | none => return .collection (← SourceVerification.verifyCollection input)
    | some text => return .collection (← SourceVerification.verifyCollectionMIR input text).accepted
  | some "fn" =>
    if (SourceVerification.tokens input).contains "decreases" then
      let parsed ← SourceVerification.parsePure input
      if parsed.source.functions.any (fun definition => definition.decreases.isSome) then
        match candidate with
        | none => return .recursive (← SourceVerification.RecursiveByte.verify parsed)
        | some text => return .recursive (← SourceVerification.RecursiveByte.verifyMIR parsed text).accepted
    match candidate with
    | none => return .pure (← SourceVerification.verifyPure input)
    | some text => return .pure (← SourceVerification.verifyPureMIR input text).accepted
  | _ =>
    match parsed : SourceVerification.parseSource (SourceVerification.tokens input) with
    | .ok source =>
      if SourceVerification.TwoRecordReturn.targets source then
        return .twoRecords source parsed (← SourceVerification.TwoRecordReturn.verify source candidate)
    | .error _ => pure ()
    match candidate with
    | none => return .record (← SourceVerification.verify input)
    | some text => return .record (← SourceVerification.verifyMIR input text).accepted

def ReferenceSource.emitMIR {input : String} : ReferenceSource input → String
  | .record verified => SourceVerification.encodeMIR verified.mir
  | .twoRecords _ _ verified => SourceVerification.encodeCanonicalMIR verified.mir
  | .pure verified => SourceVerification.encodeCanonicalMIR verified.mir
  | .recursive verified => SourceVerification.encodeCanonicalMIR verified.mir
  | .collection verified => SourceVerification.encodeCanonicalMIR verified.parsed.mir
  | .ownership verified => verified.mir.compress
  | .rust verified => SourceVerification.encodeCanonicalMIR verified.mir

private def observedByte (value : Option UInt8) : Except SourceVerification.Error String :=
  match value with
  | some byte => .ok (toString byte)
  | none => .error .coreStuck

def ReferenceSource.observe {input : String} (modelText : Option String) :
    ReferenceSource input → Except SourceVerification.Error String
  | .record verified => observedByte (SourceVerification.execute verified)
  | .twoRecords _ _ verified => observedByte verified.value
  | .pure verified => return toString (← verified.run).value
  | .recursive verified => .ok (toString verified.value.val)
  | .collection verified => observedByte verified.run
  | .ownership verified => .ok (toString verified.value)
  | .rust verified => do
    let some text := modelText | throw .rustModelRequired
    let model ← (SourceVerification.decodeRustModels text).mapError .invalidRustModel
    let some byte := verified.run model | throw .rustTraceRejected
    return toString byte

/-- Foreign observations require a decoded model covering all declared calls. -/
def ReferenceSource.ModelReady {input : String} (modelText : Option String) :
    ReferenceSource input → Prop
  | .rust verified => ∃ text model, modelText = some text ∧
      SourceVerification.decodeRustModels text = .ok model ∧ verified.calls.ModelCovers model
  | _ => True

/-- A finite machine trace can finish safely from every reachable cut. -/
def ReferenceMachineRun (program : Core.Program) (final : Core.State) : Prop :=
  Core.RunsOnStorage {} program final ∧
  ∀ {first rest middle}, program = first ++ rest → Core.Runs {} first middle →
    StatefulCore.StateWellFormed middle ∧ Core.RunsOnStorage middle rest final

theorem ReferenceMachineRun.ofStorageRun {program : Core.Program} {final : Core.State}
    (ran : Core.RunsOnStorage {} program final) : ReferenceMachineRun program final := by
  refine ⟨ran, ?_⟩
  intro first rest middle cut reached
  have safe := SequentialGate.BoundaryInvariant.empty.prefix_safe
    (cut ▸ ran) reached
  exact ⟨safe.2, safe.1⟩

theorem ReferenceMachineRun.ofRun {program : Core.Program} {final : Core.State}
    (ran : Core.Runs {} program final) : ReferenceMachineRun program final :=
  .ofStorageRun ran.onStorage

theorem SourcePacked.Verified.machine_execution {input : String} (accepted : SourcePacked.Verified input) :
    ∃ (image : AutomaticLayout.Image accepted.checked.record.layout.size), ∃ body,
      ReferenceMachineRun (.alloc accepted.checked.record.owner image.toBytes ::
        body ++ [.destroy accepted.checked.record.owner]) accepted.checked.dropped ∧
      accepted.checked.final.observations.head? = some accepted.code := by
  obtain ⟨image, body, ran⟩ := accepted.checked.kernel_trace
  exact ⟨image, body, .ofStorageRun ran, accepted.agreement⟩

/-- The trace and result come from the admitted operations. Pure computations
leave the byte machine untouched. -/
def ReferenceSource.MachineExecution {input : String} (modelText : Option String)
    (accepted : ReferenceSource input) (value : String) (steps : Core.Program) (final : Core.State) : Prop :=
  match accepted with
  | .record verified =>
      Structured.Executes Functional.Env.empty {} verified.mir.code steps final ∧
        ∃ byte : UInt8, final.observations.head? = some byte ∧ value = toString byte
  | .twoRecords _ _ verified =>
      Structured.Executes Functional.Env.empty {} verified.mir.code steps final ∧
        ∃ byte : UInt8, final.observations.head? = some byte ∧ value = toString byte
  | .collection verified =>
      ∃ byte, SourceVerification.CollectionExecutes verified.parsed.mir verified.parsed.layoutValid steps final byte ∧
        value = toString byte
  | .ownership verified =>
      steps = verified.programs.flatten ++ verified.cleanupCode.flatten ∧ final = verified.finish ∧
        final.observations.head? = some verified.value ∧ value = toString verified.value
  | .pure verified =>
      steps = [] ∧ final = {} ∧ ∃ result : Int,
        CoreSemantics.Reduces {} verified.expression (.int false 8 result) ∧ value = toString result
  | .recursive verified =>
      steps = [] ∧ final = {} ∧ value = toString verified.value.val ∧
        ∃ env, SourceVerification.RecursiveByte.Evaluates
          (fun arg => MeasuredRecursion.Evaluates (SourceVerification.RecursiveByte.groupBody verified.bodies)
            (SourceVerification.RecursiveByte.groupBody verified.bodies arg)) env verified.entry verified.value
  | .rust verified =>
      ∃ text model byte, modelText = some text ∧
        SourceVerification.decodeRustModels text = .ok model ∧
        SourceVerification.RustSourceExecutes verified model byte ∧
        final.observations.head? = some byte ∧ value = toString byte

theorem ReferenceSource.machine_execution {input : String} (accepted : ReferenceSource input)
    (modelText : Option String) (ready : accepted.ModelReady modelText) :
    ∃ value steps final, accepted.observe modelText = .ok value ∧
      accepted.MachineExecution modelText value steps final ∧ ReferenceMachineRun steps final := by
  cases accepted with
  | record verified =>
      obtain ⟨steps, final, ran, _⟩ := verified.executes
      obtain ⟨_, _, byte, _, _, observed⟩ := verified.mir.main_result ran
      have result : SourceVerification.execute verified = some byte := by
        simp [SourceVerification.execute, ← verified.mir.run_agrees, ran.agrees, observed]
      exact ⟨_, _, _, by simp [observe, observedByte, result], ⟨ran, byte, observed, rfl⟩, .ofRun ran.trace⟩
  | twoRecords _ _ verified =>
      obtain ⟨_, suffix, final, _, _, _, _, ran, _, agrees, body, _⟩ := verified.byteHeap_execution
      obtain ⟨_, _, _, byte, _, _, _, _, _, _, _, result, _⟩ := body
      exact ⟨toString byte, verified.mir.entry ++ suffix, final, by simp [observe, observedByte, result],
        ⟨ran, byte, agrees.symm.trans result, rfl⟩, .ofRun ran.trace⟩
  | collection verified =>
      obtain ⟨steps, final, byte, ran, source, _, observed⟩ := verified.execute_correct
      exact ⟨_, steps, final, by simp [observe, observedByte, observed], ⟨byte, source, rfl⟩, .ofRun ran.trace⟩
  | ownership verified =>
      obtain ⟨_, chain, _⟩ := SequentialGate.ownership_source_chain verified
      have trace := (chain.sound SequentialGate.BoundaryInvariant.empty trivial).1
      exact ⟨_, _, _, rfl, ⟨rfl, rfl, verified.observed, rfl⟩,
        .ofStorageRun (by simpa [SequentialGate.FragmentBoundary.empty] using trace)⟩
  | pure verified =>
      obtain ⟨result, ran⟩ := verified.run_total
      exact ⟨_, [], {}, by rw [observe, ran]; rfl, ⟨rfl, rfl, result.value, result.ran {}, rfl⟩, .ofRun .nil⟩
  | recursive verified =>
      exact ⟨_, [], {}, rfl, ⟨rfl, rfl, rfl, _, verified.evaluates⟩, .ofRun .nil⟩
  | rust verified =>
      obtain ⟨text, model, rfl, decoded, covers⟩ := ready
      obtain ⟨byte, result, source⟩ := verified.run_total model covers
      obtain ⟨steps, final, ran, _, observed, _⟩ := source.prefix_safe
      refine ⟨_, steps, final, ?_, ⟨text, model, byte, rfl, decoded, source, observed, rfl⟩, .ofRun ran⟩
      simp only [observe, decoded, Except.mapError]
      simp [Bind.bind, Except.bind, result, Pure.pure, Except.pure]

theorem ReferenceSource.observe_total {input : String} (accepted : ReferenceSource input)
    (modelText : Option String) (ready : accepted.ModelReady modelText) :
    ∃ value, accepted.observe modelText = .ok value := by
  obtain ⟨value, _, _, observed, _⟩ := accepted.machine_execution modelText ready
  exact ⟨value, observed⟩

theorem checkReferenceSource_execution {input : String} {candidate modelText : Option String}
    {accepted : ReferenceSource input} (_admitted : checkReferenceSource input candidate = .ok accepted)
    (ready : accepted.ModelReady modelText) :
    ∃ value steps final, accepted.observe modelText = .ok value ∧
      accepted.MachineExecution modelText value steps final ∧ ReferenceMachineRun steps final :=
  accepted.machine_execution modelText ready

namespace MixedSource

open SourceVerification SourceVerification.TwoRecordReturn

/-- A single source file supplies a byte producer and a packed main. The
initializer call is the only bridge between the two lexical scopes. -/
structure Split (input : String) where
  declarations : List String
  producerName : String
  producerBody : List String
  initializerStart : List String
  initializerEnd : List String
  producer : String
  template : String
  sourceTokens : tokensWithDecimals input =
    declarations ++ ["fn", producerName] ++ producerBody ++
      initializerStart ++ [producerName, "(", ")"] ++ initializerEnd
  producerTokens : tokens producer = declarations ++ ["fn", "main"] ++ producerBody
  templateTokens : tokensWithDecimals template = initializerStart ++ ["@incoming"] ++ initializerEnd

private def split (input : String) : Except Error (Split input) := do
  let all := tokensWithDecimals input
  if all.contains "@incoming" then throw (.syntax "mixed source uses a function call")
  let functions := (List.range all.length).filter fun index => all[index]? == some "fn"
  let some main := functions.getLast? | throw (.syntax "mixed source main")
  let some producerStart := (functions.take (functions.length - 1)).getLast?
    | throw (.syntax "mixed source producer")
  let some producerName := all[producerStart + 1]? | throw (.syntax "mixed source producer name")
  if all[main + 1]? != some "main" || producerName == "main" then
    throw (.syntax "mixed source entry names")
  let declarations := all.take producerStart
  let afterName := all.drop (producerStart + 2)
  let some packedStart := afterName.findIdx? (· == "type")
    | throw (.syntax "mixed source packed declaration")
  let producerBody := afterName.take packedStart
  let packed := afterName.drop packedStart
  let call := [producerName, "(", ")"]
  let calls := (List.range packed.length).filter fun index => ((packed.drop index).take 3) == call
  let [callStart] := calls | throw (.syntax "mixed source needs one producer call")
  let initializerStart := packed.take callStart
  let initializerEnd := packed.drop (callStart + 3)
  if initializerStart.getLast? != some ":" ||
      !(initializerEnd.head? == some "," || initializerEnd.head? == some "}") then
    throw (.syntax "mixed source producer call must initialize a packed field")
  let producer := String.intercalate " " (declarations ++ ["fn", "main"] ++ producerBody)
  let template := String.intercalate " " (initializerStart ++ ["@incoming"] ++ initializerEnd)
  if sourceTokens : tokensWithDecimals input =
      declarations ++ ["fn", producerName] ++ producerBody ++ initializerStart ++ call ++ initializerEnd then
    if producerTokens : tokens producer = declarations ++ ["fn", "main"] ++ producerBody then
      if templateTokens : tokensWithDecimals template = initializerStart ++ ["@incoming"] ++ initializerEnd then
        return ⟨declarations, producerName, producerBody, initializerStart, initializerEnd,
          producer, template, sourceTokens, producerTokens, templateTokens⟩
      else throw (.syntax "mixed source packed token boundary")
    else throw (.syntax "mixed source producer token boundary")
  else throw (.syntax "mixed source call token boundary")

structure Verified (input : String) where
  split : Split input
  source : Source
  parsed : parseSource (tokens split.producer) = .ok source
  producer : TwoRecordReturn.Verified source
  entry : LiveSourceEntry producer
  readState : Core.State
  read : Core.Step entry.before (.read producer.mir.result) readState
  instantiated : PackedTemplate split.template entry.value
  packed : SourcePacked.Verified instantiated.input
  replay : PackedReplay readState packed
  freshBinding : packed.source.root ∉ producer.mir.entryBindings.names
  final : Core.State
  cleanup : Core.Runs replay.finished producer.mir.cleanup.tail final
  closed : final.allocations = []

def verify (input : String) : Except Error (Verified input) := do
  let pieces ← split input
  match parsed : parseSource (tokens pieces.producer) with
  | .error error => throw error
  | .ok source =>
    let producer ← TwoRecordReturn.verify source none
    let entry ← checkLiveSourceEntry producer
    match read : Core.execute entry.before (.read producer.mir.result) with
    | none => throw .resourceConflict
    | some readState =>
      let instantiated ← instantiatePackedTemplate pieces.template entry.value
      let packed ← SourcePacked.verify instantiated.input
      let replay ← replayPackedFrom readState packed (readState.issued.max?.getD 0 + 1)
      if freshBinding : packed.source.root ∉ producer.mir.entryBindings.names then
        match cleanup : Core.run replay.finished producer.mir.cleanup.tail with
        | none => throw .resourceConflict
        | some final =>
          if closed : final.allocations = [] then
            return ⟨pieces, source, parsed, producer, entry, readState, Core.execute_sound read,
              instantiated, packed, replay, freshBinding, final, Core.run_sound cleanup, closed⟩
          else throw .resourceConflict
      else throw .resourceConflict

/-- The packed continuation keeps the initializer marker symbolic. Layout and
physical operations are reconstructed and checked after the handoff value is known. -/
def Verified.certificate {input : String} (accepted : Verified input) : Lean.Json :=
  Lean.Json.mkObj [
    ("version", Lean.toJson (1 : Nat)),
    ("producer", Lean.toJson accepted.producer.mir),
    ("packed", Lean.Json.mkObj [
      ("initializerPrefix", Lean.toJson accepted.split.initializerStart),
      ("initializerSuffix", Lean.toJson (accepted.split.initializerEnd.takeWhile (· != ";"))),
      ("operations", Lean.toJson accepted.packed.source.body),
      ("result", Lean.toJson accepted.packed.source.result)])]

structure Matched (input candidate : String) where
  accepted : Verified input
  corresponds : (Lean.Json.parse candidate).map Lean.Json.compress =
    .ok accepted.certificate.compress

def verifyMIR (input candidate : String) : Except Error (Matched input candidate) := do
  let accepted ← verify input
  match parsed : Lean.Json.parse candidate with
  | .error _ => throw .invalidSourceMIR
  | .ok artifact =>
    if same : artifact.compress = accepted.certificate.compress then
      return ⟨accepted, by
        rw [parsed]
        exact congrArg Except.ok same⟩
    else throw .sourceMIRMismatch

/-- Physical byte operands are reconstructed using the actual checked handoff
state, including the producer's still-live allocations. -/
def Verified.packedOperands {input : String} (accepted : Verified input) :
    Option (List Core.ByteAccess) := do
  let body ← PackedMIR.kernelProgramFrom {memory := accepted.replay.initial} accepted.packed.mir.operations
  Core.traceByteOperands accepted.replay.initial.heap.resources body

theorem Verified.packedOperands_correct {input : String} (accepted : Verified input) :
    ∃ body accesses final,
      PackedMIR.kernelProgramFrom {memory := accepted.replay.initial} accepted.packed.mir.operations = some body ∧
      accepted.packedOperands = some accesses ∧
      Core.ByteOperands accepted.replay.initial.heap body accesses final := by
  obtain ⟨body, computed, _, ran, _⟩ := accepted.replay.runs.kernel_trace
  obtain ⟨accesses, operands⟩ := ran.byteOperands
  refine ⟨body, accesses, _, computed, ?_, operands⟩
  simp [packedOperands, computed, bind, operands.computes]

def packedNativePlan (owner alignment : Nat) (initial final : List UInt8)
    (accesses : List Core.ByteAccess) (result : Int)
    (handoff : Option (Lean.Json × UInt8) := none) : Lean.Json :=
  let operations := accesses.map fun access =>
    match access with
    | .read location => Lean.Json.mkObj [("owner", Lean.toJson location.allocation),
        ("read", Lean.toJson location.offset)]
    | .write location value => Lean.Json.mkObj [("owner", Lean.toJson location.allocation),
        ("write", Lean.toJson (location.offset, value.toNat))]
  Lean.Json.mkObj [
    ("version", Lean.toJson (1 : Nat)),
    ("producer", (handoff.map Prod.fst).getD Lean.Json.null),
    ("incoming", Lean.toJson (handoff.map fun entry => entry.2.toNat)),
    ("owner", Lean.toJson owner),
    ("alignment", Lean.toJson alignment),
    ("initial", Lean.toJson (initial.map UInt8.toNat)),
    ("operations", Lean.toJson operations),
    ("final", Lean.toJson (final.map UInt8.toNat)),
    ("status", Lean.toJson ((result % 256).toNat))]

/-- The native plan specializes packed initialization to the proved handoff
byte. Its consumer must check that byte before executing the packed code. -/
def Matched.nativePlan {input candidate : String} (matched : Matched input candidate) :
    Except SourceVerification.Error Lean.Json := do
  let accepted := matched.accepted
  let owner := accepted.replay.record.owner
  let some initial := accepted.replay.initial.heap.allocation owner | throw .coreStuck
  let some final := accepted.replay.final.memory.heap.allocation owner | throw .coreStuck
  let some accesses := accepted.packedOperands | throw .coreStuck
  let some result := accepted.packed.result | throw .coreStuck
  return packedNativePlan owner accepted.packed.mir.layout.alignment initial.bytes final.bytes accesses result
    (some (Lean.toJson accepted.producer.mir, accepted.entry.value))

def nativePackedPlan {input candidate : String} (matched : SourcePacked.Matched input candidate) :
    Except SourceVerification.Error Lean.Json := do
  let accepted := matched.accepted
  let owner := accepted.checked.record.owner
  let some initial := accepted.checked.initial.heap.allocation owner | throw .coreStuck
  let some final := accepted.checked.final.memory.heap.allocation owner | throw .coreStuck
  let some accesses := accepted.checked.kernelOperands | throw .coreStuck
  let some result := accepted.result | throw .coreStuck
  return packedNativePlan owner accepted.mir.layout.alignment initial.bytes final.bytes accesses result

private theorem readState_eq {before after : Core.State} {id : Core.HandleId}
    {handle : Core.Handle} {value : UInt8} (step : Core.Step before (.read id) after)
    (found : before.handle id = some handle) (loaded : before.byte handle.location = some value) :
    after = before.observe value := by
  cases step with
  | read actualFound actualLoaded _ =>
    rw [found] at actualFound
    cases actualFound
    rw [loaded] at actualLoaded
    cases actualLoaded
    rfl

private theorem replayFreshOwner {start : Core.State} {input : String}
    {packed : SourcePacked.Verified input} (replay : PackedReplay start packed) :
    replay.record.owner ∉ start.issued := by
  obtain ⟨_, step⟩ := AutomaticLayout.PackedRecord.allocate_kernel replay.allocated
  intro issued
  have executed := Core.execute_complete step
  rw [Core.issued_owner_cannot_reallocate issued] at executed
  cases executed

/-- The actual replay preserves the declaration-path image at every packed operation cut. -/
theorem Verified.packed_prefix {input : String} (accepted : Verified input)
    {start rest : List PackedMIR.Op} (cut : accepted.packed.mir.operations = start ++ rest) :
    ∃ state : PackedMIR.Execution accepted.replay.record,
      ∃ image : AutomaticLayout.Image accepted.replay.record.layout.size,
        PackedMIR.Runs { memory := accepted.replay.initial } start state ∧
        PackedMIR.Runs state rest accepted.replay.final ∧
        image.InAllocation accepted.replay.record.owner state.memory.heap ∧
        ∀ path ty, accepted.packed.mir.schema.typeAt path = some ty → ∃ code,
          start.foldl (PackedMIR.Op.updateCode path) (accepted.packed.mir.initialValue path) = some code ∧
          accepted.replay.record.readImage image path = some code ∧ ty.Represents code := by
  have ran := accepted.replay.runs
  rw [cut] at ran
  obtain ⟨state, image, earlier, later, represented, typed⟩ :=
    ran.prefix_codes accepted.replay.allocated
  exact ⟨state, image, earlier, later, represented, fun path ty declared => by
    obtain ⟨code, expected, actual, _, valid⟩ := typed path ty declared
    exact ⟨code, expected, actual, valid⟩⟩

/-- A successful mixed check runs the caller and packed code in the same
machine, with the caller still represented when packed storage is allocated. -/
theorem Verified.byteHeap_execution {input : String} (accepted : Verified input) :
    accepted.producer.value = some accepted.entry.value ∧
    tokensWithDecimals accepted.instantiated.input =
      (tokensWithDecimals accepted.split.template).map
        (fun token => if token = "@incoming" then toString accepted.entry.value else token) ∧
    accepted.readState.observations.head? = some accepted.entry.value ∧
    SequentialGate.BoundaryInvariant
      { SequentialGate.FragmentBoundary.empty with
        bindings := accepted.producer.mir.entryBindings
        state := accepted.readState } ∧
    SequentialGate.BoundaryInvariant
      { SequentialGate.FragmentBoundary.empty with
        bindings := (accepted.packed.source.root, .allocation accepted.replay.record.owner) ::
          accepted.producer.mir.entryBindings
        state := accepted.replay.initial.heap } ∧
    (∀ {index offset recordName fieldName fields initialValue},
      accepted.producer.mir.records[index]? = some (recordName, fields) →
      fields[offset]? = some (fieldName, initialValue) →
      ∃ currentValue : UInt8, Representation.HeapRepresents accepted.replay.initial.heap index offset
        (.int false 8 (Int.ofNat currentValue.toNat)) CoreAST.CoreType.byte) ∧
    (∃ image, image.InAllocation accepted.replay.record.owner accepted.replay.initial.heap ∧
      ∀ path fieldType, accepted.packed.mir.schema.typeAt path = some fieldType →
        ∃ value, accepted.packed.mir.initialValue path = some value ∧
          accepted.replay.record.readImage image path = some value) ∧
    accepted.replay.final.observations.head? = some accepted.packed.code ∧
    SequentialGate.BoundaryInvariant { SequentialGate.FragmentBoundary.empty with state := accepted.final } ∧
    ∃ (allocatedImage : AutomaticLayout.Image accepted.replay.record.layout.size) (body : Core.Program),
      ReferenceMachineRun
        ((accepted.entry.program ++ [.read accepted.producer.mir.result,
          .alloc accepted.replay.record.owner allocatedImage.toBytes]) ++
          body ++ (.destroy accepted.replay.record.owner :: accepted.producer.mir.cleanup.tail))
        accepted.final := by
  obtain ⟨before, value, represented⟩ := accepted.entry.source_agreement
  have observed := readState_eq accepted.read accepted.entry.resultHandle accepted.entry.resultByte
  have readBoundary : SequentialGate.BoundaryInvariant
      { SequentialGate.FragmentBoundary.empty with
        bindings := accepted.producer.mir.entryBindings
        state := accepted.readState } := by
    rw [observed]
    exact ⟨⟨before.1.names, before.1.unique, before.1.covers, before.1.issued⟩,
      before.2.1, before.2.2.1, before.2.2.2.1, before.2.2.2.2.1, before.2.2.2.2.2⟩
  obtain ⟨image, allocated⟩ := AutomaticLayout.PackedRecord.allocate_kernel accepted.replay.allocated
  have packedBoundary := readBoundary.allocate accepted.freshBinding allocated
  obtain ⟨body, _, bodyRun⟩ := accepted.replay.runs.kernel_trace
  have started := accepted.entry.execution.append (.cons accepted.read (.cons allocated .nil))
  have stopped := (Core.Runs.cons accepted.replay.cleanup accepted.cleanup).onStorage
  have trace := (started.onStorage.append bodyRun).append stopped
  have safe := trace.safe
  have closed : SequentialGate.BoundaryInvariant
      { SequentialGate.FragmentBoundary.empty with state := accepted.final } := by
    refine ⟨⟨BindingOwnership.empty_valid.names, BindingOwnership.empty_valid.unique, ?_, safe.1⟩,
      ?_, SequentialGate.BoundaryInvariant.empty.2.2.1, SequentialGate.BoundaryInvariant.empty.2.2.2.1,
      safe.2.1, safe.2.2⟩
    · intro key
      simp [BindingOwnership.Bindings.keys, SequentialGate.FragmentBoundary.empty,
        Core.State.allocation, accepted.closed]
    · simp [SequentialGate.FragmentBoundary.empty, SequentialGate.ViewAncestry.Valid]
  refine ⟨value, accepted.instantiated.substituted, by simp [observed, Core.State.observe],
    readBoundary, packedBoundary, ?_, AutomaticLayout.PackedRecord.allocate_on_image accepted.replay.allocated,
    accepted.replay.agrees, closed, image, body, .ofStorageRun trace⟩
  intro index offset recordName fieldName fields initialValue record field
  obtain ⟨currentValue, representation⟩ := represented record field
  have liveKey : index ∈ accepted.producer.mir.entryBindings.keys := by
    obtain ⟨_, _, loaded⟩ := Representation.rep_read_byte_simulation accepted.entry.before index offset _ representation
    have present : (accepted.entry.before.allocation index).isSome := by
      cases allocation : accepted.entry.before.allocation index <;>
        simp_all [Core.State.byte]
    exact (before.1.covers index).mpr present
  have different : index ≠ accepted.replay.record.owner := by
    intro same
    have present := (readBoundary.1.covers index).mp liveKey
    obtain ⟨cell, found⟩ := Option.isSome_iff_exists.mp present
    change accepted.readState.allocations.find? (fun cell => cell.owner == index) = some cell at found
    have member := List.mem_of_find?_eq_some found
    have keyMatches : (cell.owner == index) = true := List.find?_some (p := fun (cell : Core.Allocation) => cell.owner == index) found
    have key := beq_iff_eq.mp keyMatches
    exact replayFreshOwner accepted.replay (by
      rw [← same, ← key]
      exact readBoundary.1.issued.2 cell.owner (List.mem_map_of_mem member))
  have atRead : Representation.HeapRepresents accepted.readState index offset
      (.int false 8 (Int.ofNat currentValue.toNat)) CoreAST.CoreType.byte := by
    rw [observed]
    exact representation
  exact ⟨currentValue, (livePackedHandoff different atRead accepted.replay.allocated).1⟩

end MixedSource

namespace SequentialGate

/-- Sequential gate: admission of any sequential reference source finishes in
the byte machine, agrees with its source semantics, and keeps every reachable
cut safe with a safe completion. Foreign execution stays conditional on the
supplied Rust model contract. -/
theorem sequential_source_execution {input : String} {candidate modelText : Option String}
    {accepted : ReferenceSource input} (_admitted : checkReferenceSource input candidate = .ok accepted)
    (ready : accepted.ModelReady modelText) :
    ∃ value steps final, accepted.observe modelText = .ok value ∧
      accepted.MachineExecution modelText value steps final ∧ ReferenceMachineRun steps final :=
  accepted.machine_execution modelText ready

/-- The mixed record-return/packed composition runs as one finite byte-machine
trace whose cuts are all safe and completable. The full handoff statement,
including boundary invariants and initialized representations, is
`MixedSource.Verified.byteHeap_execution`. -/
theorem mixed_source_execution {input : String} (accepted : MixedSource.Verified input) :
    ∃ (image : AutomaticLayout.Image accepted.replay.record.layout.size) (body : Core.Program),
      ReferenceMachineRun
        ((accepted.entry.program ++ [.read accepted.producer.mir.result,
          .alloc accepted.replay.record.owner image.toBytes]) ++
          body ++ (.destroy accepted.replay.record.owner :: accepted.producer.mir.cleanup.tail))
        accepted.final := by
  obtain ⟨_, _, _, _, _, _, _, _, _, image, body, run⟩ := accepted.byteHeap_execution
  exact ⟨image, body, run⟩

theorem mixed_source_mir_execution {input candidate : String}
    (matched : MixedSource.Matched input candidate) :
    (Lean.Json.parse candidate).map Lean.Json.compress = .ok matched.accepted.certificate.compress ∧
    ∃ (image : AutomaticLayout.Image matched.accepted.replay.record.layout.size) (body : Core.Program),
      ReferenceMachineRun
        ((matched.accepted.entry.program ++ [.read matched.accepted.producer.mir.result,
          .alloc matched.accepted.replay.record.owner image.toBytes]) ++
          body ++ (.destroy matched.accepted.replay.record.owner :: matched.accepted.producer.mir.cleanup.tail))
        matched.accepted.final :=
  ⟨matched.corresponds, mixed_source_execution matched.accepted⟩

end SequentialGate
end Aethel

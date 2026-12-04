import Aethel.Source.SourceLoops
import Aethel.Source.SourcePacked
import Aethel.Core.StatefulCore
import Aethel.Core.SequentialGate

namespace Aethel.StatefulCore

open Core CoreAST Representation

/-- Writing through a live scoped view updates its represented byte while
preserving representations rooted in other allocations. -/
theorem stateful_writeView_heap_simulation {s s' : State} {id : ViewId}
    {view : View} {b : UInt8} {oldExpr : CoreExpr}
    (found : s.view id = some view)
    (step : StatefulStep s (.writeView id (.byte b)) s' .unit)
    (old : HeapRepresents s view.location.allocation view.location.offset oldExpr CoreType.byte) :
    HeapRepresents s' view.location.allocation view.location.offset
      (.int false 8 (Int.ofNat b.toNat)) CoreType.byte ∧
    ∀ other off e ty, other ≠ view.location.allocation →
      HeapRepresents s other off e ty → HeapRepresents s' other off e ty := by
  cases step with
  | writeView_exec _ _ machineStep =>
    cases machineStep with
    | writeView actual _ _ _ =>
      have viewEq := Option.some.inj (actual.symm.trans found)
      rw [viewEq]
      exact ⟨rep_write_byte_simulation s view.location.allocation view.location.offset oldExpr b old,
        fun other off e ty distinct rep =>
          rep_write_preserves_other s view.location b other off e ty distinct rep⟩

theorem StatefulSteps.preserves_typing {s s' : State} {e e' : SExpr} {ty : SType}
    (steps : StatefulSteps s e s' e') (typed : SWellTyped [] e ty) :
    SWellTyped [] e' ty := by
  induction steps with
  | refl => exact typed
  | step step _ ih => exact ih (step.preservation typed)

/-- A stateful reduction sequence preserves typing and the machine projection
of the initial fragment boundary. -/
theorem StatefulSteps.preserves_boundary_machine {boundary : SequentialGate.FragmentBoundary}
    {s : State} {e e' : SExpr} {ty : SType}
    (steps : StatefulSteps boundary.state e s e')
    (valid : SequentialGate.BoundaryInvariant boundary) (typed : SWellTyped [] e ty) :
    StateWellFormed s ∧ SWellTyped [] e' ty :=
  ⟨steps.preserves_state_wf valid.machine_invariant, steps.preserves_typing typed⟩

theorem StatefulStep.kernel {s next : State} {e e' : SExpr}
    (step : StatefulStep s e next e') : ∃ program, Core.Runs s program next := by
  induction step with
  | pair_left _ ih | pair_right _ _ ih | fst_eval _ ih | snd_eval _ ih
  | let_eval _ _ ih | app_fn _ ih | app_arg _ _ ih
  | writeHandle_eval _ _ ih | activeView_eval _ _ ih | writeView_eval _ _ ih => exact ih
  | fst_val | snd_val | let_subst | app_beta => exact ⟨[], .nil⟩
  | alloc_exec _ _ _ _ _ alloc alias => exact ⟨_, .cons alloc (.cons alias .nil)⟩
  | readHandle_exec _ _ _ machine | writeHandle_exec _ _ machine
  | withView_reserve _ _ _ _ machine | activeView_release _ _ machine
  | readView_exec _ _ _ machine | writeView_exec _ _ machine | destroy_exec _ machine =>
    exact ⟨_, .cons machine .nil⟩

theorem StatefulSteps.kernel {s final : State} {e e' : SExpr}
    (steps : StatefulSteps s e final e') : ∃ program, Core.Runs s program final := by
  induction steps with
  | refl => exact ⟨[], .nil⟩
  | step step _ ih =>
    obtain ⟨first, begun⟩ := step.kernel
    obtain ⟨rest, finished⟩ := ih
    exact ⟨first ++ rest, begun.append finished⟩

/-- A byte-level logical trace records writes through either kind of
authority. Its endpoints retain the current logical value. -/
inductive ByteWrites (location : ByteLocation) : State → CoreExpr → State → CoreExpr → Prop where
  | done : ByteWrites location state value state value
  | handle {id : HandleId} : state.handle id = some handle → handle.location = location →
      StatefulStep state (.writeHandle id (.byte byte)) next .unit →
      ByteWrites location next (.int false 8 (Int.ofNat byte.toNat)) final result →
      ByteWrites location state value final result
  | view {id : ViewId} : state.view id = some view → view.location = location →
      StatefulStep state (.writeView id (.byte byte)) next .unit →
      ByteWrites location next (.int false 8 (Int.ofNat byte.toNat)) final result →
      ByteWrites location state value final result

theorem ByteWrites.simulates {location : ByteLocation} {state final : State} {value result : CoreExpr}
    (writes : ByteWrites location state value final result)
    (represented : HeapRepresents state location.allocation location.offset value CoreType.byte)
    (valid : StateWellFormed state) :
    HeapRepresents final location.allocation location.offset result CoreType.byte ∧
      StateWellFormed final := by
  induction writes with
  | done => exact ⟨represented, valid⟩
  | handle found same step _ ih =>
    rw [← same] at represented
    exact ih (by simpa only [same] using (stateful_writeHandle_heap_simulation found step represented).1)
      (step.preserves_state_wf valid)
  | view found same step _ ih =>
    rw [← same] at represented
    exact ih (by simpa only [same] using (stateful_writeView_heap_simulation found step represented).1)
      (step.preserves_state_wf valid)

theorem ByteWrites.resources_eq {location state value final result}
    (writes : ByteWrites location state value final result) :
    final.resources = state.resources := by
  induction writes with
  | done => rfl
  | handle _ _ step _ ih =>
    cases step with
    | writeHandle_exec _ _ machine =>
      cases machine
      simpa using ih
  | view _ _ step _ ih =>
    cases step with
    | writeView_exec _ _ machine =>
      cases machine
      simpa using ih

theorem ByteWrites.views_eq {location state value final result}
    (writes : ByteWrites location state value final result) :
    final.views = state.views := by
  exact congrArg ResourceState.views writes.resources_eq

private theorem boundary_of_resources {entry : SequentialGate.FragmentBoundary} {final : State}
    (valid : SequentialGate.BoundaryInvariant entry)
    (resources : final.resources = entry.state.resources) (machine : StateWellFormed final) :
    SequentialGate.BoundaryInvariant { entry with state := final } := by
  obtain ⟨owners, live, compatible⟩ := machine
  obtain ⟨bindings, ancestry, facts, generations, _, _⟩ := valid
  refine ⟨⟨bindings.names, bindings.unique, ?_, owners⟩, ?_, facts, generations, live, compatible⟩
  · intro key
    have extent := congrArg (fun resources => (resources.extent key).isSome) resources
    simp only [State.resources_extent, Option.isSome_map] at extent
    exact extent.symm ▸ bindings.covers key
  · have views : final.views = entry.state.views := congrArg ResourceState.views resources
    simpa only [SequentialGate.ViewAncestry.Valid, State.view, views] using ancestry

theorem ByteWrites.simulates_boundary {location final value result}
    {entry : SequentialGate.FragmentBoundary}
    (writes : ByteWrites location entry.state value final result)
    (represented : HeapRepresents entry.state location.allocation location.offset value CoreType.byte)
    (valid : SequentialGate.BoundaryInvariant entry) :
    HeapRepresents final location.allocation location.offset result CoreType.byte ∧
      SequentialGate.BoundaryInvariant { entry with state := final } := by
  obtain ⟨refines, machine⟩ := writes.simulates represented valid.machine_invariant
  exact ⟨refines, boundary_of_resources valid writes.resources_eq machine⟩

open AutomaticLayout in
/-- A scoped packed write updates the independent typed image and the source
generation while preserving the other boundary metadata. -/
theorem packedWrite_simulates_boundary {record : PackedRecord abi schema}
    {entry : SequentialGate.FragmentBoundary} {memory next : record.Memory}
    {before : Image record.layout.size} {id code : Nat} {path : List Nat}
    (heap : memory.heap = entry.state) (valid : SequentialGate.BoundaryInvariant entry)
    (represented : before.InAllocation record.owner memory.heap)
    (wrote : memory.writeInScope id path code = some next) :
    ∃ after, record.writeImage before path code = some after ∧
      after.InAllocation record.owner next.heap ∧
      SequentialGate.BoundaryInvariant
        { entry with state := next.heap, generations := entry.generations.bump path } := by
  obtain ⟨after, imageWrite, imageRep⟩ := memory.writeInScope_on_image represented wrote
  obtain ⟨_, _, machineRun⟩ := memory.writeInScope_kernel wrote
  obtain ⟨owners, live, compatible⟩ := valid.machine_invariant
  rw [← heap] at owners live compatible
  have resources : next.heap.resources = entry.state.resources :=
    (congrArg Prod.snd (congrArg Prod.snd (memory.writeInScope_preserves_authority wrote))).trans
      (congrArg State.resources heap)
  have nextValid := boundary_of_resources valid resources
    ⟨machineRun.owners_valid owners, machineRun.references_live owners live,
      machineRun.views_compatible compatible⟩
  exact ⟨after, imageWrite, imageRep, nextValid.bump_generation path⟩

theorem ByteWrites.frames_other {location state value final result}
    (writes : ByteWrites location state value final result)
    {owner offset expr ty} (disjoint : owner ≠ location.allocation)
    (represented : HeapRepresents state owner offset expr ty) :
    HeapRepresents final owner offset expr ty := by
  induction writes with
  | done => exact represented
  | handle expected same step _ ih =>
    cases step with
    | writeHandle_exec _ _ machine =>
      cases machine with
      | write found _ _ _ =>
        exact ih (rep_write_preserves_other _ _ _ _ _ _ _
          (by
            have equal := Option.some.inj (found.symm.trans expected)
            simpa [equal, same] using disjoint) represented)
  | view expected same step _ ih =>
    cases step with
    | writeView_exec _ _ machine =>
      cases machine with
      | writeView found _ _ _ =>
        have equal := Option.some.inj (found.symm.trans expected)
        exact ih (rep_write_preserves_other _ _ _ _ _ _ _
          (by simpa [equal, same] using disjoint) represented)

end Aethel.StatefulCore

namespace Aethel.PackedControl

open Core AutomaticLayout SequentialGate

/-- Control nodes read their guard through the active packed view. -/
inductive Command where
  | write (path : List Nat) (code : Nat)
  | branch (path : List Nat) (test : Nat → Bool) (yes no : List Command)
  | loop (path : List Nat) (test : Nat → Bool) (body : List Command)

inductive Step (record : PackedRecord abi schema) (scope : Nat) :
    List Command → record.Memory → List Command → record.Memory → Prop where
  | write : memory.writeInScope scope path code = some next →
      Step record scope (.write path code :: rest) memory rest next
  | branch : memory.readInScope scope path = some code →
      Step record scope (.branch path test yes no :: rest) memory
        ((if test code then yes else no) ++ rest) memory
  | loop : memory.readInScope scope path = some code →
      Step record scope (.loop path test body :: rest) memory
        (if test code then body ++ (.loop path test body :: rest) else rest) memory

def advance {record : PackedRecord abi schema} (scope : Nat)
    (commands : List Command) (memory : record.Memory) :
    Option (List Command × record.Memory) :=
  match commands with
  | [] => none
  | .write path code :: rest => do
    let next ← memory.writeInScope scope path code
    return (rest, next)
  | .branch path test yes no :: rest => do
    let code ← memory.readInScope scope path
    return ((if test code then yes else no) ++ rest, memory)
  | .loop path test body :: rest => do
    let code ← memory.readInScope scope path
    return (if test code then body ++ (.loop path test body :: rest) else rest, memory)

theorem advance_sound {record : PackedRecord abi schema} {scope : Nat}
    {commands remaining memory next}
    (ran : advance (record := record) scope commands memory = some (remaining, next)) :
    Step record scope commands memory remaining next := by
  cases commands with
  | nil => simp [advance] at ran
  | cons command rest =>
    cases command with
    | write path code =>
      obtain ⟨_, wrote, equal⟩ := Option.bind_eq_some_iff.mp ran
      cases equal
      exact .write wrote
    | branch path test yes no =>
      obtain ⟨_, read, equal⟩ := Option.bind_eq_some_iff.mp ran
      cases equal
      exact .branch read
    | loop path test body =>
      obtain ⟨_, read, equal⟩ := Option.bind_eq_some_iff.mp ran
      cases equal
      exact .loop read

/-- Logical control steps operate on the declaration-path image. -/
inductive ImageStep (record : PackedRecord abi schema) :
    List Command → Image record.layout.size → List Command → Image record.layout.size → Prop where
  | write : record.writeImage image path code = some after →
      ImageStep record (.write path code :: rest) image rest after
  | branch : record.readImage image path = some code →
      ImageStep record (.branch path test yes no :: rest) image
        ((if test code then yes else no) ++ rest) image
  | loop : record.readImage image path = some code →
      ImageStep record (.loop path test body :: rest) image
        (if test code then body ++ (.loop path test body :: rest) else rest) image

theorem Step.simulates {record : PackedRecord abi schema} {scope : Nat}
    {commands remaining memory next} {before : Image record.layout.size}
    {boundary : FragmentBoundary}
    (step : Step record scope commands memory remaining next)
    (heap : memory.heap = boundary.state)
    (valid : BoundaryInvariant boundary)
    (represented : before.InAllocation record.owner memory.heap) :
    ∃ after exitBoundary, ImageStep record commands before remaining after ∧
      after.InAllocation record.owner next.heap ∧
      next.heap = exitBoundary.state ∧ BoundaryInvariant exitBoundary := by
  cases step with
  | write wrote =>
    obtain ⟨after, updated, rep, safe⟩ :=
      StatefulCore.packedWrite_simulates_boundary heap valid represented wrote
    exact ⟨after, _, .write updated, rep, rfl, safe⟩
  | branch read =>
    exact ⟨before, boundary, .branch (memory.readInScope_on_image represented read),
      represented, heap, valid⟩
  | loop read =>
    exact ⟨before, boundary, .loop (memory.readInScope_on_image represented read),
      represented, heap, valid⟩

inductive Steps (record : PackedRecord abi schema) (scope : Nat) :
    List Command → record.Memory → List Command → record.Memory → Prop where
  | refl : Steps record scope commands memory commands memory
  | next : Step record scope commands memory pending middle →
      Steps record scope pending middle remaining final →
      Steps record scope commands memory remaining final

inductive ImageSteps (record : PackedRecord abi schema) :
    List Command → Image record.layout.size → List Command → Image record.layout.size → Prop where
  | refl : ImageSteps record commands image commands image
  | next : ImageStep record commands image pending middle →
      ImageSteps record pending middle remaining final →
      ImageSteps record commands image remaining final

/-- Each declared leaf has a valid code in the logical image. -/
def ImageTyped (record : PackedRecord abi schema) (image : Image record.layout.size) : Prop :=
  ∀ path ty, schema.typeAt path = some ty →
    ∃ code, record.readImage image path = some code ∧ ty.Represents code

/-- Checked initialization establishes the typed image at scope entry.
Opening the view changes authority but preserves the initialized bytes. -/
theorem allocatedScope_typed {record : PackedRecord abi schema}
    {state : State} {values : List Nat → Option Nat} {initial opened : record.Memory}
    {path : List Nat} {mode : AccessMode} {scope : Nat}
    (allocated : record.allocate state values = some initial)
    (acquired : initial.openScope path mode = some (scope, opened)) :
    ∃ image, image.InAllocation record.owner opened.heap ∧ ImageTyped record image ∧
      ∀ key ty, schema.typeAt key = some ty → record.readImage image key = values key := by
  obtain ⟨image, represented, initialized⟩ := record.allocate_on_image allocated
  refine ⟨image, represented.of_allocations (initial.openScope_allocations acquired), ?_, ?_⟩
  · intro key ty declared
    obtain ⟨value, _, loaded⟩ := initialized key ty declared
    exact ⟨value, loaded, (record.readImage_typed declared loaded).2⟩
  · intro key ty declared
    obtain ⟨_, supplied, loaded⟩ := initialized key ty declared
    exact loaded.trans supplied.symm

theorem ImageStep.preserves_typing {record : PackedRecord abi schema}
    {commands remaining before after} (step : ImageStep record commands before remaining after)
    (typed : ImageTyped record before) : ImageTyped record after := by
  cases step with
  | branch | loop => exact typed
  | write written =>
    rename_i path code
    intro other ty declared
    by_cases same : path = other
    · subst other
      have read := record.readImage_after_write written
      exact ⟨code, read, (record.readImage_typed declared read).2⟩
    · obtain ⟨old, read, valid⟩ := typed other ty declared
      exact ⟨old, (record.writeImage_frame written same).trans read, valid⟩

theorem ImageSteps.preserves_typing {record : PackedRecord abi schema}
    {commands remaining before after} (steps : ImageSteps record commands before remaining after)
    (typed : ImageTyped record before) : ImageTyped record after := by
  induction steps with
  | refl => exact typed
  | next step _ ih => exact ih (step.preserves_typing typed)

theorem Steps.simulates {record : PackedRecord abi schema} {scope : Nat}
    {commands remaining memory final} {before : Image record.layout.size}
    {boundary : FragmentBoundary}
    (steps : Steps record scope commands memory remaining final)
    (heap : memory.heap = boundary.state)
    (valid : BoundaryInvariant boundary)
    (represented : before.InAllocation record.owner memory.heap) :
    ∃ after exitBoundary, ImageSteps record commands before remaining after ∧
      after.InAllocation record.owner final.heap ∧
      final.heap = exitBoundary.state ∧ BoundaryInvariant exitBoundary := by
  induction steps generalizing before boundary with
  | refl => exact ⟨before, boundary, .refl, represented, heap, valid⟩
  | next step _ ih =>
    obtain ⟨middleImage, middleBoundary, first, rep, linked, safe⟩ :=
      step.simulates heap valid represented
    obtain ⟨after, exitBoundary, rest, finalRep, finalHeap, finalSafe⟩ := ih linked safe rep
    exact ⟨after, exitBoundary, .next first rest, finalRep, finalHeap, finalSafe⟩

theorem Step.kernel {record : PackedRecord abi schema} {scope : Nat}
    {commands remaining memory next} (step : Step record scope commands memory remaining next) :
    ∃ program, RunsOnStorage memory.heap program next.heap := by
  cases step with
  | write wrote =>
    obtain ⟨program, _, ran⟩ := memory.writeInScope_kernel wrote
    exact ⟨program, ran.onStorage⟩
  | branch read | loop read =>
    obtain ⟨program, _, ran⟩ := memory.readInScope_kernel read
    exact ⟨program, ran⟩

theorem Steps.kernel {record : PackedRecord abi schema} {scope : Nat}
    {commands remaining memory final} (steps : Steps record scope commands memory remaining final) :
    ∃ program, RunsOnStorage memory.heap program final.heap := by
  induction steps with
  | refl => exact ⟨[], Core.Runs.nil.onStorage⟩
  | next step _ ih =>
    obtain ⟨first, begun⟩ := step.kernel
    obtain ⟨rest, finished⟩ := ih
    exact ⟨first ++ rest, begun.append finished⟩

theorem Step.append {record : PackedRecord abi schema} {scope : Nat}
    {commands remaining memory next} (step : Step record scope commands memory remaining next)
    (tail : List Command) :
    Step record scope (commands ++ tail) memory (remaining ++ tail) next := by
  cases step with
  | write wrote => exact .write wrote
  | branch read => simpa [List.append_assoc] using (Step.branch (rest := _ ++ tail) read)
  | loop read =>
    rename_i code path test body rest
    cases decision : test code <;>
      simpa [decision, List.append_assoc] using
        (Step.loop (test := test) (body := body) (rest := rest ++ tail) read)

theorem Steps.append {record : PackedRecord abi schema} {scope : Nat}
    {commands remaining memory final} (steps : Steps record scope commands memory remaining final)
    (tail : List Command) :
    Steps record scope (commands ++ tail) memory (remaining ++ tail) final := by
  induction steps with
  | refl => exact .refl
  | next step _ ih => exact .next (step.append tail) ih

theorem Steps.trans {record : PackedRecord abi schema} {scope : Nat}
    {commands pending remaining memory middle final}
    (first : Steps record scope commands memory pending middle)
    (second : Steps record scope pending middle remaining final) :
    Steps record scope commands memory remaining final := by
  induction first with
  | refl => exact second
  | next step _ ih => exact .next step (ih second)

/-- A guarded body that reestablishes its invariant and decreases a natural
measure produces a finite trace ending at the false guard. -/
theorem measuredLoop_terminates {record : PackedRecord abi schema} (scope : Nat)
    (path : List Nat) (test : Nat → Bool) (body : List Command)
    (invariant : record.Memory → Prop) (measure : record.Memory → Nat)
    (readable : ∀ memory, invariant memory →
      ∃ code, memory.readInScope scope path = some code)
    (iteration : ∀ memory code, invariant memory →
      memory.readInScope scope path = some code → test code = true →
      ∃ next, Steps record scope body memory [] next ∧
        invariant next ∧ measure next < measure memory)
    (memory : record.Memory) (valid : invariant memory) :
    ∃ final code, Steps record scope [.loop path test body] memory [] final ∧
      invariant final ∧ final.readInScope scope path = some code ∧ test code = false := by
  obtain ⟨code, read⟩ := readable memory valid
  cases hTest : test code with
  | false =>
    have step : Step record scope [.loop path test body] memory [] memory := by
      simpa [hTest] using (Step.loop (test := test) (body := body) (rest := []) read)
    exact ⟨memory, code, .next step .refl, valid, read, hTest⟩
  | true =>
    obtain ⟨next, bodyRun, nextValid, decreases⟩ := iteration memory code valid read hTest
    have enter : Step record scope [.loop path test body] memory
        (body ++ [.loop path test body]) memory := by
      simpa [hTest] using (Step.loop (test := test) (body := body) (rest := []) read)
    obtain ⟨final, finalCode, loopRun, finalValid, finalRead, exited⟩ :=
      measuredLoop_terminates scope path test body invariant measure readable iteration next nextValid
    exact ⟨final, finalCode, .next enter ((bodyRun.append [_]).trans loopRun),
      finalValid, finalRead, exited⟩
termination_by measure memory

theorem measuredLoop_simulates {record : PackedRecord abi schema} {scope : Nat}
    {path : List Nat} {test : Nat → Bool} {body : List Command}
    {invariant : record.Memory → Prop} {measure : record.Memory → Nat}
    (readable : ∀ memory, invariant memory →
      ∃ code, memory.readInScope scope path = some code)
    (iteration : ∀ memory code, invariant memory →
      memory.readInScope scope path = some code → test code = true →
      ∃ next, Steps record scope body memory [] next ∧
        invariant next ∧ measure next < measure memory)
    {memory : record.Memory} {before : Image record.layout.size} {entry : FragmentBoundary}
    (loopInvariant : invariant memory) (heap : memory.heap = entry.state)
    (valid : BoundaryInvariant entry) (represented : before.InAllocation record.owner memory.heap) :
    ∃ final after exitBoundary code,
      Steps record scope [.loop path test body] memory [] final ∧
      ImageSteps record [.loop path test body] before [] after ∧
      invariant final ∧ record.readImage after path = some code ∧ test code = false ∧
      after.InAllocation record.owner final.heap ∧
      final.heap = exitBoundary.state ∧ BoundaryInvariant exitBoundary := by
  obtain ⟨final, code, ran, preserved, read, exited⟩ :=
    measuredLoop_terminates scope path test body invariant measure readable iteration memory loopInvariant
  obtain ⟨after, exitBoundary, simulated, rep, linked, safe⟩ := ran.simulates heap valid represented
  exact ⟨final, after, exitBoundary, code, ran, simulated, preserved,
    final.readInScope_on_image rep read, exited, rep, linked, safe⟩

/-- Compose typed stateful evaluation with a terminating packed command trace.
The entry layout represents the logical record at the handoff. The combined
kernel trace includes the reads consumed by packed branch and loop guards. -/
theorem wholeProgram_byteHeap_simulation {record : PackedRecord abi schema} {scope : Nat}
    {entry handoff : FragmentBoundary} {expr result : StatefulCore.SExpr}
    {ty : StatefulCore.SType} {commands : List Command} {memory final : record.Memory}
    {before : Image record.layout.size}
    (entryValid : BoundaryInvariant entry)
    (typed : StatefulCore.SWellTyped [] expr ty)
    (core : StatefulCore.StatefulSteps entry.state expr handoff.state result)
    (bindings : BindingOwnership.Valid handoff.bindings handoff.state)
    (ancestry : handoff.ancestry.Valid handoff.state)
    (facts : handoff.capturedFacts.Valid handoff.capturedEnv)
    (generations : handoff.generations.Valid)
    (linked : memory.heap = handoff.state)
    (represented : before.InAllocation record.owner memory.heap)
    (typedImage : ImageTyped record before)
    (packed : Steps record scope commands memory [] final) :
    ∃ program after exitBoundary,
      RunsOnStorage entry.state program final.heap ∧
      StatefulCore.SWellTyped [] result ty ∧
      ImageSteps record commands before [] after ∧
      after.InAllocation record.owner final.heap ∧ ImageTyped record after ∧
      final.heap = exitBoundary.state ∧ BoundaryInvariant exitBoundary ∧
      (∀ {executedPart suffix middle}, program = executedPart ++ suffix →
        Core.Runs entry.state executedPart middle →
        StatefulCore.StateWellFormed middle) := by
  obtain ⟨⟨_, live, compatible⟩, typedResult⟩ := core.preserves_boundary_machine entryValid typed
  have handoffValid : BoundaryInvariant handoff :=
    ⟨bindings, ancestry, facts, generations, live, compatible⟩
  obtain ⟨after, exitBoundary, image, finalRep, finalHeap, safe⟩ :=
    packed.simulates linked handoffValid represented
  obtain ⟨first, begun⟩ := core.kernel
  obtain ⟨rest, finished⟩ := packed.kernel
  have traced := begun.onStorage.append (linked ▸ finished)
  refine ⟨first ++ rest, after, exitBoundary, traced, typedResult, image, finalRep,
    image.preserves_typing typedImage, finalHeap, safe, ?_⟩
  intro executedPart suffix middle cut reached
  rw [cut] at traced
  exact (entryValid.prefix_safe traced reached).2

end Aethel.PackedControl

namespace Aethel.SourcePacked

open Core AutomaticLayout StatefulCore

/-- Source stores retain declaration paths and values in the packed-control
trace. The admitted MIR run supplies the checked authority and footprint. -/
theorem StoresLower.toControl {record : PackedRecord abi schema} {scope : Nat}
    {values operations} (lowered : StoresLower record scope values operations)
    {start final : PackedMIR.Execution record} (ran : PackedMIR.Runs start operations final) :
    PackedControl.Steps record scope
      (values.map fun (path, code) => .write path code) start.memory [] final.memory := by
  induction lowered generalizing start with
  | nil =>
    cases ran
    exact .refl
  | cons _ _ ih =>
    cases ran with
    | cons step rest =>
      cases step with
      | store _ wrote =>
        exact .next (.write wrote) (ih rest)

theorem lowerStores_simulates {record : PackedRecord abi schema} {scope : Nat}
    {values operations} (lowered : lowerStores record scope values = .ok operations)
    {start final : PackedMIR.Execution record} (ran : PackedMIR.Runs start operations final)
    {entry : SequentialGate.FragmentBoundary} (linked : start.memory.heap = entry.state)
    (valid : SequentialGate.BoundaryInvariant entry)
    {before : Image record.layout.size} (represented : before.InAllocation record.owner start.memory.heap)
    (typed : PackedControl.ImageTyped record before) :
    ∃ after exitBoundary,
      PackedControl.ImageSteps record (values.map fun (path, code) => .write path code) before [] after ∧
      after.InAllocation record.owner final.memory.heap ∧ PackedControl.ImageTyped record after ∧
      final.memory.heap = exitBoundary.state ∧ SequentialGate.BoundaryInvariant exitBoundary := by
  obtain ⟨after, exitBoundary, trace, rep, heap, invariant⟩ :=
    ((lowerStores_sound lowered).toControl ran).simulates linked valid represented
  exact ⟨after, exitBoundary, trace, rep, trace.preserves_typing typed, heap, invariant⟩

/-- At the same cut of an admitted source program, declared values have their
typed byte representations and the machine has well-formed resources. -/
theorem Verified.prefix_byteHeap_safe {input : String} (verified : Verified input)
    {start rest : List PackedMIR.Op} (cut : verified.mir.operations = start ++ rest) :
    ∃ state : PackedMIR.Execution verified.checked.record,
      ∃ image : Image verified.checked.record.layout.size,
        PackedMIR.Runs { memory := verified.checked.initial } start state ∧
        PackedMIR.Runs state rest verified.checked.final ∧
        image.InAllocation verified.checked.record.owner state.memory.heap ∧
        StateWellFormed state.memory.heap ∧
        ∀ key ty, verified.mir.schema.typeAt key = some ty → ∃ code,
          start.foldl (PackedMIR.Op.updateCode key) (verified.mir.initialValue key) = some code ∧
          verified.checked.record.readImage image key = some code ∧ ty.Represents code := by
  obtain ⟨state, image, earlier, later, represented, values⟩ := verified.checked.prefix_codes cut
  obtain ⟨_, created⟩ := PackedRecord.allocate_kernel verified.checked.starts
  obtain ⟨_, _, traced⟩ := earlier.kernel_trace
  have safe := ((Core.Runs.cons created .nil).onStorage.append traced).safe
  refine ⟨state, image, earlier, later, represented, safe, ?_⟩
  intro key ty declared
  obtain ⟨code, replay, read, _, typed⟩ := values key ty declared
  exact ⟨code, replay, read, typed⟩

end Aethel.SourcePacked

namespace Aethel.SourceVerification

open Core CoreAST Representation SequentialGate

/-- A checked source loop exits at a byte that represents its false guard,
with a safe kernel trace from the caller boundary. -/
theorem CheckedWhile.exit_byteHeap {entry : ResourceState} (loop : CheckedWhile entry)
    (boundary : FragmentBoundary) (linked : boundary.state.resources = entry)
    (valid : BoundaryInvariant boundary) :
    let input : ResourceInput entry := ⟨boundary.state, linked⟩
    let final := (loop.run input).val
    ∃ program location value, Core.Runs boundary.state program final ∧
      loop.target.location final = some location ∧ loop.condition value = false ∧
      HeapRepresents final location.allocation location.offset
        (.int false 8 (Int.ofNat value.toNat)) CoreType.byte ∧
      BoundaryInvariant { boundary with state := final } ∧
      ∀ {executedPart suffix middle}, program = executedPart ++ suffix →
        Core.Runs boundary.state executedPart middle → StatefulCore.StateWellFormed middle := by
  dsimp only
  let input : ResourceInput entry := ⟨boundary.state, linked⟩
  obtain ⟨program, ran⟩ := loop.run_correct input
  obtain ⟨value, exited, current⟩ := ran.guard_at_exit
  obtain ⟨location, located, byte⟩ := Option.bind_eq_some_iff.mp current
  refine ⟨program, location, value, ran.trace, located, exited, ?_, ?_, ?_⟩
  · refine ⟨[value], .byte value, ?_⟩
    intro index inBounds
    have zero : index = 0 := by simpa using inBounds
    subst index
    simpa using byte
  · obtain ⟨owners, live, compatible⟩ := valid.machine_invariant
    have trace := ran.trace
    exact StatefulCore.boundary_of_resources valid ((loop.run input).property.trans linked.symm)
      ⟨trace.owners_valid owners, trace.references_live owners live,
        trace.views_compatible compatible⟩
  · intro executedPart suffix middle cut reached
    have trace := ran.trace.onStorage
    rw [cut] at trace
    exact (valid.prefix_safe trace reached).2

/-- The admitted countdown instruction agrees with the independent while
semantics and leaves a represented counter before its continuation runs. -/
theorem Operations.countdown_exit_byteHeap {offset depth : Nat} {threshold amount : UInt8}
    {effects next : Operations} {boundary : FragmentBoundary}
    (accepted : (Operations.countdown offset threshold amount effects next).check
      depth boundary.state.resources = true)
    (roots : RecordAddresses boundary.state) (outside : offset ∉ effects.writes)
    (valid : BoundaryInvariant boundary) :
    ∃ program stopped final location, ∃ value : UInt8,
      Core.Runs boundary.state program stopped ∧
      (Structured.AccessTarget.handle offset).location stopped = some location ∧
      value.toNat ≤ threshold.toNat ∧
      HeapRepresents stopped location.allocation location.offset
        (.int false 8 (Int.ofNat value.toNat)) CoreType.byte ∧
      next.run depth stopped = some final ∧
      (Operations.countdown offset threshold amount effects next).run depth boundary.state = some final ∧
      ∀ {executedPart suffix middle}, program = executedPart ++ suffix →
        Core.Runs boundary.state executedPart middle → StatefulCore.StateWellFormed middle := by
  obtain ⟨program, stopped, final, traced, continued, executed⟩ :=
    Operations.countdown_matches_while accepted roots outside
  obtain ⟨value, exited, current⟩ := traced.guard_at_exit
  obtain ⟨location, located, byte⟩ := Option.bind_eq_some_iff.mp current
  have bounded : value.toNat ≤ threshold.toNat := by simpa using exited
  refine ⟨program, stopped, final, location, value, traced.trace, located, bounded,
    ?_, continued, executed, ?_⟩
  · refine ⟨[value], .byte value, ?_⟩
    intro index inBounds
    have zero : index = 0 := by simpa using inBounds
    subst index
    simpa using byte
  · intro executedPart suffix middle cut reached
    have trace := traced.trace.onStorage
    rw [cut] at trace
    exact (valid.prefix_safe trace reached).2

end Aethel.SourceVerification

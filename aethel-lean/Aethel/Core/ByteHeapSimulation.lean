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

/-- Execute packed control with an explicit step budget. Success means
that every command has been consumed. -/
def run {record : PackedRecord abi schema} (scope : Nat) :
    Nat → List Command → record.Memory → Option record.Memory
  | _, [], memory => some memory
  | 0, _ :: _, _ => none
  | fuel + 1, command :: rest, memory => do
    let (pending, next) ← advance scope (command :: rest) memory
    run scope fuel pending next

theorem run_sound {record : PackedRecord abi schema} {scope fuel : Nat}
    {commands : List Command} {memory final : record.Memory}
    (ran : run scope fuel commands memory = some final) :
    Steps record scope commands memory [] final := by
  induction fuel generalizing commands memory with
  | zero =>
    cases commands with
    | nil => cases ran; exact .refl
    | cons => simp [run] at ran
  | succ fuel ih =>
    cases commands with
    | nil => cases ran; exact .refl
    | cons command rest =>
      obtain ⟨⟨pending, next⟩, step, continued⟩ := Option.bind_eq_some_iff.mp ran
      exact .next (advance_sound step) (ih continued)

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

theorem Steps.resources_eq {record : PackedRecord abi schema} {scope : Nat}
    {commands remaining memory final} (steps : Steps record scope commands memory remaining final) :
    final.heap.resources = memory.heap.resources := by
  induction steps with
  | refl => rfl
  | next step _ ih =>
    rw [ih]
    cases step with
    | write wrote => exact congrArg Prod.snd (congrArg Prod.snd
        (PackedRecord.Memory.writeInScope_preserves_authority wrote))
    | branch | loop => rfl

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

namespace Aethel.SourceVerification.TwoRecordReturn

open Core CoreAST Functional Representation Structured

theorem MIR.entry_represents (mir : MIR) {entered : State}
    (entry : Core.Runs {} mir.entry entered) {index offset : Nat}
    {recordName fieldName : String} {fields : List (String × UInt8)} {value : UInt8}
    (record : mir.records[index]? = some (recordName, fields))
    (field : fields[offset]? = some (fieldName, value)) :
    entered.handle (((mir.records.take index).map fun record => record.2.length).sum + offset) =
      some ⟨⟨index, offset⟩, .exclusive⟩ ∧
    HeapRepresents entered index offset (.int false 8 (Int.ofNat value.toNat)) CoreType.byte := by
  let bytes := mir.records.map (fun record => record.2.map Prod.snd)
  have recordBytes : bytes[index]? = some (fields.map Prod.snd) := by
    simp [bytes, record]
  have valueAt : (fields.map Prod.snd)[offset]? = some value := by simp [field]
  have size := (List.getElem?_eq_some_iff.mp valueAt).choose
  have ran : Core.run {} (recordEntries 0 0 bytes) = some entered := Core.run_complete entry
  have allocation : entered.allocation index = some ⟨index, fields.map Prod.snd⟩ := by
    simpa using recordEntries_allocation ran recordBytes
  have byte : entered.byte ⟨index, offset⟩ = some value := by
    simpa [State.byte, bind, allocation] using valueAt
  refine ⟨?_, [value], .byte _, ?_⟩
  · simpa [bytes, List.map_take, List.map_map, Function.comp_def] using recordEntries_handle ran recordBytes size
  · intro i bound
    have zero : i = 0 := by simpa using bound
    subst i
    simpa using byte

private theorem represents_at_fixed_extent {initial current : State} {owner offset : Nat}
    {value : UInt8} (fixed : current.resources.allocations = initial.resources.allocations)
    (initially : HeapRepresents initial owner offset (.int false 8 (Int.ofNat value.toNat)) CoreType.byte) :
    ∃ currentValue : UInt8,
      HeapRepresents current owner offset (.int false 8 (Int.ofNat currentValue.toNat)) CoreType.byte := by
  obtain ⟨_, _, present⟩ := rep_read_byte_simulation initial owner offset _ initially
  have live : current.resources.live ⟨owner, offset⟩ = true := by
    rw [ResourceState.live, ResourceState.extent, fixed]
    change initial.resources.live ⟨owner, offset⟩ = true
    simp [State.resources_live, present]
  rw [State.resources_live] at live
  obtain ⟨actual, observed⟩ := Option.isSome_iff_exists.mp live
  refine ⟨actual, [actual], .byte _, ?_⟩
  intro index bound
  have zero : index = 0 := by simpa using bound
  subst index
  simpa using observed

theorem MIR.cleanup_boundary {mir : MIR} {entered before final : State} {body : Program}
    (entry : Core.Runs {} mir.entry entered) (ran : Core.Runs entered body before)
    (fixed : before.resources.allocations = entered.resources.allocations)
    (cleanup : Core.Runs before mir.cleanup final) :
    SequentialGate.BoundaryInvariant { SequentialGate.FragmentBoundary.empty with state := final } := by
  have empty := MIR.cleanup_allocations entry fixed cleanup
  have trace := (entry.append ran).append cleanup
  have owners := trace.owners_valid State.empty_owners_valid
  have live := trace.references_live State.empty_owners_valid State.empty_references_live
  have compatible := trace.views_compatible State.empty_views_compatible
  refine ⟨⟨BindingOwnership.empty_valid.names, BindingOwnership.empty_valid.unique, ?_, owners⟩,
    ?_, ?_, ?_, live, compatible⟩
  · intro key
    simp [BindingOwnership.Bindings.keys, SequentialGate.FragmentBoundary.empty, State.allocation, empty]
  · simp [SequentialGate.FragmentBoundary.empty, SequentialGate.ViewAncestry.Valid]
  · exact SequentialGate.BoundaryInvariant.empty.2.2.1
  · exact SequentialGate.BoundaryInvariant.empty.2.2.2.1

/-- Executing admitted record-return source yields a byte-machine trace. Its
entry is the allocated caller records, and every reachable cut can finish
with the same final storage and authority. -/
theorem Verified.byteHeap_execution {source : Source} (verified : Verified source) :
    ∃ entered suffix final,
      Runs {} verified.mir.entry entered ∧
      SequentialGate.BoundaryInvariant
        { SequentialGate.FragmentBoundary.empty with bindings := verified.mir.entryBindings, state := entered } ∧
      (∀ {index offset recordName fieldName fields value},
        verified.mir.records[index]? = some (recordName, fields) →
        fields[offset]? = some (fieldName, value) →
        HeapRepresents entered index offset (.int false 8 (Int.ofNat value.toNat)) CoreType.byte) ∧
      Runs entered suffix final ∧
      Structured.Executes Env.empty {} verified.mir.code (verified.mir.entry ++ suffix) final ∧
      final.views = [] ∧ verified.value = final.observations.head? ∧
      (∃ body before handle value,
        suffix = body ++ verified.mir.cleanup ∧ Runs entered body before ∧
        before.resources.allocations = entered.resources.allocations ∧
        Runs before verified.mir.cleanup final ∧
        SequentialGate.BoundaryInvariant { SequentialGate.FragmentBoundary.empty with state := final } ∧
        before.handle verified.mir.result = some handle ∧
        before.byte handle.location = some value ∧ verified.value = some value ∧
        (∀ {first rest middle}, body = first ++ rest → Runs entered first middle →
          ∀ {index offset recordName fieldName fields initialValue},
            verified.mir.records[index]? = some (recordName, fields) →
            fields[offset]? = some (fieldName, initialValue) →
            ∃ currentValue : UInt8,
              HeapRepresents middle index offset (.int false 8 (Int.ofNat currentValue.toNat)) CoreType.byte)) ∧
      (∀ {first rest middle}, verified.mir.entry ++ suffix = first ++ rest →
        Runs {} first middle →
        StatefulCore.StateWellFormed middle ∧ RunsOnStorage middle rest final) := by
  obtain ⟨steps, final, execution, closed⟩ := verified.executes
  obtain ⟨entered, suffix, rfl, entry, body⟩ := execution.prepend_split verified.mir.entry
  refine ⟨entered, suffix, final, entry, verified.mir.entry_boundary verified.distinctRecords entry, ?_, body.trace, execution, closed, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ record field
    exact (verified.mir.entry_represents entry record field).2
  · simp [Verified.value, execution.agrees]
  · obtain ⟨otherEntry, otherSuffix, sameTrace, otherRun, post⟩ := MIR.executes_cleanup execution
    have sameSuffix := List.append_cancel_left sameTrace
    have sameEntry := Option.some.inj ((Core.run_complete otherRun).symm.trans (Core.run_complete entry))
    subst otherEntry
    subst otherSuffix
    obtain ⟨bodyTrace, before, splitTrace, ran, fixed, cleanup⟩ := post
    obtain ⟨handle, value, found, loaded, observation⟩ := MIR.cleanup_observes cleanup
    have extents := ran.preserves_extents fixed
    refine ⟨bodyTrace, before, handle, value, splitTrace, ran, extents, cleanup, MIR.cleanup_boundary entry ran extents cleanup, found, loaded,
      by simp [Verified.value, execution.agrees, observation], ?_⟩
    intro first rest middle cut reached _ _ _ _ _ _ record field
    have prefixFixed : first.all Instruction.keepsExtents = true := by
      rw [cut, List.all_append, Bool.and_eq_true] at fixed
      exact fixed.1
    exact represents_at_fixed_extent (reached.preserves_extents prefixFixed)
      (verified.mir.entry_represents entry record field).2
  · intro first rest middle cut reached
    have trace := execution.trace.onStorage
    rw [cut] at trace
    obtain ⟨continued, owners, live, compatible⟩ := trace.continue_prefix reached
      State.empty_owners_valid State.empty_references_live State.empty_views_compatible
    exact ⟨⟨owners, live, compatible⟩, continued⟩

/-- The selected byte is available before destruction, with the caller's
record fields still represented in that same machine state. -/
theorem Verified.liveHandoff {source : Source} (verified : Verified source) :
    ∃ executed before final handle value,
      Runs {} executed before ∧ Runs before verified.mir.cleanup final ∧
      StatefulCore.StateWellFormed before ∧
      before.handle verified.mir.result = some handle ∧
      before.byte handle.location = some value ∧ verified.value = some value ∧
      (∀ {index offset recordName fieldName fields initialValue},
        verified.mir.records[index]? = some (recordName, fields) →
        fields[offset]? = some (fieldName, initialValue) →
        ∃ currentValue : UInt8,
          HeapRepresents before index offset (.int false 8 (Int.ofNat currentValue.toNat)) CoreType.byte) := by
  obtain ⟨_, _, final, entry, _, _, _, _, _, _, body, _⟩ := verified.byteHeap_execution
  obtain ⟨steps, before, handle, value, _, ran, _, cleanup, _, found, loaded, observed, represented⟩ := body
  have executed := entry.append ran
  refine ⟨verified.mir.entry ++ steps, before, final, handle, value, executed, cleanup,
    executed.onStorage.safe, found, loaded, observed, ?_⟩
  intro _ _ _ _ _ _ record field
  exact represented (first := steps) (rest := []) (by simp) ran record field

/-- Introducing packed storage can preserve a represented caller field
before the caller's cleanup. The machine allocation checks owner freshness. -/
theorem livePackedHandoff {record : AutomaticLayout.PackedRecord abi schema}
    {before : State} {memory : record.Memory} {values : List Nat → Option Nat}
    {owner offset : Nat} {expr : CoreExpr} {ty : CoreType}
    (different : owner ≠ record.owner) (represented : HeapRepresents before owner offset expr ty)
    (allocated : record.allocate before values = some memory) :
    HeapRepresents memory.heap owner offset expr ty ∧
      ∃ image, image.InAllocation record.owner memory.heap ∧
        ∀ path fieldType, schema.typeAt path = some fieldType →
          ∃ value, values path = some value ∧ record.readImage image path = some value := by
  refine ⟨?_, AutomaticLayout.PackedRecord.allocate_on_image allocated⟩
  obtain ⟨image, step⟩ := AutomaticLayout.PackedRecord.allocate_kernel allocated
  have allocatedHeap {state : State} (created : Step before (.alloc record.owner image.toBytes) state) :
      state = before.addAllocation record.owner image.toBytes := by
    cases created
    rfl
  rw [allocatedHeap step]
  obtain ⟨bytes, representation, reads⟩ := represented
  refine ⟨bytes, representation, ?_⟩
  intro i within
  simpa [State.byte, State.addAllocation, State.allocation, beq_false_of_ne different.symm]
    using reads i within

/-- A byte-returning source fragment hands its result and actual machine state
to a structured continuation. The continuation is checked with the issued
owners and other resources at the handoff. -/
structure CheckedContinuation {source : Source} (verified : Verified source) (raw : RawCode) where
  initialProgram : Program
  handoff : State
  value : UInt8
  code : Code [.byte]
  executed : runCode Env.empty {} verified.mir.code = some (initialProgram, handoff)
  observed : handoff.observations.head? = some value
  elaborated : Structured.elaborate [.byte] raw = .ok code
  checked : Structured.check handoff.resources code = true

def checkContinuation {source : Source} (verified : Verified source) (raw : RawCode) :
    Except Error (CheckedContinuation verified raw) := do
  match executed : runCode Env.empty {} verified.mir.code with
  | none => throw .coreStuck
  | some (initialProgram, handoff) =>
    match observed : handoff.observations.head? with
    | none => throw .coreStuck
    | some value =>
      match elaborated : Structured.elaborate [.byte] raw with
      | .error _ => throw .coreType
      | .ok code =>
        if checked : Structured.check handoff.resources code = true then
          return ⟨initialProgram, handoff, value, code, executed, observed, elaborated, checked⟩
        else throw .resourceConflict

theorem CheckedContinuation.byteHeap_composes {source : Source} {verified : Verified source}
    {raw : RawCode} (accepted : CheckedContinuation verified raw) :
    SequentialGate.BoundaryInvariant
      { SequentialGate.FragmentBoundary.empty with state := accepted.handoff } ∧
    verified.value = some accepted.value ∧
    ∃ tail final,
      Structured.Executes Env.empty {} verified.mir.code accepted.initialProgram accepted.handoff ∧
      Structured.Executes (Env.empty.extend (ty := .byte) accepted.value)
        accepted.handoff accepted.code tail final ∧
      Runs {} (accepted.initialProgram ++ tail) final ∧
      final.views = [] ∧
      (∀ {first rest middle}, accepted.initialProgram ++ tail = first ++ rest →
        Runs {} first middle →
        StatefulCore.StateWellFormed middle ∧ RunsOnStorage middle rest final) := by
  obtain ⟨_, suffix, final, _, _, _, _, initialProgram, _, observed, cleanup, _⟩ := verified.byteHeap_execution
  have same := Option.some.inj (initialProgram.agrees.symm.trans accepted.executed)
  obtain ⟨sameSteps, sameState⟩ := Prod.mk.inj same
  obtain ⟨_, _, _, _, _, _, _, _, boundary, _, _, _, _⟩ := cleanup
  have boundaryAtHandoff := sameState ▸ boundary
  obtain ⟨tail, reached, following, closed⟩ := check_executes accepted.code
    (Env.empty.extend (ty := .byte) accepted.value) accepted.handoff accepted.checked
  have prefixAtHandoff : Structured.Executes Env.empty {} verified.mir.code
      accepted.initialProgram accepted.handoff := by
    simpa only [sameSteps, sameState] using initialProgram
  have traced := prefixAtHandoff.trace.append following.trace
  refine ⟨boundaryAtHandoff, observed.trans (sameState.symm ▸ accepted.observed),
    tail, reached, prefixAtHandoff, following, traced, closed, ?_⟩
  intro first rest middle cut reachedBy
  have trace := traced.onStorage
  rw [cut] at trace
  obtain ⟨remaining, safety⟩ := SequentialGate.BoundaryInvariant.empty.prefix_safe trace reachedBy
  exact ⟨safety, remaining⟩

/-- Use the source result to initialize a packed record in the actual
handoff state. Allocation checks owner freshness against that state. -/
def CheckedContinuation.allocatePacked {source : Source} {verified : Verified source}
    (accepted : CheckedContinuation verified .finish)
    (record : Aethel.AutomaticLayout.PackedRecord abi schema)
    (values : UInt8 → List Nat → Option Nat) : Option record.Memory :=
  record.allocate accepted.handoff (values accepted.value)

theorem CheckedContinuation.allocatePacked_composes {source : Source} {verified : Verified source}
    (accepted : CheckedContinuation verified .finish)
    {record : Aethel.AutomaticLayout.PackedRecord abi schema}
    {values : UInt8 → List Nat → Option Nat} {memory : record.Memory}
    (allocated : accepted.allocatePacked record values = some memory) (name : String) :
    ∃ init image : Aethel.AutomaticLayout.Image record.layout.size,
      Runs {} (accepted.initialProgram ++ [.alloc record.owner init.toBytes]) memory.heap ∧
      SequentialGate.BoundaryInvariant
        { SequentialGate.FragmentBoundary.empty with
          bindings := [(name, .allocation record.owner)], state := memory.heap } ∧
      image.InAllocation record.owner memory.heap ∧ PackedControl.ImageTyped record image ∧
      (∀ path ty, schema.typeAt path = some ty →
        record.readImage image path = values accepted.value path) ∧
      (∀ {first rest middle},
        accepted.initialProgram ++ [.alloc record.owner init.toBytes] = first ++ rest →
        Runs {} first middle →
        StatefulCore.StateWellFormed middle ∧ RunsOnStorage middle rest memory.heap) := by
  obtain ⟨entry, _, _, _, sourceRan, _, _, _, _⟩ := accepted.byteHeap_composes
  obtain ⟨init, step⟩ := Aethel.AutomaticLayout.PackedRecord.allocate_kernel allocated
  obtain ⟨image, represented, contents⟩ := Aethel.AutomaticLayout.PackedRecord.allocate_on_image allocated
  have trace := sourceRan.trace.append (.cons step .nil)
  refine ⟨init, image, trace, entry.allocate (by simp [SequentialGate.FragmentBoundary.empty,
    BindingOwnership.Bindings.names]) step, represented, ?_, ?_, ?_⟩
  · intro path ty declared
    obtain ⟨code, _, read⟩ := contents path ty declared
    exact ⟨code, read, (record.readImage_typed declared read).2⟩
  · intro path ty declared
    obtain ⟨_, value, read⟩ := contents path ty declared
    exact read.trans value.symm
  · intro first rest middle cut reached
    have traced := trace.onStorage
    rw [cut] at traced
    obtain ⟨continued, safe⟩ := SequentialGate.BoundaryInvariant.empty.prefix_safe traced reached
    exact ⟨safe, continued⟩

theorem CheckedContinuation.runPacked_composes {source : Source} {verified : Verified source}
    (accepted : CheckedContinuation verified .finish)
    {record : Aethel.AutomaticLayout.PackedRecord abi schema}
    {values : UInt8 → List Nat → Option Nat} {initial opened final : record.Memory}
    (allocated : accepted.allocatePacked record values = some initial)
    {path : List Nat} {mode : AccessMode} {scope fuel : Nat} {commands : List PackedControl.Command}
    (acquired : initial.openScope path mode = some (scope, opened))
    (ran : PackedControl.run scope fuel commands opened = some final) (name : String) :
    ∃ init startImage endImage : Aethel.AutomaticLayout.Image record.layout.size,
      ∃ acquireProgram bodyProgram exitBoundary,
        RunsOnStorage {} (accepted.initialProgram ++ [.alloc record.owner init.toBytes] ++
          acquireProgram ++ bodyProgram) final.heap ∧
        (∀ key ty, schema.typeAt key = some ty →
          record.readImage startImage key = values accepted.value key) ∧
        PackedControl.ImageSteps record commands startImage [] endImage ∧
        endImage.InAllocation record.owner final.heap ∧ PackedControl.ImageTyped record endImage ∧
        final.heap = exitBoundary.state ∧ SequentialGate.BoundaryInvariant exitBoundary ∧
        (∀ {first rest middle},
          accepted.initialProgram ++ [.alloc record.owner init.toBytes] ++
            acquireProgram ++ bodyProgram = first ++ rest →
          Runs {} first middle →
          StatefulCore.StateWellFormed middle ∧ RunsOnStorage middle rest final.heap) := by
  obtain ⟨init, before, trace, valid, represented, typed, valuesAt, _⟩ :=
    accepted.allocatePacked_composes allocated name
  obtain ⟨acquireProgram, _, acquiredTrace⟩ := initial.openScope_kernel acquired
  let openedBoundary : SequentialGate.FragmentBoundary :=
    { SequentialGate.FragmentBoundary.empty with
      bindings := [(name, .allocation record.owner)], state := opened.heap }
  have sameAllocations := initial.openScope_allocations acquired
  have openedTrace := trace.append acquiredTrace
  have openedValid : SequentialGate.BoundaryInvariant openedBoundary := by
    refine ⟨⟨valid.1.names, valid.1.unique, ?_, openedTrace.owners_valid State.empty_owners_valid⟩,
      ?_, valid.2.2.1, valid.2.2.2.1,
      openedTrace.references_live State.empty_owners_valid State.empty_references_live,
      openedTrace.views_compatible State.empty_views_compatible⟩
    · intro key
      simpa only [openedBoundary, State.allocation, sameAllocations] using valid.1.covers key
    · simp [openedBoundary, SequentialGate.FragmentBoundary.empty, SequentialGate.ViewAncestry.Valid]
  have steps := PackedControl.run_sound ran
  obtain ⟨after, exitBoundary, simulated, finalRep, linked, safe⟩ :=
    steps.simulates (boundary := openedBoundary) rfl openedValid (represented.of_allocations sameAllocations)
  obtain ⟨bodyProgram, machine⟩ := steps.kernel
  have composed := openedTrace.onStorage.append machine
  refine ⟨init, before, after, acquireProgram, bodyProgram, exitBoundary, composed, valuesAt,
    simulated, finalRep, simulated.preserves_typing typed, linked, safe, ?_⟩
  intro first rest middle cut reached
  rw [cut] at composed
  obtain ⟨continued, invariant⟩ := SequentialGate.BoundaryInvariant.empty.prefix_safe composed reached
  exact ⟨invariant, continued⟩

private theorem allocations_empty_of_closed_bindings {state : State}
    (valid : BindingOwnership.Valid [] state) : state.allocations = [] := by
  cases listed : state.allocations with
  | nil => rfl
  | cons allocation rest =>
    have found : (state.allocation allocation.owner).isSome := by
      simp [State.allocation, listed]
    have member := (valid.covers allocation.owner).mpr found
    simp [BindingOwnership.Bindings.keys] at member

/-- Release a packed scope and retire its owner in the byte machine. -/
def closePackedContinuation {record : Aethel.AutomaticLayout.PackedRecord abi schema}
    (scope : Nat) (memory : record.Memory) : Option State := do
  let closed ← memory.closeScope scope
  Core.execute closed.heap (.destroy record.owner)

theorem CheckedContinuation.closePacked_composes {source : Source} {verified : Verified source}
    (accepted : CheckedContinuation verified .finish)
    {record : Aethel.AutomaticLayout.PackedRecord abi schema}
    {values : UInt8 → List Nat → Option Nat} {initial opened final : record.Memory}
    (allocated : accepted.allocatePacked record values = some initial)
    {path : List Nat} {mode : AccessMode} {scope fuel : Nat} {commands : List PackedControl.Command}
    (acquired : initial.openScope path mode = some (scope, opened))
    (ran : PackedControl.run scope fuel commands opened = some final)
    {finished : State} (closed : closePackedContinuation scope final = some finished)
    (name : String) :
    ∃ program, RunsOnStorage {} program finished ∧
      SequentialGate.BoundaryInvariant { SequentialGate.FragmentBoundary.empty with state := finished } ∧
      (∀ {first rest middle}, program = first ++ rest → Runs {} first middle →
        StatefulCore.StateWellFormed middle ∧ RunsOnStorage middle rest finished) := by
  obtain ⟨released, scopeClosed, destroyed⟩ := Option.bind_eq_some_iff.mp closed
  obtain ⟨releaseProgram, _, releaseTrace⟩ := final.closeScope_kernel scopeClosed
  have destroyTrace : Runs released.heap [.destroy record.owner] finished :=
    .cons (Core.execute_sound destroyed) .nil
  obtain ⟨_, _, _, _, _, _, previous, _, _, _, _, _, _, _⟩ :=
    accepted.runPacked_composes allocated acquired ran name
  have composed := (previous.append releaseTrace.onStorage).append destroyTrace.onStorage
  obtain ⟨handoff, _⟩ := accepted.byteHeap_composes
  have noAllocations : accepted.handoff.allocations = [] := allocations_empty_of_closed_bindings handoff.1
  obtain ⟨init, allocation⟩ := Aethel.AutomaticLayout.PackedRecord.allocate_kernel allocated
  have keys : released.heap.resources.allocations.map Prod.fst = [record.owner] := by
    have extents := congrArg Core.ResourceState.allocations (PackedControl.run_sound ran).resources_eq
    have openedExtents : opened.heap.resources.allocations = initial.heap.resources.allocations := by
      simp only [State.resources, initial.openScope_allocations acquired]
    have releasedExtents : released.heap.resources.allocations = final.heap.resources.allocations := by
      simp only [State.resources, final.closeScope_allocations scopeClosed]
    rw [releasedExtents, extents, openedExtents]
    have allocatedHeap {state : State}
        (step : Core.Step accepted.handoff (.alloc record.owner init.toBytes) state) :
        state = accepted.handoff.addAllocation record.owner init.toBytes := by
      cases step
      rfl
    simp [allocatedHeap allocation, State.resources, State.addAllocation, noAllocations]
  have noFinalAllocations : finished.allocations = [] := by
    cases Core.execute_sound destroyed
    apply List.filter_eq_nil_iff.mpr
    intro allocation member
    have keyMember : allocation.owner ∈ released.heap.resources.allocations.map Prod.fst := by
      simp only [State.resources, List.map_map, Function.comp_def]
      exact List.mem_map_of_mem member
    rw [keys] at keyMember
    simp_all
  obtain ⟨resourceFinal, raw, same⟩ := composed
  have owners := raw.owners_valid State.empty_owners_valid
  have live := raw.references_live State.empty_owners_valid State.empty_references_live
  have compatible := raw.views_compatible State.empty_views_compatible
  have machine : StatefulCore.StateWellFormed finished := by
    change StatefulCore.StateWellFormed finished.withoutObservations
    rw [← same]
    exact ⟨owners, live, compatible⟩
  have exit : SequentialGate.BoundaryInvariant { SequentialGate.FragmentBoundary.empty with state := finished } := by
    refine ⟨⟨BindingOwnership.empty_valid.names, BindingOwnership.empty_valid.unique, ?_, machine.1⟩,
      ?_, SequentialGate.BoundaryInvariant.empty.2.2.1, SequentialGate.BoundaryInvariant.empty.2.2.2.1,
      machine.2.1, machine.2.2⟩
    · intro key
      simp [SequentialGate.FragmentBoundary.empty, BindingOwnership.Bindings.keys, State.allocation,
        noFinalAllocations]
    · simp [SequentialGate.FragmentBoundary.empty, SequentialGate.ViewAncestry.Valid]
  refine ⟨_, ⟨resourceFinal, raw, same⟩, exit, ?_⟩
  intro first rest middle cut reached
  have traced : RunsOnStorage {} (first ++ rest) finished := by
    rw [← cut]
    exact ⟨resourceFinal, raw, same⟩
  obtain ⟨continued, safety⟩ := SequentialGate.BoundaryInvariant.empty.prefix_safe traced reached
  exact ⟨safety, continued⟩

/-- A second admitted source fragment, replayed against the actual handoff.
The standalone source proof supplies the logical result, while replay must
independently satisfy the kernel authority and agree on the result. -/
structure PackedReplay (start : State) {input : String}
    (packed : SourcePacked.Verified input) where
  record : Aethel.AutomaticLayout.PackedRecord .natural packed.mir.schema
  placement : PackedMIR.describe record = packed.mir.layout
  initial : record.Memory
  final : PackedMIR.Execution record
  allocated : record.allocate start packed.mir.initialValue = some initial
  runs : PackedMIR.Runs { memory := initial } packed.mir.operations final
  closes : final.memory.scopes = [] ∧ final.payloads = []
  agrees : final.observations.head? = some packed.code
  finished : State
  cleanup : Core.Step final.memory.heap (.destroy record.owner) finished

abbrev PackedSourceContinuation {source : Source} {verified : Verified source}
    (entry : CheckedContinuation verified .finish) {input : String} (packed : SourcePacked.Verified input) :=
  PackedReplay entry.handoff packed

def replayPackedFrom (start : State) {input : String} (packed : SourcePacked.Verified input)
    (owner : OwnerId) : Except Error (PackedReplay start packed) := do
  let some record := Aethel.AutomaticLayout.PackedRecord.plan .natural packed.mir.schema owner
    | throw .coreType
  if placement : PackedMIR.describe record = packed.mir.layout then
    match allocated : record.allocate start packed.mir.initialValue with
    | none => throw .resourceConflict
    | some initial =>
      match ran : packed.mir.operations.foldlM PackedMIR.Op.execute { memory := initial } with
      | none => throw .resourceConflict
      | some final =>
        if closes : final.memory.scopes = [] ∧ final.payloads = [] then
          if observed : final.observations.head? = some packed.code then
            match ended : Core.execute final.memory.heap (.destroy record.owner) with
            | none => throw .resourceConflict
            | some finished =>
              return ⟨record, placement, initial, final, allocated, PackedMIR.run_sound ran, closes,
                observed, finished, Core.execute_sound ended⟩
          else throw .coreStuck
        else throw .resourceConflict
  else throw .sourceMIRMismatch

def CheckedContinuation.replayPackedSource {source : Source} {verified : Verified source}
    (entry : CheckedContinuation verified .finish) {input : String} (packed : SourcePacked.Verified input)
    (owner : OwnerId) : Except Error (PackedSourceContinuation entry packed) :=
  replayPackedFrom entry.handoff packed owner

theorem PackedSourceContinuation.byteHeap_composes {source : Source} {verified : Verified source}
    {entry : CheckedContinuation verified .finish} {input : String} {packed : SourcePacked.Verified input}
    (accepted : PackedSourceContinuation entry packed) :
    ∃ init : Aethel.AutomaticLayout.Image accepted.record.layout.size, ∃ body,
      RunsOnStorage {} (entry.initialProgram ++ [.alloc accepted.record.owner init.toBytes] ++
        body ++ [.destroy accepted.record.owner]) accepted.finished ∧
      accepted.final.observations.head? = some packed.code ∧
      (∀ {first rest middle},
        entry.initialProgram ++ [.alloc accepted.record.owner init.toBytes] ++
          body ++ [.destroy accepted.record.owner] = first ++ rest →
        Runs {} first middle →
        StatefulCore.StateWellFormed middle ∧ RunsOnStorage middle rest accepted.finished) := by
  obtain ⟨_, _, _, _, sourceRan, _, _, _, _⟩ := entry.byteHeap_composes
  obtain ⟨init, allocated⟩ := Aethel.AutomaticLayout.PackedRecord.allocate_kernel accepted.allocated
  obtain ⟨body, _, bodyRan⟩ := accepted.runs.kernel_trace
  have initialized := sourceRan.trace.append (.cons allocated .nil)
  have composed := (initialized.onStorage.append bodyRan).append
    (Core.Runs.cons accepted.cleanup .nil).onStorage
  refine ⟨init, body, composed, accepted.agrees, ?_⟩
  intro first rest middle cut reached
  rw [cut] at composed
  obtain ⟨remaining, safe⟩ := SequentialGate.BoundaryInvariant.empty.prefix_safe composed reached
  exact ⟨safe, remaining⟩

/-- A packed source template has one incoming-byte token. Capture the
token correspondence before passing the instantiated source to its verifier. -/
structure PackedTemplate (template : String) (value : UInt8) where
  input : String
  singleInput : (tokensWithDecimals template).count "@incoming" = 1
  substituted : tokensWithDecimals input =
    (tokensWithDecimals template).map (fun token => if token = "@incoming" then toString value else token)

def instantiatePackedTemplate (template : String) (value : UInt8) :
    Except Error (PackedTemplate template value) := do
  let original := tokensWithDecimals template
  if single : original.count "@incoming" = 1 then
    let tokens := original.map fun token => if token = "@incoming" then toString value else token
    let input := String.intercalate " " tokens
    if exactTokens : tokensWithDecimals input = tokens then
      return ⟨input, single, exactTokens⟩
    else throw (.syntax "packed template token boundary")
  else throw (.syntax "one @incoming packed template token")

structure PackedTemplateContinuation {source : Source} {verified : Verified source}
    (entry : CheckedContinuation verified .finish) (template : String) where
  instantiated : PackedTemplate template entry.value
  packed : SourcePacked.Verified instantiated.input
  replayed : PackedSourceContinuation entry packed

def CheckedContinuation.replayPackedTemplate {source : Source} {verified : Verified source}
    (entry : CheckedContinuation verified .finish) (template : String) (owner : OwnerId) :
    Except Error (PackedTemplateContinuation entry template) := do
  let instantiated ← instantiatePackedTemplate template entry.value
  let packed ← SourcePacked.verify instantiated.input
  let replayed ← entry.replayPackedSource packed owner
  return ⟨instantiated, packed, replayed⟩

theorem PackedTemplateContinuation.byteHeap_composes {source : Source} {verified : Verified source}
    {entry : CheckedContinuation verified .finish} {template : String}
    (accepted : PackedTemplateContinuation entry template) :
    verified.value = some entry.value ∧
    tokensWithDecimals accepted.instantiated.input =
      (tokensWithDecimals template).map (fun token => if token = "@incoming" then toString entry.value else token) ∧
    ∃ program, RunsOnStorage {} program accepted.replayed.finished ∧
      accepted.replayed.final.observations.head? = some accepted.packed.code ∧
      (∀ {first rest middle}, program = first ++ rest → Runs {} first middle →
        StatefulCore.StateWellFormed middle ∧ RunsOnStorage middle rest accepted.replayed.finished) := by
  obtain ⟨_, returned, _⟩ := entry.byteHeap_composes
  obtain ⟨_, _, traced, output, safe⟩ := accepted.replayed.byteHeap_composes
  exact ⟨returned, accepted.instantiated.substituted, _, traced, output, safe⟩

structure VerifiedSourceChain (producer template : String) where
  source : Source
  parsed : parseSource (tokens producer) = .ok source
  verified : Verified source
  entry : CheckedContinuation verified .finish
  continuation : PackedTemplateContinuation entry template

def verifySourceChain (producer template : String) : Except Error (VerifiedSourceChain producer template) :=
  match parsed : parseSource (tokens producer) with
  | .error error => .error error
  | .ok source => do
    let verified ← verify source none
    let entry ← checkContinuation verified .finish
    let freshOwner := entry.handoff.issued.max?.getD 0 + 1
    let continuation ← entry.replayPackedTemplate template freshOwner
    return ⟨source, parsed, verified, entry, continuation⟩

theorem VerifiedSourceChain.byteHeap_execution {producer template : String}
    (accepted : VerifiedSourceChain producer template) :
    parseSource (tokens producer) = .ok accepted.source ∧
    accepted.verified.value = some accepted.entry.value ∧
    tokensWithDecimals accepted.continuation.instantiated.input =
      (tokensWithDecimals template).map
        (fun token => if token = "@incoming" then toString accepted.entry.value else token) ∧
    ∃ program, RunsOnStorage {} program accepted.continuation.replayed.finished ∧
      accepted.continuation.replayed.final.observations.head? = some accepted.continuation.packed.code ∧
      (∀ {first rest middle}, program = first ++ rest → Runs {} first middle →
        StatefulCore.StateWellFormed middle ∧
          RunsOnStorage middle rest accepted.continuation.replayed.finished) :=
  ⟨accepted.parsed, accepted.continuation.byteHeap_composes⟩

/-- The execution of the producer up to its result read and owner cleanup. -/
structure LiveSourceEntry {source : Source} (verified : Verified source) where
  program : Program
  before : State
  handle : Handle
  value : UInt8
  final : State
  sourceRun : Structured.Executes Env.empty {} verified.mir.code (program ++ verified.mir.cleanup) final
  execution : Core.Runs {} program before
  resultHandle : before.handle verified.mir.result = some handle
  resultByte : before.byte handle.location = some value

def checkLiveSourceEntry {source : Source} (verified : Verified source) :
    Except Error (LiveSourceEntry verified) := do
  match ran : runCode Env.empty {} verified.mir.code with
  | none => throw .coreStuck
  | some (full, final) =>
    let program := full.take (full.length - verified.mir.cleanup.length)
    if split : full = program ++ verified.mir.cleanup then
      let fullRun := (Structured.runCode_correct _ _ _ _ _).mp ran
      match executed : Core.run {} program with
      | none => throw .coreStuck
      | some before =>
        match found : before.handle verified.mir.result with
        | none => throw .resourceConflict
        | some handle =>
          match loaded : before.byte handle.location with
          | none => throw .coreStuck
          | some value =>
            return ⟨program, before, handle, value, final, split ▸ fullRun,
              Core.run_sound executed, found, loaded⟩
    else throw .coreStuck

theorem LiveSourceEntry.source_agreement {source : Source} {verified : Verified source}
    (entry : LiveSourceEntry verified) :
    SequentialGate.BoundaryInvariant
      { SequentialGate.FragmentBoundary.empty with bindings := verified.mir.entryBindings, state := entry.before } ∧
    verified.value = some entry.value ∧
    ∀ {index offset recordName fieldName fields initialValue},
      verified.mir.records[index]? = some (recordName, fields) →
      fields[offset]? = some (fieldName, initialValue) →
      ∃ currentValue : UInt8,
        HeapRepresents entry.before index offset (.int false 8 (Int.ofNat currentValue.toNat)) CoreType.byte := by
  obtain ⟨entered, suffix, final, enteredRun, entryBoundary, _, _, sourceRun, _, _, body, _⟩ := verified.byteHeap_execution
  obtain ⟨steps, before, handle, value, split, ran, extents, _, _, found, read, observed, represented⟩ := body
  have full : entry.program ++ verified.mir.cleanup = verified.mir.entry ++ suffix :=
    congrArg Prod.fst (Option.some.inj (entry.sourceRun.agrees.symm.trans sourceRun.agrees))
  have sameProgram : entry.program = verified.mir.entry ++ steps := by
    rw [split, ← List.append_assoc] at full
    exact List.append_cancel_right full
  have sameBefore : entry.before = before :=
    Option.some.inj ((Core.run_complete entry.execution).symm.trans
      (sameProgram.symm ▸ Core.run_complete (enteredRun.append ran)))
  have sameHandle : entry.handle = handle :=
    Option.some.inj (entry.resultHandle.symm.trans (sameBefore.symm ▸ found))
  have sameValue : entry.value = value := by
    apply Option.some.inj
    rw [← entry.resultByte, sameBefore, sameHandle, read]
  have fixed : entry.before.resources.allocations = entered.resources.allocations := sameBefore.symm ▸ extents
  have machine := entry.execution.onStorage.safe
  have covers (owner : OwnerId) :
      owner ∈ verified.mir.entryBindings.keys ↔ (entry.before.allocation owner).isSome := by
    have sameExtent : entry.before.resources.extent owner = entered.resources.extent owner := by
      simp only [ResourceState.extent, fixed]
    rw [State.resources_extent, State.resources_extent] at sameExtent
    have sameLive := congrArg Option.isSome sameExtent
    simp only [Option.isSome_map] at sameLive
    rw [sameLive]
    exact entryBoundary.1.covers owner
  have boundary : SequentialGate.BoundaryInvariant
      { SequentialGate.FragmentBoundary.empty with bindings := verified.mir.entryBindings, state := entry.before } := by
    refine ⟨⟨entryBoundary.1.names, entryBoundary.1.unique, covers, machine.1⟩, ?_,
      entryBoundary.2.2.1, entryBoundary.2.2.2.1, machine.2.1, machine.2.2⟩
    simp [SequentialGate.FragmentBoundary.empty, SequentialGate.ViewAncestry.Valid]
  refine ⟨boundary, observed.trans (congrArg some sameValue.symm), ?_⟩
  intro _ _ _ _ _ _ record field
  rw [sameBefore]
  exact represented (first := steps) (rest := []) (by simp) ran record field

end Aethel.SourceVerification.TwoRecordReturn

import Aethel.Layout.PackedRecord
import Aethel.Core.CoreSoundness
import Aethel.Core.FunctionSummaries
import Aethel.Layout.Representation
import Aethel.Borrow.ResourceLiveness

namespace Aethel

open Core

/-- All possible caller origins of a result, including alternatives from different branches. -/
abbrev OriginSet := List Origin

def OriginSet.check (origins : OriginSet) (args : List HandleId)
    (state : State) (result : View) : Bool :=
  origins.any fun origin =>
    match origin.resolve args >>= state.handle with
    | none => false
    | some root =>
      decide (root.location = result.location ∧
        (root.mode = .exclusive ∨ result.mode = .shared))

/-- Returned byte authority must match a caller argument's location and may only weaken its mode. -/
def OriginSet.CallerRooted (origins : OriginSet) (args : List HandleId)
    (state : State) (result : View) : Prop :=
  ∃ index id root, .param index ∈ origins ∧ args[index]? = some id ∧
    state.handle id = some root ∧ root.location = result.location ∧
    (root.mode = .exclusive ∨ result.mode = .shared)

theorem OriginSet.check_correct (origins : OriginSet) (args : List HandleId)
    (state : State) (result : View) :
    origins.check args state result = true ↔ origins.CallerRooted args state result := by
  rw [check, List.any_eq_true]
  constructor
  · rintro ⟨origin, member, accepted⟩
    cases origin with
    | global => simp [Origin.resolve] at accepted
    | fresh => simp [Origin.resolve] at accepted
    | param index =>
      cases hArg : args[index]? with
      | none => simp [Origin.resolve, hArg] at accepted
      | some id =>
        cases hRoot : state.handle id with
        | none => simp [Origin.resolve, hArg, hRoot] at accepted
        | some root =>
          simp [Origin.resolve, hArg, hRoot] at accepted
          exact ⟨index, id, root, member, hArg, hRoot, accepted⟩
  · rintro ⟨index, id, root, member, hArg, hRoot, location, mode⟩
    exact ⟨.param index, member, by simp [Origin.resolve, hArg, hRoot, location, mode]⟩

theorem OriginSet.dangling_local_rejected (args : List HandleId) (state : State) (result : View) :
    OriginSet.check [.fresh] args state result = false := rfl

/-- Returns select one parameter along the taken branch. Every leaf retains
its provenance, even if two arguments currently point to the same byte. -/
inductive ViewReturn where
  | argument (origin : Origin)
  | branch (guard : Bool) (yes no : ViewReturn)

def ViewReturn.admitted (origins : OriginSet) : ViewReturn → Bool
  | .argument (.param index) => origins.contains (.param index)
  | .argument .global | .argument .fresh => false
  | .branch _ yes no => yes.admitted origins && no.admitted origins

inductive ViewReturn.Selects : ViewReturn → Origin → Prop where
  | argument : Selects (.argument origin) origin
  | branch_yes : Selects yes origin → Selects (.branch true yes no) origin
  | branch_no : Selects no origin → Selects (.branch false yes no) origin

theorem ViewReturn.admitted_origin {origins : OriginSet} {returned : ViewReturn}
    {origin : Origin} (selected : returned.Selects origin)
    (accepted : returned.admitted origins = true) :
    ∃ index, origin = .param index ∧ origin ∈ origins := by
  induction selected with
  | @argument actual =>
    cases actual with
    | param index => exact ⟨index, rfl, by simpa [admitted] using accepted⟩
    | global => simp [admitted] at accepted
    | fresh => simp [admitted] at accepted
  | branch_yes _ ih =>
    simp only [admitted, Bool.and_eq_true] at accepted
    exact ih accepted.1
  | branch_no _ ih =>
    simp only [admitted, Bool.and_eq_true] at accepted
    exact ih accepted.2

theorem ViewReturn.selected_callerRooted {origins : OriginSet} {returned : ViewReturn}
    {origin : Origin} (selected : returned.Selects origin)
    (accepted : returned.admitted origins = true)
    {args : List HandleId} {id : HandleId} {state : State} {root : Handle} {result : View}
    (resolved : origin.resolve args = some id) (found : state.handle id = some root)
    (location : root.location = result.location)
    (mode : root.mode = .exclusive ∨ result.mode = .shared) :
    origins.CallerRooted args state result := by
  obtain ⟨index, rfl, member⟩ := admitted_origin selected accepted
  exact ⟨index, id, root, member, resolved, found, location, mode⟩

/-- Check each potential result against the actual caller bindings before
executing the branch. This rejects missing handles and authority upgrades. -/
def ViewReturn.checkCaller (origins : OriginSet) (args : List HandleId)
    (state : State) (mode : AccessMode) : ViewReturn → Bool
  | .argument origin =>
    (.argument origin : ViewReturn).admitted origins &&
      match origin.resolve args >>= state.handle with
      | none => false
      | some root => decide (root.mode = .exclusive ∨ mode = .shared)
  | .branch _ yes no => yes.checkCaller origins args state mode &&
      no.checkCaller origins args state mode

theorem ViewReturn.checkCaller_selected {origins : OriginSet} {returned : ViewReturn}
    {origin : Origin} (selected : returned.Selects origin)
    {args : List HandleId} {state : State} {mode : AccessMode}
    (checked : returned.checkCaller origins args state mode = true) :
    ∃ id root, origin.resolve args = some id ∧ state.handle id = some root ∧
      ∀ viewId, origins.CallerRooted args state ⟨viewId, root.location, mode⟩ := by
  induction selected with
  | @argument chosen =>
    simp only [checkCaller, Bool.and_eq_true] at checked
    cases resolved : chosen.resolve args with
    | none => simp [resolved] at checked
    | some id =>
      cases found : state.handle id with
      | none => simp [resolved, found] at checked
      | some root =>
        have modeAllowed : root.mode = .exclusive ∨ mode = .shared := by
          simpa [resolved, found] using checked.2
        exact ⟨id, root, rfl, found, fun viewId =>
          selected_callerRooted (.argument (origin := chosen)) checked.1
            resolved found (result := ⟨viewId, root.location, mode⟩) rfl modeAllowed⟩
  | branch_yes _ ih =>
    simp only [checkCaller, Bool.and_eq_true] at checked
    exact ih checked.1
  | branch_no _ ih =>
    simp only [checkCaller, Bool.and_eq_true] at checked
    exact ih checked.2

def ViewReturn.selectedOrigin : ViewReturn → Origin
  | .argument origin => origin
  | .branch guard yes no => if guard then yes.selectedOrigin else no.selectedOrigin

theorem ViewReturn.selects_selectedOrigin (returned : ViewReturn) :
    returned.Selects returned.selectedOrigin := by
  induction returned with
  | argument origin => exact .argument
  | branch guard yes no yesIH noIH =>
    cases guard
    · exact .branch_no noIH
    · exact .branch_yes yesIH

/-- Resolve the selected caller binding only after checking every return arm. -/
def ViewReturn.resolveChecked (returned : ViewReturn) (origins : OriginSet)
    (args : List HandleId) (state : State) (mode : AccessMode) (viewId : ViewId) :
    Option (Origin × View) := do
  if !returned.checkCaller origins args state mode then none else
    let origin := returned.selectedOrigin
    let id ← origin.resolve args
    let root ← state.handle id
    return (origin, ⟨viewId, root.location, mode⟩)

theorem ViewReturn.resolveChecked_sound (returned : ViewReturn) (origins : OriginSet)
    (args : List HandleId) (state : State) (mode : AccessMode) (viewId : ViewId)
    (checked : returned.checkCaller origins args state mode = true) :
    ∃ view, returned.resolveChecked origins args state mode viewId =
        some (returned.selectedOrigin, view) ∧
      returned.Selects returned.selectedOrigin ∧ origins.CallerRooted args state view := by
  have selected := returned.selects_selectedOrigin
  obtain ⟨id, root, resolved, found, rooted⟩ := checkCaller_selected selected checked
  exact ⟨⟨viewId, root.location, mode⟩,
    by simp [resolveChecked, checked, resolved, found], selected, rooted viewId⟩

/-- Every syntactic return leaf has a declared parameter and a matching
caller handle capable of granting the requested access mode. -/
inductive ViewReturn.CallerContract (origins : OriginSet) (args : List HandleId)
    (state : State) (mode : AccessMode) : ViewReturn → Prop where
  | argument {id : HandleId} : .param index ∈ origins → args[index]? = some id →
      state.handle id = some root → (root.mode = .exclusive ∨ mode = .shared) →
      CallerContract origins args state mode (.argument (.param index))
  | branch {guard : Bool} : CallerContract origins args state mode yes →
      CallerContract origins args state mode no →
      CallerContract origins args state mode (.branch guard yes no)

theorem ViewReturn.checkCaller_correct (origins : OriginSet) (args : List HandleId)
    (state : State) (mode : AccessMode) (returned : ViewReturn) :
    returned.checkCaller origins args state mode = true ↔
      returned.CallerContract origins args state mode := by
  induction returned with
  | argument origin =>
    cases origin with
    | global =>
      constructor
      · simp [checkCaller, admitted]
      · intro contract
        cases contract
    | fresh =>
      constructor
      · simp [checkCaller, admitted]
      · intro contract
        cases contract
    | param index =>
      constructor
      · intro checked
        simp only [checkCaller, Bool.and_eq_true, admitted] at checked
        have declared : .param index ∈ origins := by simpa using checked.1
        cases resolved : args[index]? with
        | none => simp [Origin.resolve, resolved] at checked
        | some id =>
          cases found : state.handle id with
          | none => simp [Origin.resolve, resolved, found] at checked
          | some root =>
            exact .argument declared resolved found
              (by simpa [Origin.resolve, resolved, found] using checked.2)
      · intro contract
        cases contract with
        | argument declared resolved found allowed =>
          simp [checkCaller, admitted, Origin.resolve, declared, resolved, found, allowed]
  | branch guard yes no yesIH noIH =>
    constructor
    · intro checked
      simp only [checkCaller, Bool.and_eq_true] at checked
      exact .branch (yesIH.mp checked.1) (noIH.mp checked.2)
    · intro contract
      cases contract with
      | branch left right =>
        simp [checkCaller, yesIH.mpr left, noIH.mpr right]

theorem ViewReturn.Selects.unique {returned : ViewReturn} {left right : Origin}
    (first : returned.Selects left) (second : returned.Selects right) : left = right := by
  induction first with
  | argument => cases second; rfl
  | branch_yes _ ih => cases second with | branch_yes chosen => exact ih chosen
  | branch_no _ ih => cases second with | branch_no chosen => exact ih chosen

/-- Success requires authority for every possible leaf. The reported origin
and view then refer to the specific caller binding selected by the guard. -/
theorem ViewReturn.resolveChecked_exact (returned : ViewReturn) (origins : OriginSet)
    (args : List HandleId) (state : State) (mode : AccessMode) (viewId : ViewId)
    (origin : Origin) (view : View) :
    returned.resolveChecked origins args state mode viewId = some (origin, view) ↔
      returned.CallerContract origins args state mode ∧ returned.Selects origin ∧
        ∃ id root, origin.resolve args = some id ∧ state.handle id = some root ∧
          view = ⟨viewId, root.location, mode⟩ := by
  constructor
  · intro result
    by_cases checked : returned.checkCaller origins args state mode = true
    · have selected := returned.selects_selectedOrigin
      obtain ⟨id, root, resolved, found, _⟩ := checkCaller_selected selected checked
      simp [resolveChecked, checked, resolved, found] at result
      obtain ⟨rfl, rfl⟩ := result
      exact ⟨(checkCaller_correct _ _ _ _ _).mp checked, selected, id, root, resolved, found, rfl⟩
    · simp [resolveChecked, checked] at result
  · rintro ⟨contract, selected, id, root, resolved, found, rfl⟩
    have checked := (checkCaller_correct _ _ _ _ _).mpr contract
    have chosen := returned.selects_selectedOrigin.unique selected
    simp [resolveChecked, checked, chosen, resolved, found]

end Aethel

namespace Aethel.ScopedCallback

open Core CoreAST Representation

/-- Callback results are owned values, with no constructor for borrowed authority. -/
inductive Result where
  | unit
  | byte (value : UInt8)
  | pair (left right : Result)

inductive Body where
  | ret (result : Result)
  | read (continueWith : UInt8 → Body)
  | write (value : UInt8) (next : Body)

/-- The only authority available to a callback is its scoped view argument. -/
inductive Runs (loan : ViewId) (location : ByteLocation) :
    Body → State → State → Result → Prop where
  | ret : Runs loan location (.ret result) state state result
  | read : state.view loan = some view → view.location = location →
      state.byte location = some value →
      Core.Step state (.readView loan) (state.observe value) →
      Runs loan location (continueWith value) (state.observe value) final result →
      Runs loan location (.read continueWith) state final result
  | write : state.view loan = some view → view.location = location →
      Core.Step state (.writeView loan value) (state.store location value) →
      Runs loan location next (state.store location value) final result →
      Runs loan location (.write value next) state final result

/-- Execute through the machine's checked operations while retaining the
location fixed by the argument binding. -/
def executeBody (loan : ViewId) (location : ByteLocation) :
    Body → State → Option (State × Result)
  | .ret result, state => some (state, result)
  | .read resume, state => do
    let view ← state.view loan
    if view.location != location then none else do
      let value ← state.byte location
      let next ← Core.execute state (.readView loan)
      executeBody loan location (resume value) next
  | .write value resume, state => do
    let view ← state.view loan
    if view.location != location then none else do
      let next ← Core.execute state (.writeView loan value)
      executeBody loan location resume next

theorem Runs.executeBody_complete {loan location body state final result}
    (ran : Runs loan location body state final result) :
    executeBody loan location body state = some (final, result) := by
  induction ran with
  | ret => rfl
  | read found same value step _ ih =>
    simp [executeBody, found, same, value, execute_complete step, ih]
  | write found same step _ ih =>
    simp [executeBody, found, same, execute_complete step, ih]

theorem executeBody_sound {loan location body state final result}
    (executed : executeBody loan location body state = some (final, result)) :
    Runs loan location body state final result := by
  induction body generalizing state with
  | ret value =>
    simp [executeBody] at executed
    obtain ⟨rfl, rfl⟩ := executed
    exact .ret
  | read resume ih =>
    cases found : state.view loan with
    | none => simp [executeBody, found] at executed
    | some view =>
      by_cases same : view.location = location
      · cases byte : state.byte location with
        | none => simp [executeBody, found, byte] at executed
        | some value =>
          cases run : Core.execute state (.readView loan) with
          | none => simp [executeBody, found, byte, run] at executed
          | some next =>
            have step := execute_sound run
            have nextEq : next = state.observe value := by
              cases step with
              | readView actual live _ =>
                cases Option.some.inj (actual.symm.trans found)
                rw [same, byte] at live
                cases live
                rfl
            subst next
            exact .read found same byte step
              (ih value (by simpa [executeBody, found, same, byte, run] using executed))
      · simp [executeBody, found, same] at executed
  | write value resume ih =>
    cases found : state.view loan with
    | none => simp [executeBody, found] at executed
    | some view =>
      by_cases same : view.location = location
      · cases run : Core.execute state (.writeView loan value) with
        | none => simp [executeBody, found, run] at executed
        | some next =>
          have step := execute_sound run
          have nextEq : next = state.store location value := by
            cases step with
            | writeView actual _ _ _ =>
              cases Option.some.inj (actual.symm.trans found)
              rw [same]
          subst next
          exact .write found same step
            (ih (by simpa [executeBody, found, same, run] using executed))
      · simp [executeBody, found, same] at executed

theorem Runs.frame {loan location body state final result}
    (ran : Runs loan location body state final result)
    {owner offset expr ty} (disjoint : owner ≠ location.allocation)
    (rep : HeapRepresents state owner offset expr ty) :
    HeapRepresents final owner offset expr ty := by
  induction ran with
  | ret => exact rep
  | read _ _ _ _ _ ih => exact ih rep
  | write _ _ _ _ ih =>
    exact ih (rep_write_preserves_other _ _ _ _ _ _ _ disjoint rep)

theorem Runs.frame_sibling {loan location body state final result}
    (ran : Runs loan location body state final result)
    {offset expr ty}
    (disjoint : ∀ i, i < (typeSize ty).getD 1 → location.offset ≠ offset + i)
    (rep : HeapRepresents state location.allocation offset expr ty) :
    HeapRepresents final location.allocation offset expr ty := by
  induction ran with
  | ret => exact rep
  | read _ _ _ _ _ ih => exact ih rep
  | write _ _ _ _ ih =>
    exact ih (rep_write_preserves_sibling _ _ _ _ _ _ _ disjoint rep)

theorem Runs.preserves_machine {loan location body state final result}
    (ran : Runs loan location body state final result)
    (owners : state.OwnersValid) (live : state.ReferencesLive)
    (compatible : state.ViewsCompatible) :
    final.OwnersValid ∧ final.ReferencesLive ∧ final.ViewsCompatible := by
  induction ran with
  | ret => exact ⟨owners, live, compatible⟩
  | read _ _ _ step _ ih | write _ _ step _ ih =>
    exact ih (step.owners_valid owners) (step.references_live owners live)
      (step.views_compatible compatible)

/-- Application borrows a caller handle, invokes the supplied callback with the
fresh view, then releases the view before returning an owned result. -/
inductive Applies (callback : Body) (handle : HandleId) (loan : ViewId)
    (mode : AccessMode) : State → State → Result → Prop where
  | invoke : initial.handle handle = some root →
      Core.Step initial (.reserve loan handle mode) entered →
      Runs loan root.location callback entered returned result →
      Core.Step returned (.release loan) final →
      Applies callback handle loan mode initial final result

theorem Applies.sound {callback handle loan mode initial final result}
    (call : Applies callback handle loan mode initial final result)
    (owners : initial.OwnersValid) (live : initial.ReferencesLive)
    (compatible : initial.ViewsCompatible) :
    final.OwnersValid ∧ final.ReferencesLive ∧ final.ViewsCompatible := by
  cases call with
  | invoke _ reserve run release =>
    obtain ⟨owners', live', compatible'⟩ :=
      run.preserves_machine (reserve.owners_valid owners)
        (reserve.references_live owners live) (reserve.views_compatible compatible)
    exact ⟨release.owners_valid owners', release.references_live owners' live',
      release.views_compatible compatible'⟩

theorem Applies.frame {callback handle loan mode initial final result root}
    (call : Applies callback handle loan mode initial final result)
    (found : initial.handle handle = some root)
    {owner offset expr ty} (disjoint : owner ≠ root.location.allocation)
    (rep : HeapRepresents initial owner offset expr ty) :
    HeapRepresents final owner offset expr ty := by
  cases call with
  | invoke found' reserve run release =>
    cases Option.some.inj (found'.symm.trans found)
    cases reserve
    cases release
    exact run.frame disjoint rep

theorem Applies.frame_sibling {callback handle loan mode initial final result root}
    (call : Applies callback handle loan mode initial final result)
    (found : initial.handle handle = some root)
    {offset expr ty}
    (disjoint : ∀ i, i < (typeSize ty).getD 1 → root.location.offset ≠ offset + i)
    (rep : HeapRepresents initial root.location.allocation offset expr ty) :
    HeapRepresents final root.location.allocation offset expr ty := by
  cases call with
  | invoke found' reserve run release =>
    cases Option.some.inj (found'.symm.trans found)
    cases reserve
    cases release
    exact run.frame_sibling disjoint rep

theorem Runs.views_eq {loan location body state final result}
    (ran : Runs loan location body state final result) : final.views = state.views := by
  induction ran with
  | ret => rfl
  | read _ _ _ _ _ ih => exact ih
  | write _ _ _ _ ih => exact ih

theorem Applies.views_eq {callback handle loan mode initial final result}
    (call : Applies callback handle loan mode initial final result) :
    final.views = initial.views := by
  cases call with
  | invoke _ reserve run release =>
    cases reserve with
    | reserve fresh _ _ _ _ =>
      cases release
      simp [State.removeView, run.views_eq, State.addView]
      intro view mem
      have absent := List.find?_eq_none.mp fresh view mem
      simpa using absent

theorem Runs.extent_eq {loan location body state final result}
    (ran : Runs loan location body state final result) (owner : OwnerId) :
    final.resources.extent owner = state.resources.extent owner := by
  induction ran with
  | ret => rfl
  | read _ _ _ _ _ ih => exact ih
  | write _ _ _ _ ih => simpa using ih

theorem Applies.allocation_isSome_eq {callback handle loan mode initial final result}
    (call : Applies callback handle loan mode initial final result) (owner : OwnerId) :
    (final.allocation owner).isSome = (initial.allocation owner).isSome := by
  cases call with
  | invoke _ reserve run release =>
    cases reserve
    cases release
    have extent := congrArg Option.isSome (run.extent_eq owner)
    simpa [State.resources_extent, State.allocation, State.addView, State.removeView] using extent

theorem Applies.released {callback handle loan mode initial final result}
    (call : Applies callback handle loan mode initial final result) :
    final.view loan = none := by
  cases call with
  | invoke _ _ _ release =>
    cases release
    simp [State.view, State.removeView, List.find?_eq_none]

end Aethel.ScopedCallback

namespace Aethel.ScopedCallback.Packed

open AutomaticLayout

/-- Packed callbacks consume and produce field codes through a single scope.
The result is owned, even when the code read by the body describes an aggregate. -/
inductive Body where
  | ret (result : Result)
  | read (path : List Nat) (resume : Nat → Body)
  | write (path : List Nat) (code : Nat) (resume : Body)

def execute {record : PackedRecord abi schema} (id : Nat) :
    Body → record.Memory → Option (record.Memory × Result)
  | .ret result, memory => some (memory, result)
  | .read path resume, memory => do
    let code ← memory.readInScope id path
    execute id (resume code) memory
  | .write path code resume, memory => do
    let next ← memory.writeInScope id path code
    execute id resume next

inductive Runs (record : PackedRecord abi schema) :
    Body → Image record.layout.size → Image record.layout.size → Result → Prop where
  | ret : Runs record (.ret value) image image value
  | read : record.readImage before path = some code →
      Runs record (resume code) before after result →
      Runs record (.read path resume) before after result
  | write : record.writeImage before path code = some updated →
      Runs record resume updated after result →
      Runs record (.write path code resume) before after result

theorem execute_refines {record : PackedRecord abi schema} {id : Nat} {body : Body}
    {memory final : record.Memory} {result : Result} {before : Image record.layout.size}
    (represented : before.InAllocation record.owner memory.heap)
    (executed : execute id body memory = some (final, result)) :
    ∃ after, Runs record body before after result ∧
      after.InAllocation record.owner final.heap ∧ final.authority = memory.authority := by
  induction body generalizing memory before with
  | ret value =>
    simp [execute] at executed
    obtain ⟨rfl, rfl⟩ := executed
    exact ⟨before, .ret, represented, rfl⟩
  | read path resume ih =>
    obtain ⟨code, read, continuation⟩ := Option.bind_eq_some_iff.mp executed
    obtain ⟨after, ran, rep, authority⟩ := ih code represented continuation
    exact ⟨after, .read (memory.readInScope_on_image represented read) ran, rep, authority⟩
  | write path code resume ih =>
    obtain ⟨next, write, continuation⟩ := Option.bind_eq_some_iff.mp executed
    obtain ⟨updated, imageWrite, updatedRep⟩ :=
      memory.writeInScope_on_image represented write
    obtain ⟨after, ran, rep, authority⟩ := ih updatedRep continuation
    exact ⟨after, .write imageWrite ran, rep,
      authority.trans (memory.writeInScope_preserves_authority write)⟩

/-- A frame clause excludes writes to the given declaration path on every
continuation, independently of the values read by the callback. -/
def Body.Frames (other : List Nat) : Body → Prop
  | .ret _ => True
  | .read _ resume => ∀ code, (resume code).Frames other
  | .write path _ resume => path ≠ other ∧ resume.Frames other

theorem Runs.frame {record : PackedRecord abi schema} {body before after result}
    (ran : Runs record body before after result) {other : List Nat}
    (frames : body.Frames other) :
    record.readImage after other = record.readImage before other := by
  induction ran with
  | ret => rfl
  | read _ _ ih => exact ih (frames _)
  | write written _ ih => exact (ih frames.2).trans (record.writeImage_frame written frames.1)

def apply {record : PackedRecord abi schema} (memory : record.Memory)
    (path : List Nat) (mode : Core.AccessMode) (callback : Body) :
    Option (record.Memory × Result) := do
  let (loan, entered) ← memory.openScope path mode
  let (returned, result) ← execute loan callback entered
  let final ← returned.closeScope loan
  return (final, result)

theorem apply_refines {record : PackedRecord abi schema} {path : List Nat}
    {mode : Core.AccessMode} {callback : Body}
    {memory final : record.Memory} {result : Result} {before : Image record.layout.size}
    (represented : before.InAllocation record.owner memory.heap)
    (applied : apply memory path mode callback = some (final, result)) :
    ∃ loan entered after,
      memory.openScope path mode = some (loan, entered) ∧
      Runs record callback before after result ∧ after.InAllocation record.owner final.heap ∧
      final.scopeActive loan = false := by
  obtain ⟨⟨loan, entered⟩, opened, invoked⟩ := Option.bind_eq_some_iff.mp applied
  obtain ⟨⟨returned, value⟩, executed, released⟩ := Option.bind_eq_some_iff.mp invoked
  obtain ⟨closedMemory, closed, equal⟩ := Option.bind_eq_some_iff.mp released
  cases equal
  obtain ⟨after, ran, rep, _⟩ :=
    execute_refines (represented.of_allocations (memory.openScope_allocations opened)) executed
  exact ⟨loan, entered, after, opened, ran,
    rep.of_allocations (returned.closeScope_allocations closed), returned.closeScope_inactive closed⟩

end Aethel.ScopedCallback.Packed

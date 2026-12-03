import Aethel.Layout.DynamicMemory

namespace Aethel.BindingOwnership

open Core

/-- The owning part of a value. A sequence encodes the ordered fields, elements
or captures in an aggregate. Only the selected variant contributes a payload. -/
inductive Shape where
  | empty
  | allocation (key : OwnerId)
  | seq (head tail : Shape)
  | record (fields : Shape)
  | variant (tag : Nat) (payload : Shape)
  | collection (backing : OwnerId) (elements : Shape)
  | once (captures : Shape)
  deriving Repr, DecidableEq

def Shape.keys : Shape → List OwnerId
  | .empty => []
  | .allocation key => [key]
  | .seq head tail => head.keys ++ tail.keys
  | .record fields | .variant _ fields | .once fields => fields.keys
  | .collection backing elements => backing :: elements.keys

abbrev Bindings := List (String × Shape)

def Bindings.names (bindings : Bindings) := bindings.map Prod.fst

def Bindings.keys (bindings : Bindings) := bindings.flatMap (fun binding => binding.2.keys)

/-- Each binding and each owned leaf occurs exactly once. Together, the
binding footprints cover exactly the live allocations in the byte machine. -/
structure Valid (bindings : Bindings) (state : State) : Prop where
  names : bindings.names.Nodup
  unique : bindings.keys.Nodup
  covers : ∀ key, key ∈ bindings.keys ↔ (state.allocation key).isSome
  issued : state.OwnersValid

theorem empty_valid : Valid [] {} := by
  exact ⟨by decide, by decide, fun _ => by simp [Bindings.keys, State.allocation], State.empty_owners_valid⟩

/-- Select the binding and leave its siblings available for the next operation. -/
def takeBinding (name : String) : Bindings → Option (Shape × Bindings)
  | [] => none
  | (other, value) :: rest =>
    if other = name then some (value, rest) else
      (takeBinding name rest).map fun (found, remaining) => (found, (other, value) :: remaining)

theorem takeBinding_perm {bindings rest : Bindings} {name : String} {value : Shape}
    (taken : takeBinding name bindings = some (value, rest)) :
    bindings.Perm ((name, value) :: rest) := by
  induction bindings generalizing rest with
  | nil => simp [takeBinding] at taken
  | cons entry tail ih =>
    obtain ⟨other, content⟩ := entry
    simp only [takeBinding] at taken
    split at taken
    · grind
    · obtain ⟨⟨_, _⟩, found, eq⟩ := Option.map_eq_some_iff.mp taken
      cases eq
      exact ((ih found).cons _).trans (.swap _ _ _)

theorem Valid.perm {before after : Bindings} {state : State}
    (valid : Valid before state) (perm : before.Perm after) : Valid after state := by
  have names := perm.map Prod.fst
  have keys := perm.flatMap_right (fun e => e.2.keys)
  exact ⟨names.nodup_iff.mp valid.names, keys.nodup_iff.mp valid.unique,
    fun key => keys.mem_iff.symm.trans (valid.covers key), valid.issued⟩

/-- Moving to a parameter or return binding transfers the entire shape.
Entering a one-shot closure consumes its binding and transfers its captures. -/
inductive Transfer where
  | move
  | captureOnce
  | enterOnce
  deriving Repr, DecidableEq

def Transfer.output : Transfer → Shape → Option Shape
  | .move, value => some value
  | .captureOnce, value => some (.once value)
  | .enterOnce, .once captures => some captures
  | .enterOnce, _ => none

inductive Transfers : Transfer → Shape → Shape → Prop where
  | move : Transfers .move value value
  | captureOnce : Transfers .captureOnce value (.once value)
  | enterOnce : Transfers .enterOnce (.once captures) captures

theorem Transfer.output_correct {mode : Transfer} {source dest : Shape} :
    mode.output source = some dest ↔ Transfers mode source dest := by
  constructor
  · cases mode <;> cases source <;> simp [Transfer.output] <;> rintro rfl <;> constructor
  · intro h
    cases h <;> rfl

theorem Transfers.keys {mode : Transfer} {source dest : Shape} (h : Transfers mode source dest) :
    dest.keys = source.keys := by cases h <;> rfl

def checkTransfer (resources : ResourceState) (bindings : Bindings) (mode : Transfer)
    (source dest : String) : Option Bindings := do
  let (value, rest) ← takeBinding source bindings
  let output ← mode.output value
  if dest ∉ bindings.names ∧ (∀ key ∈ value.keys, resources.authorityState.Unreserved key) then
    some ((dest, output) :: rest)
  else none

structure Transferred (state : State) (bindings : Bindings) (mode : Transfer)
    (source dest : String) (after : Bindings) : Prop where
  fresh : dest ∉ bindings.names
  moved : ∃ value output rest, bindings.Perm ((source, value) :: rest) ∧
    Transfers mode value output ∧ (∀ key ∈ value.keys, state.Unreserved key) ∧
    after = (dest, output) :: rest

theorem checkTransfer_sound {state : State} {bindings after : Bindings} {mode : Transfer}
    {source dest : String}
    (checked : checkTransfer state.resources bindings mode source dest = some after) :
    Transferred state bindings mode source dest after := by
  simp only [checkTransfer, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨⟨value, rest⟩, taken, output, out, gate⟩ := checked
  obtain ⟨⟨fresh, unreserved⟩, eq⟩ := Option.ite_none_right_eq_some.mp gate
  exact ⟨fresh, value, output, rest, takeBinding_perm taken, Transfer.output_correct.mp out,
    unreserved, Option.some.inj eq.symm⟩

theorem Transferred.preserves {state : State} {bindings after : Bindings} {mode : Transfer}
    {source dest : String} (step : Transferred state bindings mode source dest after)
    (valid : Valid bindings state) : Valid after state ∧ source ∉ after.names := by
  obtain ⟨fresh, value, output, rest, perm, transfer, _, rfl⟩ := step
  have before := valid.perm perm
  have oldNames := (perm.map Prod.fst).mem_iff (a := dest)
  have destFresh : dest ∉ source :: Bindings.names rest := fun mem => fresh (oldNames.mpr mem)
  have sourceFresh := (List.nodup_cons.mp before.names).1
  refine ⟨⟨?_, ?_, ?_, valid.issued⟩, ?_⟩
  · exact List.nodup_cons.mpr ⟨fun mem => destFresh (.tail _ mem), (List.nodup_cons.mp before.names).2⟩
  · simpa [Bindings.keys, transfer.keys] using before.unique
  · simpa [Bindings.keys, transfer.keys] using before.covers
  · simp only [Bindings.names, List.map_cons, List.mem_cons] at *
    grind

def destructions (keys : List OwnerId) : Program := keys.map Instruction.destroy

def retire (state : State) : List OwnerId → State
  | [] => state
  | key :: rest => retire (state.removeOwner key) rest

theorem retire_allocation (state : State) (keys : List OwnerId) (key : OwnerId) :
    (retire state keys).allocation key = if key ∈ keys then none else state.allocation key := by
  induction keys generalizing state with
  | nil => simp [retire]
  | cons head tail ih =>
    by_cases mem : key ∈ tail <;> by_cases same : key = head <;>
      simp_all [retire, State.removeOwner_allocation, Representation.State.removeOwner_allocation_other]

private theorem removeOwner_unreserved (state : State) (head key : OwnerId) :
    (state.removeOwner head).Unreserved key ↔ state.Unreserved key := Iff.rfl

theorem retire_runs_iff (state : State) (keys : List OwnerId) :
    Runs state (destructions keys) (retire state keys) ↔
      keys.Nodup ∧ ∀ key ∈ keys, (state.allocation key).isSome ∧ state.Unreserved key := by
  induction keys generalizing state with
  | nil => simp [destructions, retire, Runs.nil]
  | cons head tail ih =>
    constructor
    · intro ran
      cases ran with
      | cons first rest =>
        cases first with
        | destroy live allowed =>
          obtain ⟨unique, ready⟩ := (ih _).mp rest
          have fresh : head ∉ tail := fun mem => by
            simpa [State.removeOwner_allocation] using (ready head mem).1
          refine ⟨List.nodup_cons.mpr ⟨fresh, unique⟩, ?_⟩
          intro key member
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨by simp [live], allowed⟩
          · have ne : key ≠ head := fun eq => fresh (eq ▸ later)
            simpa [Representation.State.removeOwner_allocation_other _ _ _ ne, removeOwner_unreserved] using ready key later
    · rintro ⟨unique, ready⟩
      have headReady := ready head List.mem_cons_self
      obtain ⟨allocation, found⟩ := Option.isSome_iff_exists.mp headReady.1
      apply Runs.cons (.destroy found headReady.2)
      apply (ih _).mpr
      refine ⟨(List.nodup_cons.mp unique).2, ?_⟩
      intro key later
      have ne : key ≠ head := fun eq => (List.nodup_cons.mp unique).1 (eq ▸ later)
      simpa [Representation.State.removeOwner_allocation_other _ _ _ ne, removeOwner_unreserved] using
        ready key (List.mem_cons_of_mem _ later)

theorem destructions_result {state final : State} {keys : List OwnerId}
    (ran : Runs state (destructions keys) final) : final = retire state keys := by
  induction keys generalizing state with
  | nil => cases ran; rfl
  | cons head tail ih =>
    cases ran with
    | cons first rest => cases first; exact ih rest

def checkDrop (resources : ResourceState) (bindings : Bindings) (name : String) :
    Option (Bindings × ResourceState) := do
  let (value, rest) ← takeBinding name bindings
  let next ← checkResources resources (destructions value.keys)
  return (rest, next)

structure Dropped (before : State) (bindings : Bindings) (name : String)
    (after : State) (rest : Bindings) : Prop where
  released : ∃ value, bindings.Perm ((name, value) :: rest) ∧
    Runs before (destructions value.keys) after

theorem checkDrop_sound {state : State} {bindings rest : Bindings} {name : String}
    {resources : ResourceState} (checked : checkDrop state.resources bindings name = some (rest, resources)) :
    ∃ final, Dropped state bindings name final rest ∧ final.resources = resources := by
  simp only [checkDrop, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at checked
  obtain ⟨⟨value, remaining⟩, taken, _, traced, eq⟩ := checked
  cases eq
  rw [checkResources_correct, Option.map_eq_some_iff] at traced
  obtain ⟨final, ran, rfl⟩ := traced
  exact ⟨final, ⟨value, takeBinding_perm taken, run_sound ran⟩, rfl⟩

theorem Dropped.preserves {state final : State} {bindings rest : Bindings} {name : String}
    (step : Dropped state bindings name final rest) (valid : Valid bindings state) :
    Valid rest final ∧ name ∉ rest.names := by
  obtain ⟨value, perm, ran⟩ := step.released
  have before := valid.perm perm
  have keys : (value.keys ++ rest.keys).Nodup := before.unique
  obtain ⟨_, tailUnique, disjoint⟩ := List.pairwise_append.mp keys
  have endState := destructions_result ran
  refine ⟨⟨(List.nodup_cons.mp before.names).2, tailUnique, ?_, ran.owners_valid valid.issued⟩,
    (List.nodup_cons.mp before.names).1⟩
  intro key
  rw [endState, retire_allocation]
  have covers := before.covers key
  change key ∈ value.keys ++ rest.keys ↔ _ at covers
  by_cases member : key ∈ value.keys
  · have absent : key ∉ rest.keys := fun tail => disjoint key member key tail rfl
    simp [member, absent]
  · simpa [member] using covers

/-- A successful drop destroys exactly its footprint, leaves all sibling
allocations byte-for-byte intact and prevents an immediate second destruction. -/
theorem Dropped.effects {state final : State} {bindings rest : Bindings} {name : String}
    (step : Dropped state bindings name final rest) :
    ∃ value, bindings.Perm ((name, value) :: rest) ∧ value.keys.Nodup ∧
      (∀ key ∈ value.keys, final.allocation key = none ∧ ¬ ∃ next, Step final (.destroy key) next) ∧
      (∀ key ∉ value.keys, final.allocation key = state.allocation key) := by
  obtain ⟨value, perm, ran⟩ := step.released
  have result := destructions_result ran
  have ready := (retire_runs_iff state value.keys).mp (result ▸ ran)
  refine ⟨value, perm, ready.1, ?_, ?_⟩
  · intro key member
    have dead : final.allocation key = none := by rw [result, retire_allocation, ite_eq_left member]
    refine ⟨dead, ?_⟩
    rintro ⟨_, destroy⟩
    cases destroy with
    | destroy live _ => simp [dead] at live
  · intro key absent
    rw [result, retire_allocation, ite_eq_right absent]

end Aethel.BindingOwnership

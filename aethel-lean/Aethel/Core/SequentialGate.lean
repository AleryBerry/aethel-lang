import Aethel.Source.SourceOwnership
import Aethel.Source.SourceCollection
import Aethel.Source.SourceVerification
import Aethel.Layout.PackedMIR
import Aethel.Borrow.CapturedIndex

/-!
# Sequential Gate: Fragment-Boundary Machine Invariant

Connects source-level owners (`BindingOwnership.Valid`), view ancestry
(`ViewAncestry.Valid`), captured indices (`CapturedFacts.Valid`), and
allocation/payload generations (`GenerationState.Valid`) to the unified
byte-machine invariant (`Core.State.OwnersValid ∧ ReferencesLive ∧ ViewsCompatible`)
at fragment boundaries and across composed execution prefixes.
-/

namespace Aethel.SequentialGate

open Core
open Aethel
open Aethel.Functional
open Aethel.Structured
open Aethel.CacheLayout
open Aethel.AutomaticLayout

/-- Tracks active and suspended view identities across reborrow boundaries. -/
structure ViewAncestry where
  active : List ViewId := []
  suspended : List ViewId := []
  deriving Repr, DecidableEq

/-- Active and suspended views are disjoint, duplicate-free, and live in `state.views`. -/
def ViewAncestry.Valid (ancestry : ViewAncestry) (state : Core.State) : Prop :=
  ancestry.active.Nodup ∧
  ancestry.suspended.Nodup ∧
  (∀ id ∈ ancestry.active, id ∉ ancestry.suspended) ∧
  (∀ id ∈ ancestry.active, (state.view id).isSome) ∧
  (∀ id ∈ ancestry.suspended, (state.view id).isSome)

theorem ViewAncestry.empty_valid : ViewAncestry.Valid {} {} := by
  simp [Valid]

/-- Reborrowing suspends the parent view and activates the fresh child view. -/
def ViewAncestry.reborrow (ancestry : ViewAncestry) (parent child : ViewId) : ViewAncestry :=
  ⟨child :: ancestry.active.filter (· != parent),
   parent :: ancestry.suspended.filter (· != child)⟩

theorem ViewAncestry.reborrow_valid {ancestry : ViewAncestry} {state : Core.State}
    {parent child : ViewId} (valid : ancestry.Valid state)
    (parentActive : parent ∈ ancestry.active)
    (childFreshActive : child ∉ ancestry.active)
    (childFreshSuspended : child ∉ ancestry.suspended)
    (childLive : (state.view child).isSome) :
    (ancestry.reborrow parent child).Valid state := by
  obtain ⟨actNodup, suspNodup, disj, actLive, suspLive⟩ := valid
  have parentNotSusp : parent ∉ ancestry.suspended := disj parent parentActive
  have childNeParent : child ≠ parent := fun eq => childFreshActive (eq ▸ parentActive)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨?_, List.Pairwise.filter _ actNodup⟩
    intro mem
    exact childFreshActive (List.mem_filter.mp mem).1
  · refine List.nodup_cons.mpr ⟨?_, List.Pairwise.filter _ suspNodup⟩
    intro mem
    exact parentNotSusp (List.mem_filter.mp mem).1
  · intro id memAct memSusp
    simp only [reborrow, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at memAct memSusp
    rcases memAct with rfl | ⟨inAct, neParent⟩
    · rcases memSusp with eq | ⟨inSusp, _⟩
      · exact childNeParent eq
      · exact childFreshSuspended inSusp
    · rcases memSusp with eq | ⟨inSusp, _⟩
      · exact neParent eq
      · exact disj id inAct inSusp
  · intro id memAct
    simp only [reborrow, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at memAct
    rcases memAct with rfl | ⟨inAct, _⟩
    · exact childLive
    · exact actLive id inAct
  · intro id memSusp
    simp only [reborrow, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at memSusp
    rcases memSusp with eq | ⟨inSusp, _⟩
    · exact eq ▸ actLive parent parentActive
    · exact suspLive id inSusp

/-- Restoring after a child reborrow ends returns `parent` to `active` and drops `child`. -/
def ViewAncestry.restore (ancestry : ViewAncestry) (parent child : ViewId) : ViewAncestry :=
  ⟨parent :: ancestry.active.filter (· != child),
   ancestry.suspended.filter (· != parent)⟩

theorem ViewAncestry.restore_valid {ancestry : ViewAncestry} {state : Core.State}
    {parent child : ViewId} (valid : ancestry.Valid state)
    (parentSuspended : parent ∈ ancestry.suspended) :
    (ancestry.restore parent child).Valid state := by
  obtain ⟨actNodup, suspNodup, disj, actLive, suspLive⟩ := valid
  have parentNotAct : parent ∉ ancestry.active := fun mem => disj parent mem parentSuspended
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨?_, List.Pairwise.filter _ actNodup⟩
    intro mem
    exact parentNotAct (List.mem_filter.mp mem).1
  · exact List.Pairwise.filter _ suspNodup
  · intro id memAct memSusp
    simp only [restore, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at memAct memSusp
    rcases memAct with eq | ⟨inAct, _⟩
    · exact memSusp.2 eq
    · exact disj id inAct memSusp.1
  · intro id memAct
    simp only [restore, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at memAct
    rcases memAct with eq | ⟨inAct, _⟩
    · exact eq ▸ suspLive parent parentSuspended
    · exact actLive id inAct
  · intro id memSusp
    exact suspLive id (List.mem_filter.mp memSusp).1

/-- Captured generation witness for a logical payload path. -/
structure PayloadGeneration where
  path : List Nat
  generation : Nat
  deriving Repr, DecidableEq

def PayloadGeneration.ofRef {abi : TargetIntegerABI} {schema : PackedSchema}
    {record : PackedRecord abi schema} (ref : record.PayloadRef) : PayloadGeneration :=
  ⟨ref.path, ref.generation⟩

/-- Allocation and logical payload generation state at a fragment boundary. -/
structure GenerationState where
  pathGen : List Nat → Nat := fun _ => 0
  livePayloads : List PayloadGeneration := []

def GenerationState.Valid (gens : GenerationState) : Prop :=
  ∀ ref ∈ gens.livePayloads, ref.generation = gens.pathGen ref.path

theorem GenerationState.empty_valid : GenerationState.Valid {} := by
  intro _ mem
  cases mem

/-- Writing a path increments its generation and retires stale payload captures at that path. -/
def GenerationState.bump (gens : GenerationState) (writtenPath : List Nat) : GenerationState :=
  { pathGen := fun key => if key = writtenPath then gens.pathGen key + 1 else gens.pathGen key
    livePayloads := gens.livePayloads.filter fun ref => ref.path != writtenPath }

theorem GenerationState.bump_valid {gens : GenerationState} (valid : gens.Valid)
    (writtenPath : List Nat) : (gens.bump writtenPath).Valid := by
  intro ref mem
  simp only [bump, List.mem_filter, bne_iff_ne, ne_eq] at mem
  have eq := valid ref mem.1
  simpa [bump, mem.2] using eq

/-- Unified sequential fragment-boundary state connecting source-level owners,
view ancestry, captured indices, and allocation generations to `Core.State`. -/
structure FragmentBoundary where
  bindings : BindingOwnership.Bindings := []
  ancestry : ViewAncestry := {}
  capturedCtx : List Ty
  capturedEnv : Env capturedCtx
  capturedFacts : CapturedFacts capturedCtx := {}
  generations : GenerationState := {}
  state : Core.State := {}

def FragmentBoundary.empty : FragmentBoundary :=
  { capturedCtx := [], capturedEnv := Env.empty }

/-- The single fragment-boundary invariant required for sequential composition. -/
def BoundaryInvariant (b : FragmentBoundary) : Prop :=
  BindingOwnership.Valid b.bindings b.state ∧
  b.ancestry.Valid b.state ∧
  b.capturedFacts.Valid b.capturedEnv ∧
  b.generations.Valid ∧
  b.state.ReferencesLive ∧
  b.state.ViewsCompatible

theorem BoundaryInvariant.empty : BoundaryInvariant FragmentBoundary.empty :=
  ⟨BindingOwnership.empty_valid,
   ViewAncestry.empty_valid,
   CapturedFacts.empty_valid Env.empty,
   GenerationState.empty_valid,
   Core.State.empty_references_live,
   Core.State.empty_views_compatible⟩

/-- Every valid fragment boundary satisfies the byte-machine invariant
`OwnersValid ∧ ReferencesLive ∧ ViewsCompatible`. -/
theorem BoundaryInvariant.machine_invariant {b : FragmentBoundary}
    (inv : BoundaryInvariant b) :
    b.state.OwnersValid ∧ b.state.ReferencesLive ∧ b.state.ViewsCompatible :=
  ⟨inv.1.issued, inv.2.2.2.2.1, inv.2.2.2.2.2⟩

/-- Any reachable prefix of a composed trace starting from a valid fragment boundary
preserves the byte-machine invariant and can still complete to the exit state. -/
theorem BoundaryInvariant.prefix_safe {entry : FragmentBoundary} {first rest : Program}
    {middle exitState : Core.State}
    (inv : BoundaryInvariant entry)
    (traced : Core.RunsOnStorage entry.state (first ++ rest) exitState)
    (reached : Core.Runs entry.state first middle) :
    Core.RunsOnStorage middle rest exitState ∧
      middle.OwnersValid ∧ middle.ReferencesLive ∧ middle.ViewsCompatible := by
  have m := inv.machine_invariant
  exact Core.RunsOnStorage.continue_prefix traced reached m.1 m.2.1 m.2.2

/-- Composing a fragment trace with updated source-level owners, view ancestry,
captured index facts, and payload generations preserves `BoundaryInvariant` at the
exit boundary and machine safety at every intermediate prefix. -/
theorem BoundaryInvariant.compose_fragment {entry exitBoundary : FragmentBoundary}
    {program : Program}
    (entryInv : BoundaryInvariant entry)
    (traced : Core.RunsOnStorage entry.state program exitBoundary.state)
    (ownersExit : BindingOwnership.Valid exitBoundary.bindings exitBoundary.state)
    (ancestryExit : exitBoundary.ancestry.Valid exitBoundary.state)
    (capturedExit : exitBoundary.capturedFacts.Valid exitBoundary.capturedEnv)
    (gensExit : exitBoundary.generations.Valid) :
    BoundaryInvariant exitBoundary ∧
      (∀ {first rest : Program} {middle : Core.State},
        program = first ++ rest →
        Core.Runs entry.state first middle →
        Core.RunsOnStorage middle rest exitBoundary.state ∧
          middle.OwnersValid ∧ middle.ReferencesLive ∧ middle.ViewsCompatible) := by
  have exitMachine := Core.RunsOnStorage.prefix_safe_from
    (first := program) (rest := []) (by simpa using traced)
    entryInv.machine_invariant.1 entryInv.machine_invariant.2.1 entryInv.machine_invariant.2.2
  obtain ⟨_, ran, restStorage, _, liveExit, compatExit⟩ := exitMachine
  obtain ⟨_, restRan, same⟩ := restStorage
  cases restRan
  have exitStateWf : exitBoundary.state.ReferencesLive ∧ exitBoundary.state.ViewsCompatible := by
    change exitBoundary.state.withoutObservations.ReferencesLive ∧
      exitBoundary.state.withoutObservations.ViewsCompatible
    rw [← same]
    exact ⟨liveExit, compatExit⟩
  refine ⟨⟨ownersExit, ancestryExit, capturedExit, gensExit, exitStateWf.1, exitStateWf.2⟩, ?_⟩
  intro first rest middle cut reached
  subst cut
  exact entryInv.prefix_safe traced reached

theorem BoundaryInvariant.reborrow {b : FragmentBoundary} (inv : BoundaryInvariant b)
    {parent child : ViewId}
    (parentActive : parent ∈ b.ancestry.active)
    (childFreshActive : child ∉ b.ancestry.active)
    (childFreshSuspended : child ∉ b.ancestry.suspended)
    (childLive : (b.state.view child).isSome) :
    BoundaryInvariant { b with ancestry := b.ancestry.reborrow parent child } :=
  ⟨inv.1,
   ViewAncestry.reborrow_valid inv.2.1 parentActive childFreshActive childFreshSuspended childLive,
   inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2⟩

theorem BoundaryInvariant.restore_reborrow {b : FragmentBoundary} (inv : BoundaryInvariant b)
    {parent child : ViewId} (parentSuspended : parent ∈ b.ancestry.suspended) :
    BoundaryInvariant { b with ancestry := b.ancestry.restore parent child } :=
  ⟨inv.1, ViewAncestry.restore_valid inv.2.1 parentSuspended,
   inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2⟩

theorem BoundaryInvariant.learn_captured {b : FragmentBoundary} (inv : BoundaryInvariant b)
    {condition : Term b.capturedCtx .bool} {result : Bool}
    (observed : condition.eval b.capturedEnv = result) :
    BoundaryInvariant { b with capturedFacts := b.capturedFacts.learn condition result } :=
  ⟨inv.1, inv.2.1, inv.2.2.1.learn observed, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2⟩

theorem BoundaryInvariant.join_captured_left {b : FragmentBoundary} (inv : BoundaryInvariant b)
    (right : CapturedFacts b.capturedCtx) :
    BoundaryInvariant { b with capturedFacts := b.capturedFacts.join right } :=
  ⟨inv.1, inv.2.1, CapturedFacts.join_valid_left inv.2.2.1,
   inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2⟩

theorem BoundaryInvariant.join_captured_right {b : FragmentBoundary} (inv : BoundaryInvariant b)
    (left : CapturedFacts b.capturedCtx) :
    BoundaryInvariant { b with capturedFacts := left.join b.capturedFacts } :=
  ⟨inv.1, inv.2.1, CapturedFacts.join_valid_right inv.2.2.1,
   inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2⟩

theorem BoundaryInvariant.bump_generation {b : FragmentBoundary} (inv : BoundaryInvariant b)
    (writtenPath : List Nat) :
    BoundaryInvariant { b with generations := b.generations.bump writtenPath } :=
  ⟨inv.1, inv.2.1, inv.2.2.1, GenerationState.bump_valid inv.2.2.2.1 writtenPath,
   inv.2.2.2.2.1, inv.2.2.2.2.2⟩

/-- Source-level ownership fragment (`SourceOwnership.Verified`) satisfies `BoundaryInvariant`
at entry and exit, and preserves the machine invariant at every reachable prefix. -/
theorem ownership_verified_boundary {input : String} (accepted : SourceOwnership.Verified input) :
    BindingOwnership.Valid accepted.context.bindings accepted.state ∧
    BindingOwnership.Valid accepted.final.bindings accepted.finish ∧
    (∀ {first rest : Program},
      first ++ rest = (accepted.programs ++ accepted.cleanupCode).flatten →
      ∃ middle, Core.Runs {} first middle ∧ Core.Runs middle rest accepted.finish ∧
        middle.OwnersValid ∧ middle.ReferencesLive ∧ middle.ViewsCompatible) :=
  ⟨accepted.ownership.1, accepted.ownership.2, fun cut => accepted.prefix_safe cut⟩

/-- Source-level collection fragment (`SourceVerification.VerifiedCollection`) preserves the
machine invariant at every reachable execution prefix. -/
theorem collection_verified_boundary {input : String}
    (verified : SourceVerification.VerifiedCollection input)
    {first rest : Program} {final : Core.State}
    (ran : Structured.Executes Env.empty {} verified.lowered (first ++ rest) final) :
    ∃ middle, Core.Runs {} first middle ∧ Core.Runs middle rest final ∧ final.views = [] ∧
      middle.OwnersValid ∧ middle.ReferencesLive ∧ middle.ViewsCompatible :=
  verified.prefix_safe ran

/-- Source-level record fragment (`SourceVerification.Verified`) preserves the
machine invariant at every reachable execution prefix. -/
theorem record_verified_boundary {input : String}
    (accepted : SourceVerification.Verified input)
    {first rest : Program} {final : Core.State}
    (ran : Structured.Executes Env.empty {} accepted.mir.code (first ++ rest) final) :
    ∃ middle, Core.Runs {} first middle ∧ Core.Runs middle rest final ∧ final.views = [] ∧
      middle.OwnersValid ∧ middle.ReferencesLive ∧ middle.ViewsCompatible :=
  accepted.prefix_safe ran

/-- Packed MIR fragment (`PackedMIR.Accepted`) preserves the machine invariant at every
reachable prefix of its extracted kernel program. -/
theorem packed_mir_boundary {mir : PackedMIR.Module} (accepted : PackedMIR.Accepted mir)
    {first rest : Program} {middle : Core.State}
    (checked : accepted.checkKernelProgram (first ++ rest) = true)
    (reached : Core.Runs {} first middle) :
    Core.RunsOnStorage middle rest accepted.dropped ∧
      middle.OwnersValid ∧ middle.ReferencesLive ∧ middle.ViewsCompatible :=
  accepted.checkKernelProgram_prefix_safe checked reached

end Aethel.SequentialGate

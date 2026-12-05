import Aethel.Core.EffectfulHigherOrder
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

/-- A fragment supplies its actual byte trace and transports the source
representation and boundary metadata. Composition shares the same handoff
boundary on both sides. -/
structure FragmentExecution (Represents : FragmentBoundary → Prop)
    (entry exit : FragmentBoundary) (program : Program) : Prop where
  trace : Core.RunsOnStorage entry.state program exit.state
  bindings : BindingOwnership.Valid exit.bindings exit.state
  ancestry : exit.ancestry.Valid exit.state
  facts : exit.capturedFacts.Valid exit.capturedEnv
  generations : exit.generations.Valid
  representation : Represents entry → Represents exit

inductive FragmentChain (Represents : FragmentBoundary → Prop) :
    FragmentBoundary → Program → List FragmentBoundary → FragmentBoundary → Prop where
  | done : FragmentChain Represents boundary [] [] boundary
  | next : FragmentExecution Represents entry middle first →
      FragmentChain Represents middle rest handoffs exit →
      FragmentChain Represents entry (first ++ rest) (middle :: handoffs) exit

/-- All recorded handoffs satisfy both the resource invariant and the source
representation, and every machine cut can finish along the remaining trace. -/
theorem FragmentChain.sound {Represents : FragmentBoundary → Prop}
    {entry exit : FragmentBoundary} {program : Program} {handoffs : List FragmentBoundary}
    (chain : FragmentChain Represents entry program handoffs exit)
    (valid : BoundaryInvariant entry) (represented : Represents entry) :
    Core.RunsOnStorage entry.state program exit.state ∧
      BoundaryInvariant exit ∧ Represents exit ∧
      (∀ handoff ∈ handoffs, BoundaryInvariant handoff ∧ Represents handoff) ∧
      (∀ {first rest middle}, program = first ++ rest → Core.Runs entry.state first middle →
        Core.RunsOnStorage middle rest exit.state ∧
          middle.OwnersValid ∧ middle.ReferencesLive ∧ middle.ViewsCompatible) := by
  induction chain with
  | done =>
    refine ⟨Core.Runs.nil.onStorage, valid, represented, by simp, ?_⟩
    intro first rest middle cut reached
    exact valid.prefix_safe (cut ▸ Core.Runs.nil.onStorage) reached
  | next step _ ih =>
    have boundary := (valid.compose_fragment step.trace step.bindings step.ancestry
      step.facts step.generations).1
    have representation := step.representation represented
    obtain ⟨tail, closed, finalRep, handoffs, _⟩ := ih boundary representation
    have trace := step.trace.append tail
    refine ⟨trace, closed, finalRep, ?_, ?_⟩
    · intro handoff member
      rcases List.mem_cons.mp member with same | later
      · exact same ▸ ⟨boundary, representation⟩
      · exact handoffs handoff later
    · intro first rest middle cut reached
      exact valid.prefix_safe (cut ▸ trace) reached

/-- The ownership source semantics exposes the actual state and bindings at
each command boundary. This adapter retains those boundaries for composition. -/
theorem ownership_command_chain {source : SourceOwnership.Source}
    {context final : SourceOwnership.Context} {state finish : Core.State}
    {commands : List SourceOwnership.Command} {programs : List Program}
    (execution : SourceOwnership.Executes source context state commands programs final finish) :
    ∃ handoffs,
      FragmentChain (fun _ => True)
        { FragmentBoundary.empty with bindings := context.bindings, state := state }
        programs.flatten handoffs
        { FragmentBoundary.empty with bindings := final.bindings, state := finish } ∧
      handoffs.length = commands.length := by
  induction execution with
  | nil => exact ⟨[], .done, rfl⟩
  | cons _ ran bindings _ ih =>
    obtain ⟨handoffs, chain, count⟩ := ih
    refine ⟨_ :: handoffs, .next ⟨ran.onStorage, bindings, ?_, ?_, ?_, id⟩ chain,
      by simp [count]⟩
    · simp [FragmentBoundary.empty, ViewAncestry.Valid]
    · exact BoundaryInvariant.empty.2.2.1
    · exact BoundaryInvariant.empty.2.2.2.1

theorem ownership_source_chain {input : String} (accepted : SourceOwnership.Verified input) :
    ∃ handoffs,
      FragmentChain (fun _ => True) FragmentBoundary.empty
        (accepted.programs ++ accepted.cleanupCode).flatten handoffs
        { FragmentBoundary.empty with state := accepted.finish } ∧
      handoffs.length = accepted.source.commands.length + accepted.context.bindings.names.length := by
  have joined :
      SourceOwnership.Executes accepted.source {} {}
        (accepted.source.commands ++ accepted.context.bindings.names.map SourceOwnership.Command.drop)
        (accepted.programs ++ accepted.cleanupCode) accepted.final accepted.finish := by
    have append {source : SourceOwnership.Source}
        {first middle final : SourceOwnership.Context} {entry state finish : Core.State}
        {commands cleanup : List SourceOwnership.Command} {programs tail : List Program}
        (prefixRun : SourceOwnership.Executes source first entry commands programs middle state)
        (suffixRun : SourceOwnership.Executes source middle state cleanup tail final finish) :
        SourceOwnership.Executes source first entry (commands ++ cleanup) (programs ++ tail) final finish := by
      induction prefixRun with
      | nil => exact suffixRun
      | cons lowered ran valid _ ih => exact .cons lowered ran valid (ih suffixRun)
    exact append accepted.executes accepted.cleanup
  obtain ⟨handoffs, chain, count⟩ := ownership_command_chain joined
  exact ⟨handoffs, by simpa [FragmentBoundary.empty, accepted.closed.1] using chain, by simpa using count⟩

/-- Allocation extends the source bindings and the machine together. -/
theorem BoundaryInvariant.allocate {entry : FragmentBoundary} {next : Core.State}
    {name : String} {owner : Core.OwnerId} {bytes : List UInt8}
    (valid : BoundaryInvariant entry) (freshName : name ∉ entry.bindings.names)
    (step : Core.Step entry.state (.alloc owner bytes) next) :
    BoundaryInvariant
      { entry with bindings := (name, .allocation owner) :: entry.bindings, state := next } := by
  obtain ⟨owners, live, compatible⟩ := valid.machine_invariant
  have nextOwners := step.owners_valid owners
  have nextLive := step.references_live owners live
  have nextCompatible := step.views_compatible compatible
  cases step with
  | alloc fresh =>
    have absent : owner ∉ entry.bindings.keys := by
      intro present
      obtain ⟨allocation, found⟩ := Option.isSome_iff_exists.mp ((valid.1.covers owner).mp present)
      change entry.state.allocations.find? (fun cell => cell.owner == owner) = some allocation at found
      have allocated := List.mem_of_find?_eq_some found
      have matched := List.find?_some found
      have key : allocation.owner = owner := beq_iff_eq.mp matched
      have issued := owners.2 allocation.owner (List.mem_map_of_mem allocated)
      exact fresh (by simpa [key] using issued)
    refine ⟨⟨?_, ?_, ?_, nextOwners⟩, ?_, valid.2.2.1, valid.2.2.2.1, nextLive, nextCompatible⟩
    · exact List.nodup_cons.mpr ⟨freshName, valid.1.names⟩
    · exact List.nodup_cons.mpr ⟨absent, valid.1.unique⟩
    · intro key
      by_cases same : owner = key
      · subst key
        simp [BindingOwnership.Bindings.keys, BindingOwnership.Shape.keys, Core.State.addAllocation,
          Core.State.allocation]
      · simpa [BindingOwnership.Bindings.keys, BindingOwnership.Shape.keys, Core.State.addAllocation,
          Core.State.allocation, same, Ne.symm same] using valid.1.covers key
    · exact valid.2.1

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

namespace Aethel.SequentialGate

open Core

/-- An admitted return is rooted in a caller parameter and addresses a live byte
at the caller's fragment boundary. -/
theorem BoundaryInvariant.returnedView_live {boundary : FragmentBoundary}
    {origins : OriginSet} {args : List HandleId} {result : View}
    (valid : BoundaryInvariant boundary)
    (accepted : origins.check args boundary.state result = true) :
    origins.CallerRooted args boundary.state result ∧
      boundary.state.resources.live result.location = true := by
  have rooted := (OriginSet.check_correct origins args boundary.state result).mp accepted
  refine ⟨rooted, ?_⟩
  obtain ⟨_, id, root, _, _, found, location, _⟩ := rooted
  unfold State.handle at found
  cases hEntry : boundary.state.handles.find? (fun entry => entry.1 == id) with
  | none => simp [hEntry] at found
  | some entry =>
    have member := List.mem_of_find?_eq_some hEntry
    have rootEq : entry.2 = root := by simpa [hEntry] using found
    have live := valid.machine_invariant.2.1.1 entry member
    simpa [rootEq, location] using live

theorem BoundaryInvariant.selectedReturn_live {boundary : FragmentBoundary}
    {origins : OriginSet} {returned : ViewReturn} {origin : Origin} {args : List HandleId}
    {id : HandleId} {root : Handle} {result : View}
    (valid : BoundaryInvariant boundary)
    (selected : returned.Selects origin) (accepted : returned.admitted origins = true)
    (resolved : origin.resolve args = some id) (found : boundary.state.handle id = some root)
    (location : root.location = result.location)
    (mode : root.mode = .exclusive ∨ result.mode = .shared) :
    boundary.state.resources.live result.location = true := by
  have rooted := ViewReturn.selected_callerRooted selected accepted resolved found location mode
  exact (valid.returnedView_live ((OriginSet.check_correct _ _ _ _).mpr rooted)).2

theorem BoundaryInvariant.checkedReturn_live {boundary : FragmentBoundary}
    {origins : OriginSet} {returned : ViewReturn} {origin : Origin} {args : List HandleId}
    {mode : AccessMode} (valid : BoundaryInvariant boundary)
    (selected : returned.Selects origin)
    (checked : returned.checkCaller origins args boundary.state mode = true) :
    ∃ id root, origin.resolve args = some id ∧ boundary.state.handle id = some root ∧
      boundary.state.resources.live root.location = true := by
  obtain ⟨id, root, resolved, found, rooted⟩ := ViewReturn.checkCaller_selected selected checked
  have live := valid.returnedView_live ((OriginSet.check_correct _ _ _ _).mpr (rooted 0))
  exact ⟨id, root, resolved, found, live.2⟩

theorem BoundaryInvariant.resolveReturn_live {boundary : FragmentBoundary}
    {returned : ViewReturn} {origins : OriginSet} {args : List HandleId}
    {mode : AccessMode} {viewId : ViewId} (valid : BoundaryInvariant boundary)
    (checked : returned.checkCaller origins args boundary.state mode = true) :
    ∃ origin view,
      returned.resolveChecked origins args boundary.state mode viewId = some (origin, view) ∧
      returned.Selects origin ∧ origins.CallerRooted args boundary.state view ∧
      boundary.state.resources.live view.location = true := by
  obtain ⟨view, resolved, selected, rooted⟩ :=
    returned.resolveChecked_sound origins args boundary.state mode viewId checked
  have accepted := (OriginSet.check_correct origins args boundary.state view).mpr rooted
  exact ⟨returned.selectedOrigin, view, resolved, selected, rooted,
    (valid.returnedView_live accepted).2⟩

/-- An application starting at a valid fragment boundary releases its scoped
argument and preserves the machine part of the boundary. -/
theorem BoundaryInvariant.scopedCallback_safe {boundary : FragmentBoundary}
    {callback handle loan mode final result}
    (valid : BoundaryInvariant boundary)
    (call : ScopedCallback.Applies callback handle loan mode boundary.state final result) :
    final.OwnersValid ∧ final.ReferencesLive ∧ final.ViewsCompatible ∧
      final.view loan = none := by
  obtain ⟨owners, live, compatible⟩ := valid.machine_invariant
  obtain ⟨finalOwners, finalLive, finalCompatible⟩ := call.sound owners live compatible
  exact ⟨finalOwners, finalLive, finalCompatible, call.released⟩

theorem BoundaryInvariant.scopedCallback_preserves {boundary : FragmentBoundary}
    {callback handle loan mode final result}
    (valid : BoundaryInvariant boundary)
    (call : ScopedCallback.Applies callback handle loan mode boundary.state final result) :
    BoundaryInvariant { boundary with state := final } := by
  obtain ⟨owners, live, compatible, _⟩ := valid.scopedCallback_safe call
  obtain ⟨bindings, ancestry, facts, generations, _, _⟩ := valid
  refine ⟨⟨bindings.names, bindings.unique, ?_, owners⟩, ?_, facts, generations, live, compatible⟩
  · intro key
    exact (call.allocation_isSome_eq key).symm ▸ bindings.covers key
  · simpa only [ViewAncestry.Valid, State.view, call.views_eq] using ancestry

end Aethel.SequentialGate

namespace Aethel.SourceVerification

open Core SequentialGate

private theorem ReturnsAt.view_field {source : Source} {root : String} {paths : List String}
    {result : HelperResult} {mode : AccessMode} {offset : Nat}
    (returned : ReturnsAt source root paths result (.view mode offset)) :
    ∃ path, result = .view mode path ∧ FieldAt source root paths path offset := by
  cases returned with
  | view field => exact ⟨_, rfl, field⟩

theorem Declares.returnedView_field {source : Source} {callees : Callees}
    {helpers : List Helper} {functions : List FunctionMIR}
    (declares : Declares source callees helpers functions)
    {fn : FunctionMIR} (member : fn ∈ functions)
    {mode : AccessMode} {offset : Nat} (returns : fn.result = .view mode offset) :
    ∃ helper path, helper ∈ helpers ∧ helper.name = fn.name ∧
      helper.result = .view mode path ∧ FieldAt source helper.parameter fn.paths path offset := by
  induction declares with
  | done => simp at member
  | next _ _ _ returned _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · simp only at returns
      subst returns
      obtain ⟨path, result, field⟩ := returned.view_field
      exact ⟨_, path, List.mem_cons_self, rfl, result, field⟩
    · obtain ⟨helper, path, declared, name, result, field⟩ := ih tail
      exact ⟨helper, path, List.mem_cons_of_mem _ declared, name, result, field⟩

/-- Resolve an admitted helper's declared field through its caller's record handles. -/
theorem Verified.resolveReturnedView {input : String} (verified : Verified input)
    {fn : FunctionMIR} (member : fn ∈ verified.mir.functions)
    {mode : AccessMode} {offset : Nat} (returns : fn.result = .view mode offset)
    {boundary : FragmentBoundary} (valid : BoundaryInvariant boundary)
    (roots : RecordAddresses boundary.state) {handle : Handle}
    (found : boundary.state.handle offset = some handle)
    (modeAllowed : handle.mode = .exclusive ∨ mode = .shared) (id : ViewId) :
    (∃ helper path, helper ∈ verified.source.functions ∧ helper.name = fn.name ∧
      helper.result = .view mode path ∧ FieldAt verified.source helper.parameter fn.paths path offset) ∧
    (ViewReturn.argument (.param 0)).resolveChecked [.param 0] [offset] boundary.state mode id =
      some (.param 0, ⟨id, ⟨0, offset⟩, mode⟩) ∧
    boundary.state.resources.live ⟨0, offset⟩ = true := by
  let returned := ViewReturn.argument (.param 0)
  have contract : returned.CallerContract [.param 0] [offset] boundary.state mode :=
    .argument (by simp) (by rfl) found modeAllowed
  have checked := (ViewReturn.checkCaller_correct _ _ _ _ _).mpr contract
  have resolves : returned.resolveChecked [.param 0] [offset] boundary.state mode id =
      some (.param 0, ⟨id, ⟨0, offset⟩, mode⟩) :=
    (ViewReturn.resolveChecked_exact _ _ _ _ _ _ _ _).mpr
      ⟨contract, .argument, offset, handle, rfl, found, by simp [roots offset handle found]⟩
  obtain ⟨origin, view, outcome, _, _, live⟩ := valid.resolveReturn_live (viewId := id) checked
  rw [resolves] at outcome
  cases outcome
  exact ⟨verified.lowers.declarations.returnedView_field member returns, resolves, live⟩

theorem Verified.returnedView_boundary {input : String} (verified : Verified input)
    {fn : FunctionMIR} (member : fn ∈ verified.mir.functions)
    {mode : AccessMode} {offset : Nat} (returns : fn.result = .view mode offset)
    {boundary : FragmentBoundary} (valid : BoundaryInvariant boundary)
    (roots : RecordAddresses boundary.state) {handle : Handle}
    (found : boundary.state.handle offset = some handle)
    (modeAllowed : handle.mode = .exclusive ∨ mode = .shared) (id : ViewId) :
    (∃ helper path, helper ∈ verified.source.functions ∧ helper.name = fn.name ∧
      helper.result = .view mode path ∧ FieldAt verified.source helper.parameter fn.paths path offset) ∧
    boundary.state.resources.live ⟨0, offset⟩ = true := by
  obtain ⟨field, _, live⟩ := verified.resolveReturnedView member returns valid roots found modeAllowed id
  exact ⟨field, live⟩

private theorem ReturnsAt.conditional_fields {source : Source} {root : String} {paths : List String}
    {result : HelperResult}
    (returned : ReturnsAt source root paths result
      (.viewIf mode (.field condition) comparison right yesOffset noOffset)) :
    ∃ guard operand yes no, result = .viewIf mode guard comparison operand yes no ∧
      FieldAt source root paths guard condition ∧ FieldAt source root paths yes yesOffset ∧
      FieldAt source root paths no noOffset := by
  cases returned with
  | viewIf guard _ yes no => exact ⟨_, _, _, _, rfl, guard, yes, no⟩

theorem Declares.conditionalReturn_fields {source : Source} {callees : Callees}
    {helpers : List Helper} {functions : List FunctionMIR}
    (declares : Declares source callees helpers functions)
    {fn : FunctionMIR} (member : fn ∈ functions)
    (returns : fn.result = .viewIf mode (.field condition) comparison right yesOffset noOffset) :
    ∃ helper guard operand yes no, helper ∈ helpers ∧ helper.name = fn.name ∧
      helper.result = .viewIf mode guard comparison operand yes no ∧
      FieldAt source helper.parameter fn.paths guard condition ∧
      FieldAt source helper.parameter fn.paths yes yesOffset ∧
      FieldAt source helper.parameter fn.paths no noOffset := by
  induction declares with
  | done => simp at member
  | next _ _ _ returned _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · simp only at returns
      subst returns
      obtain ⟨guard, operand, yes, no, result, condition, left, right⟩ :=
        returned.conditional_fields
      exact ⟨_, guard, operand, yes, no, List.mem_cons_self, rfl, result, condition, left, right⟩
    · obtain ⟨helper, guard, operand, yes, no, declared, name, result, condition, left, right⟩ :=
        ih tail
      exact ⟨helper, guard, operand, yes, no, List.mem_cons_of_mem _ declared, name, result,
        condition, left, right⟩

/-- After evaluating the guard, resolve the chosen caller field while requiring
authority for both alternatives at the same fragment boundary. -/
theorem Verified.resolveConditionalReturn {input : String} (verified : Verified input)
    {fn : FunctionMIR} (member : fn ∈ verified.mir.functions)
    (returns : fn.result = .viewIf mode (.field condition) comparison right yesOffset noOffset)
    (taken : Bool) {boundary : FragmentBoundary} (valid : BoundaryInvariant boundary)
    (addresses : RecordAddresses boundary.state) {yesHandle noHandle : Handle}
    (foundYes : boundary.state.handle yesOffset = some yesHandle)
    (foundNo : boundary.state.handle noOffset = some noHandle)
    (allowsYes : yesHandle.mode = .exclusive ∨ mode = .shared)
    (allowsNo : noHandle.mode = .exclusive ∨ mode = .shared) (id : ViewId) :
    ∃ helper guard operand yes no, helper ∈ verified.source.functions ∧ helper.name = fn.name ∧
      helper.result = .viewIf mode guard comparison operand yes no ∧
      FieldAt verified.source helper.parameter fn.paths (if taken then yes else no)
        (if taken then yesOffset else noOffset) ∧
      (ViewReturn.branch taken (.argument (.param 0)) (.argument (.param 1))).resolveChecked
        [.param 0, .param 1] [yesOffset, noOffset] boundary.state mode id =
        some (if taken then .param 0 else .param 1,
          ⟨id, ⟨0, if taken then yesOffset else noOffset⟩, mode⟩) ∧
      boundary.state.resources.live ⟨0, if taken then yesOffset else noOffset⟩ = true := by
  obtain ⟨helper, guard, operand, yes, no, declared, name, result, _, yesField, noField⟩ :=
    verified.lowers.declarations.conditionalReturn_fields member returns
  let returned := ViewReturn.branch taken (.argument (.param 0)) (.argument (.param 1))
  have contract : returned.CallerContract [.param 0, .param 1] [yesOffset, noOffset]
      boundary.state mode :=
    .branch (.argument (by simp) rfl foundYes allowsYes) (.argument (by simp) rfl foundNo allowsNo)
  have checked := (ViewReturn.checkCaller_correct _ _ _ _ _).mpr contract
  have resolves : returned.resolveChecked [.param 0, .param 1] [yesOffset, noOffset]
      boundary.state mode id = some (if taken then .param 0 else .param 1,
        ⟨id, ⟨0, if taken then yesOffset else noOffset⟩, mode⟩) := by
    apply (ViewReturn.resolveChecked_exact _ _ _ _ _ _ _ _).mpr
    refine ⟨contract, ?_⟩
    cases taken
    · exact ⟨.branch_no .argument, noOffset, noHandle, rfl, foundNo,
        by simp [addresses _ _ foundNo]⟩
    · exact ⟨.branch_yes .argument, yesOffset, yesHandle, rfl, foundYes,
        by simp [addresses _ _ foundYes]⟩
  obtain ⟨origin, view, outcome, _, _, live⟩ := valid.resolveReturn_live (viewId := id) checked
  rw [resolves] at outcome
  cases outcome
  exact ⟨helper, guard, operand, yes, no, declared, name, result,
    by cases taken <;> assumption, resolves, live⟩

end Aethel.SourceVerification

namespace Aethel.SourceVerification.TwoRecordReturn

open Core SequentialGate

def MIR.entryBindings (mir : MIR) : BindingOwnership.Bindings :=
  ((mir.records.map Prod.fst).zipIdx).map fun (name, owner) => (name, .allocation owner)

theorem MIR.entry_boundary (mir : MIR) {entered : State}
    (names : (mir.records.map Prod.fst).Nodup) (entry : Core.Runs {} mir.entry entered) :
    BoundaryInvariant { FragmentBoundary.empty with bindings := mir.entryBindings, state := entered } := by
  obtain ⟨allocations, _⟩ := recordEntries_allocations (Core.run_complete entry)
  have keys : mir.entryBindings.keys = List.range' 0 mir.records.length := by
    simp [MIR.entryBindings, BindingOwnership.Bindings.keys, List.flatMap_map,
      BindingOwnership.Shape.keys, ← List.map_eq_flatMap]
  have covers (key : OwnerId) : key ∈ mir.entryBindings.keys ↔ (entered.allocation key).isSome := by
    rw [keys, State.allocation, List.find?_isSome, allocations]
    simp only [List.append_nil, List.mem_reverse, List.mem_map, beq_iff_eq]
    rw [← List.length_map (f := fun record : String × List (String × UInt8) => record.2.map Prod.snd)]
    rw [← List.zipIdx_map_snd 0]
    simp only [List.mem_map]
    constructor
    · rintro ⟨record, present, rfl⟩
      exact ⟨_, ⟨record, present, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨record, present, rfl⟩, rfl⟩
      exact ⟨record, present, rfl⟩
  have owners := entry.owners_valid State.empty_owners_valid
  refine ⟨⟨?_, keys ▸ List.nodup_range' _, covers, owners⟩, ?_, ?_, ?_,
    entry.references_live State.empty_owners_valid State.empty_references_live,
    entry.views_compatible State.empty_views_compatible⟩
  · simp only [MIR.entryBindings, BindingOwnership.Bindings.names, List.map_map]
    change (((mir.records.map Prod.fst).zipIdx).map Prod.fst).Nodup
    rwa [List.zipIdx_map_fst]
  · simp [FragmentBoundary.empty, ViewAncestry.Valid]
  · exact BoundaryInvariant.empty.2.2.1
  · exact BoundaryInvariant.empty.2.2.2.1

end Aethel.SourceVerification.TwoRecordReturn

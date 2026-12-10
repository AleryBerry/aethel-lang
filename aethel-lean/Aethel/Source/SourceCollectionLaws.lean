import Aethel.Source.SourceCollection
import Aethel.Laws.PointPermutation

namespace Aethel.SourceVerification

open Core Structured CacheLayout PointCollections

inductive CollectionLawKind where
  | sorted | perm
  deriving Repr, DecidableEq

structure CollectionLaw where
  name : String
  field : String
  kind : CollectionLawKind

def CollectionLaw.tokens (law : CollectionLaw) : Tokens :=
  ["law", law.name, "(", ")", "{", "always"] ++
    match law.kind with
    | .sorted => ["sorted", "(", law.field, ")", "}"]
    | .perm => ["perm", "(", law.field, ",", "old", "(", law.field, ")", ")", "}"]

private def parseCollectionLaw (input : Tokens) : Except Error (CollectionLaw × Tokens) := do
  let (name, rest) ← readName false (← expect ["law"] input)
  let rest ← expect ["(", ")", "{", "always"] rest
  match rest with
  | "sorted" :: "(" :: field :: ")" :: "}" :: tail => return (⟨name, field, .sorted⟩, tail)
  | "perm" :: "(" :: field :: "," :: "old" :: "(" :: previous :: ")" :: ")" :: "}" :: tail =>
    if field == previous then return (⟨name, field, .perm⟩, tail)
    else throw (.syntax "permutation must refer to the same column at entry")
  | _ => throw (.syntax "expected sorted(field) or perm(field, old(field))")

def parseCollectionLaws := parseLaws parseCollectionLaw CollectionLaw.tokens

private def initialColumn (rows : List (List UInt8)) (column : Nat) : Option (List UInt8) :=
  rows.mapM fun row => row[column]?

private def liveColumn (mir : CollectionMIR) (length column : Nat) (state : State) :
    Option (List UInt8) :=
  (List.range length).mapM fun row =>
    state.byte ⟨0, collectionSlot mir.layout length mir.fields.length row column⟩

/-- A column law observes a closed fixed collection immediately before its
    final result read and ownership teardown. -/
structure ColumnObservation {input : String} (verified : VerifiedCollection input) (field : String) where
  column : Fin verified.parsed.mir.fields.length
  named : verified.parsed.mir.fields.finIdxOf? field = some column
  rows : List (List UInt8)
  fixed : verified.parsed.mir.initial = .fixed rows
  steps : Program
  final : State
  observed : State
  executes : Executes Functional.Env.empty {} verified.lowered steps final
  prefixRun : Runs {} (steps.take (steps.length - 2)) observed
  initial : Array UInt8
  current : Array UInt8
  initialAgrees : initialColumn rows column.val = some initial.toList
  currentAgrees : liveColumn verified.parsed.mir rows.length column.val observed = some current.toList

def CollectionLawKind.Holds (kind : CollectionLawKind) (initial current : Array UInt8) : Prop :=
  match kind with
  | .sorted => ∀ i j, j = i + 1 → ∀ x y, current[i]? = some x → current[j]? = some y → x.toNat ≤ y.toNat
  | .perm => current.Perm initial

def CollectionLawKind.check (kind : CollectionLawKind) (initial current : Array UInt8) : Bool :=
  match kind with
  | .sorted => checkForall 0 (current.size - 1) current.size fun i =>
    match current[i]?, current[i+1]? with
    | some x, some y => decide (x.toNat ≤ y.toNat)
    | _, _ => false
  | .perm => checkPerm current initial

theorem CollectionLawKind.check_sound (kind : CollectionLawKind) (initial current : Array UInt8)
    (accepted : kind.check initial current = true) : kind.Holds initial current := by
  cases kind with
  | perm => exact (checkPerm_iff current initial).mp accepted
  | sorted =>
    intro i j adjacent x y hx hy
    subst j
    have fits := (Array.getElem?_eq_some_iff.mp hy).1
    unfold CollectionLawKind.check checkForall at accepted
    simp only [Bool.and_eq_true, List.all_eq_true] at accepted
    have checks := accepted.2
    have member : i ∈ List.range' 0 (current.size - 1 - 0) :=
      List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
    simpa [hx, hy] using checks i member

/-- Replay the retained trace prefix to observe live bytes, rather than
    inspecting the final state after the allocation has been destroyed. -/
private def requireSome (value : Option α) (message : String) :
    Except String { found : α // value = some found } :=
  match value with
  | none => .error message
  | some found => .ok ⟨found, rfl⟩

private def requireFixed (value : CollectionInitializer) :
    Except String { rows : List (List UInt8) // value = .fixed rows } :=
  match value with
  | .fixed rows => .ok ⟨rows, rfl⟩
  | .vector _ => .error "collection source laws currently require a fixed collection"

def VerifiedCollection.observeColumn {input : String} (verified : VerifiedCollection input)
    (field : String) : Except String (ColumnObservation verified field) := do
  let mir := verified.parsed.mir
  let ⟨rows, hFixed⟩ ← requireFixed mir.initial
  let ⟨column, hColumn⟩ ← requireSome (mir.fields.finIdxOf? field) s!"unknown collection field '{field}'"
  let ⟨(steps, final), hExec⟩ ← requireSome
    (Structured.runCode Functional.Env.empty {} verified.lowered) "collection execution failed"
  let ⟨state, hPrefix⟩ ← requireSome (Core.run {} (steps.take (steps.length - 2)))
    "collection observation prefix failed"
  let ⟨initial, hInitial⟩ ← requireSome (initialColumn rows column.val) "invalid initial column"
  let ⟨current, hCurrent⟩ ← requireSome (liveColumn mir rows.length column.val state)
    "collection observation is uninitialized"
  return ⟨column, hColumn, rows, hFixed, steps, final, state, Structured.runCode_sound hExec,
    Core.run_sound hPrefix, initial.toArray, current.toArray, hInitial, hCurrent⟩

theorem ColumnObservation.sourceExecution {input : String} {verified : VerifiedCollection input}
    {field : String} (observation : ColumnObservation verified field) :
    ∃ value, CollectionExecutes verified.parsed.mir verified.parsed.layoutValid
        observation.steps observation.final value ∧
      verified.run = some value :=
  verified.source_execution observation.executes

theorem ColumnObservation.acceptedLaw {input : String} {verified : VerifiedCollection input}
    {field : String} (observation : ColumnObservation verified field)
    (kind : CollectionLawKind) (accepted : kind.check observation.initial observation.current = true) :
    kind.Holds observation.initial observation.current ∧
      ∃ value, CollectionExecutes verified.parsed.mir verified.parsed.layoutValid
        observation.steps observation.final value :=
  ⟨kind.check_sound _ _ accepted, by
    obtain ⟨value, executed, _⟩ := observation.sourceExecution
    exact ⟨value, executed⟩⟩

end Aethel.SourceVerification

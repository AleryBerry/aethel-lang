import Aethel.Core.TraitResolution
import Lean.Data.Json

namespace Aethel.TraitResolution

open Lean

deriving instance ToJson, FromJson for Evidence

/-- An obligation obtained from the independently checked source call site. -/
structure Application where
  site : Nat
  goal : Goal
  locals : List Goal
  scopes : List (List Nat)
  deriving Repr

structure Selection where
  site : Nat
  evidence : Evidence
  deriving Repr, ToJson, FromJson

structure SelectionArtifact where
  version : Nat
  selections : List Selection
  deriving Repr, ToJson, FromJson

def selectionVersion : Nat := 1

mutual
private def evidenceEq : (lhs rhs : Evidence) → Decidable (lhs = rhs)
  | .local a, .local b =>
    if h : a = b then isTrue (by cases h; rfl)
    else isFalse (by intro e; cases e; exact h rfl)
  | .project a d, .project b e =>
    if h : a = b then
      match evidenceEq d e with
      | isTrue p => isTrue (by cases h; cases p; rfl)
      | isFalse p => isFalse (by intro q; cases q; exact p rfl)
    else isFalse (by intro q; cases q; exact h rfl)
  | .instanceRule a ds, .instanceRule b es =>
    if h : a = b then
      match evidenceListEq ds es with
      | isTrue p => isTrue (by cases h; cases p; rfl)
      | isFalse p => isFalse (by intro q; cases q; exact p rfl)
    else isFalse (by intro q; cases q; exact h rfl)
  | .local _, .project .. | .local _, .instanceRule ..
  | .project .., .local _ | .project .., .instanceRule ..
  | .instanceRule .., .local _ | .instanceRule .., .project .. =>
    isFalse (by intro h; cases h)
private def evidenceListEq : (lhs rhs : List Evidence) → Decidable (lhs = rhs)
  | [], [] => isTrue rfl
  | d :: ds, e :: es =>
    match evidenceEq d e, evidenceListEq ds es with
    | isTrue h, isTrue t => isTrue (by cases h; cases t; rfl)
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse t => isFalse (by intro e; cases e; exact t rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
end

private def agrees (kinds : Kinds) (rules : List Rule) (supers : Superclasses)
    (call : Application) (candidate : Selection) : Bool :=
  if candidate.site != call.site then false else
  match resolveKinded kinds rules call.locals call.scopes call.goal (superclasses := supers) with
  | none => false
  | some canonical =>
    match evidenceEq canonical candidate.evidence with
    | isTrue _ => true
    | isFalse _ => false

def checkSelections (kinds : Kinds) (rules : List Rule) (supers : Superclasses)
    (calls : List Application) (artifact : SelectionArtifact) : Bool :=
  let ids := calls.map Application.site
  artifact.version == selectionVersion && ids.eraseDups.length == ids.length &&
    calls.length == artifact.selections.length &&
      (calls.zip artifact.selections).all fun (call, selection) =>
        agrees kinds rules supers call selection

theorem checkSelections_sound (accepted : checkSelections kinds rules supers calls artifact = true)
    (selected : (call, candidate) ∈ calls.zip artifact.selections) :
    Derives rules call.locals supers call.goal candidate.evidence := by
  have checked := (Bool.and_eq_true_iff.mp accepted).2
  have found := List.all_eq_true.mp checked (call, candidate) selected
  change agrees kinds rules supers call candidate = true at found
  unfold agrees at found
  split at found
  · contradiction
  · split at found
    · contradiction
    · rename_i canonical resolved
      split at found
      · have equal : canonical = candidate.evidence := by assumption
        rw [← equal]
        exact resolveKinded_sound resolved
      · contradiction

def encodeSelections (artifact : SelectionArtifact) : String :=
  (toJson artifact).compress

def checkSelectionText (kinds : Kinds) (rules : List Rule) (supers : Superclasses)
    (calls : List Application) (text : String) : Except String SelectionArtifact := do
  let artifact ← (Json.parse text).bind fromJson?
  if checkSelections kinds rules supers calls artifact then return artifact
  throw "trait selection artifact disagrees with resolution"

end Aethel.TraitResolution

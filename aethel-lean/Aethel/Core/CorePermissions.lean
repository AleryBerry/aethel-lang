import Aethel.Core.CoreSoundness

namespace Aethel.Core

def accessFootprint (p : ByteLocation) : AccessMode → Footprint
  | .shared => ⟨[p], []⟩
  | .exclusive => ⟨[p], [p]⟩

theorem accessFootprint_compatible (p q : ByteLocation) (a b : AccessMode) :
    (accessFootprint p a).Compatible (accessFootprint q b) ↔
      p ≠ q ∨ a.Compatible b := by
  cases a <;> cases b <;>
    simp [accessFootprint, Footprint.Compatible, AccessMode.Compatible, ne_comm]

theorem available_footprints {s : State} {p : ByteLocation} {mode : AccessMode}
    (h : s.Available p mode none) {v : View} (hv : v ∈ s.views) :
    (accessFootprint p mode).Compatible (accessFootprint v.location v.mode) := by
  apply (accessFootprint_compatible _ _ _ _).mpr
  simpa using h v hv

/-- Active reservations have unique IDs and compatible physical footprints. -/
def State.ViewsCompatible (s : State) : Prop :=
  s.views.Pairwise fun a b => a.id ≠ b.id ∧
    (accessFootprint a.location a.mode).Compatible (accessFootprint b.location b.mode)

theorem State.empty_views_compatible : ({} : State).ViewsCompatible := by
  simp [State.ViewsCompatible]

theorem State.available_through_view {s : State} {view : View} {request : AccessMode}
    (compatible : s.ViewsCompatible) (active : view ∈ s.views) (allowed : view.mode.Allows request) :
    s.Available view.location request (some view.id) := by
  let apart (a b : View) := a.id = b.id ∨ a.location ≠ b.location ∨ a.mode.Compatible b.mode
  have forward : s.views.Pairwise apart :=
    compatible.imp fun h => .inr ((accessFootprint_compatible ..).mp h.2)
  have backward : s.views.Pairwise (flip apart) :=
    forward.imp fun
      | .inl same => .inl same.symm
      | .inr (.inl separate) => .inr (.inl separate.symm)
      | .inr (.inr shared) => .inr (.inr ⟨shared.2, shared.1⟩)
  have all := forward.forall_of_forall_of_flip (fun _ _ => .inl rfl) backward
  intro other present
  rcases all active present with same | separate | shared
  · exact .inl (congrArg some same)
  · exact .inr (.inl separate)
  · exact .inr (.inr ⟨allowed.resolve_right (by simp [shared.1]), shared.2⟩)

theorem Step.views_compatible {s next : State} {instruction : Instruction}
    (h : Step s instruction next) (hs : s.ViewsCompatible) : next.ViewsCompatible := by
  cases h <;> try exact hs
  case reserve h byte handle mode id authority fresh found live available =>
    apply List.Pairwise.cons _ hs
    intro v hv
    have distinct := (List.find?_eq_none.mp fresh) v hv
    exact ⟨by simpa [ne_comm] using distinct, available_footprints available hv⟩
  case release =>
    exact List.Pairwise.filter _ hs

theorem Runs.views_compatible {s final : State} {program : Program}
    (h : Runs s program final) (hs : s.ViewsCompatible) : final.ViewsCompatible := by
  induction h with
  | nil => exact hs
  | cons first rest ih => exact ih (first.views_compatible hs)

theorem run_views_compatible {program : Program} {final : State}
    (h : run {} program = some final) : final.ViewsCompatible := by
  exact (run_sound h).views_compatible State.empty_views_compatible

theorem accepted_prefix_views_compatible {first rest : Program} {final : State}
    (h : run {} (first ++ rest) = some final) :
    ∃ middle, run {} first = some middle ∧ middle.ViewsCompatible ∧
      run middle rest = some final := by
  rw [run_append, Option.bind_eq_some_iff] at h
  obtain ⟨middle, hfirst, hrest⟩ := h
  exact ⟨middle, hfirst, run_views_compatible hfirst, hrest⟩

end Aethel.Core

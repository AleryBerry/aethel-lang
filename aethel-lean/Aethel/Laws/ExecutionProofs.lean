import Std

namespace Aethel.ExecutionProofs

/-- An observation records an actual program point and the state at that visit.
    A point can occur more than once in an execution. -/
structure Visit (Point State : Type) where
  point : Point
  state : State

/-- The semantics and checking rules each supply their own relation. The
    simulation is the obligation that connects those two relations. -/
structure Model (Program Context Point State Result : Type) where
  executes : Program → State → List (Visit Point State) → Result → Prop
  evidence : Program → Context → Prop
  entryFits : Context → State → Prop
  holdsAt : Program → Point → State → Prop
  erase : Program → Program
  observes : List (Visit Point State) → List (Visit Point State) → Prop

structure Sound {Program Context Point State Result : Type}
    (model : Model Program Context Point State Result) : Prop where
  visit : ∀ {program context start trace result},
    model.evidence program context → model.entryFits context start →
    model.executes program start trace result →
    ∀ event ∈ trace, model.holdsAt program event.point event.state
  erase : ∀ {program start trace result},
    model.executes program start trace result →
    ∃ erasedTrace, model.executes (model.erase program) start erasedTrace result ∧
      model.observes trace erasedTrace

theorem accepted_execution {Program Context Point State Result : Type}
    {model : Model Program Context Point State Result} (sound : Sound model)
    {program context start trace result} (accepted : model.evidence program context)
    (entry : model.entryFits context start) (execution : model.executes program start trace result) :
    (∀ event ∈ trace, model.holdsAt program event.point event.state) ∧
      ∃ erasedTrace, model.executes (model.erase program) start erasedTrace result ∧
        model.observes trace erasedTrace :=
  ⟨sound.visit accepted entry execution, sound.erase execution⟩

/-- Transfer a checked observation property to every actual visit once the
    adapter proves that its observations project to the execution trace. -/
theorem cover_visits {Event Evidence : Type} (project : Evidence → Event)
    (holds : Evidence → Prop) {trace : List Event} {checked : List Evidence}
    (covers : checked.map project = trace)
    (valid : ∀ witness ∈ checked, holds witness) :
    ∀ event ∈ trace, ∃ witness ∈ checked, project witness = event ∧ holds witness := by
  intro event member
  rw [← covers] at member
  obtain ⟨witness, found, agrees⟩ := List.mem_map.mp member
  exact ⟨witness, found, agrees, valid witness found⟩

end Aethel.ExecutionProofs

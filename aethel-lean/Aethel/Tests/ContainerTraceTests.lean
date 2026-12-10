import Aethel.Source.ContainerTrace

namespace Aethel.ContainerTrace

private def parity : Dictionary Nat where
  eq x y := decide (Int.ofNat (x % 2) = Int.ofNat (y % 2))
  hash _ := 0
  lawfulEq := (Aethel.ComparisonLaws.integerKeyOrder (fun x : Nat => Int.ofNat (x % 2))).equality
  lawfulHash := by intro x y h; rfl

private def operations : List (Operation Nat Nat) :=
  [.insert 1 11, .insert 2 22, .insert 3 33, .lookup 5, .remove 7, .lookup 1, .lookup 2]

#guard check parity operations [none, none, some 11, some 33, some 33, none, some 22]
#guard !(check parity operations [none, none, some 11, some 33, some 33, some 11, some 22])

private def setProgram : Program :=
  ⟨1, .set, 2, [.insert 1 0, .lookup 3, .remove 5, .lookup 1]⟩
private def setArtifact : Artifact := ⟨1, [none, some 0, some 0, none]⟩

#guard (certifyTrace setProgram setArtifact).isSome
#guard (certifyTrace { setProgram with operations := [.insert 1 5] }
  { setArtifact with observations := [none] }).isNone
#guard (checkText (Lean.toJson setProgram).compress (Lean.toJson setArtifact).compress).isOk
#guard !(checkText (Lean.toJson setProgram).compress
  (Lean.toJson { setArtifact with version := 2 }).compress).isOk

end Aethel.ContainerTrace

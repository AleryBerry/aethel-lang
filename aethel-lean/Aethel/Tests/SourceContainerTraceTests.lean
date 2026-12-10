import Aethel.Source.SourceContainerTrace

namespace Aethel.ContainerTrace
open Lean

private def program := "import std/map as map; import std/cmp as cmp;
fn main() -> u8 {
  let mut entries: Map(u8, u8) = map.new();
  let _ = map.insert(entries, 0, 37);
  let _ = map.get(entries, 0);
  let _ = map.remove(entries, 0);
  0
}"

private def empty : Slot := ⟨0, none, none⟩
private def occupied : Slot := ⟨128, some 0, some 37⟩
private def tombstone : Slot := ⟨1, none, none⟩
private def snapshot (slot : Slot) (live used : Nat) : Snapshot :=
  ⟨live, used, slot :: List.replicate 7 empty⟩
private def artifact : StorageArtifact :=
  ⟨1, [none, some 37, some 37],
    [snapshot occupied 1 1, snapshot occupied 1 1, snapshot tombstone 0 1]⟩

#guard (checkSourceStorage program artifact).isSome
#guard (checkSourceStorage program { artifact with observations := [none, none, some 37] }).isNone
#guard (checkSourceStorage program { artifact with snapshots :=
  [snapshot { occupied with ctrl := 129 } 1 1, snapshot occupied 1 1, snapshot tombstone 0 1] }).isNone
#guard (checkSourceStorage (program.replace "37" "38") artifact).isNone

end Aethel.ContainerTrace

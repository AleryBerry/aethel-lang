import Aethel.Source.SourceTraitResolution

namespace Aethel.TraitResolution

private def kinds : Kinds :=
  ⟨fun _ => some .type, fun _ => some [.type], fun _ => none, fun _ _ => none⟩
private def goal : Goal := ⟨0, [.constructor 0 []]⟩
private def rules : List Rule := [⟨1, goal, [], true⟩, ⟨2, goal, [], false⟩]
private def call : Application := ⟨42, goal, [], []⟩
private def entry : Selection := ⟨42, .instanceRule 1 []⟩

#guard checkSelections kinds rules [] [call] ⟨selectionVersion, [entry]⟩
#guard !(checkSelections kinds rules [] [call] ⟨0, [entry]⟩)
#guard !(checkSelections kinds rules [] [call] ⟨selectionVersion, []⟩)
#guard !(checkSelections kinds rules [] [call] ⟨selectionVersion, [entry, entry]⟩)
#guard !(checkSelections kinds rules [] [call] ⟨selectionVersion, [⟨43, entry.evidence⟩]⟩)
#guard !(checkSelections kinds rules [] [call] ⟨selectionVersion, [⟨42, .instanceRule 2 []⟩]⟩)

#guard (checkSelectionText kinds rules [] [call]
  (encodeSelections ⟨selectionVersion, [entry]⟩)).isOk
#guard !(checkSelectionText kinds rules [] [call] "{").isOk
#guard !(checkSelectionText kinds rules [] [call]
  (encodeSelections ⟨selectionVersion, [⟨42, .instanceRule 2 []⟩]⟩)).isOk

end Aethel.TraitResolution

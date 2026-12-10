import Aethel.Source.SourceTraitComparison

namespace Aethel.TraitResolution

private def genericEq := "fn same(x: a, y: a) -> bool with Eq(a) { x == y }"
private def genericOrd := "fn less(x: a, y: a) -> bool with Ord(a) { x < y }"
private def inheritedEq := "fn same(x: a, y: a) -> bool with Ord(a) { x == y }"
private def reversed := "fn less(x: a, y: a) -> bool with Ord(a) { y < x }"

#guard (comparisonArtifact genericEq (.local 0)).isOk
#guard (comparisonArtifact genericOrd (.local 0)).isOk
#guard (comparisonArtifact inheritedEq (.project 0 (.local 0))).isOk
#guard !(comparisonArtifact inheritedEq (.local 0)).isOk
#guard !(comparisonArtifact "fn wrong(x: a, y: a) -> bool with Eq(a) { x < y }" (.local 0)).isOk
#guard !(comparisonArtifact "fn wrong(x: a, y: a) -> bool with Eq(a) { x == z }" (.local 0)).isOk

#guard (comparisonArtifact genericOrd (.local 0)).toOption.any fun text =>
  (checkComparisonText genericOrd text).isOk && !(checkComparisonText reversed text).isOk

#guard (comparisonArtifact genericEq (.local 0)).toOption.any fun text =>
  !(checkComparisonText "fn same(x: a, y: a) -> bool with Eq(a) { x != y }" text).isOk

end Aethel.TraitResolution

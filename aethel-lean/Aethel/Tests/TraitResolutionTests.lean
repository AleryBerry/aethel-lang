import Aethel.Core.TraitResolution

namespace Aethel.TraitResolution

private def eqByte : Goal := ⟨0, [.constructor 0 []]⟩
private def eqOption : Goal := ⟨0, [.constructor 1 [.constructor 0 []]]⟩

private def rules : List Rule :=
  [⟨1, eqByte, [], true⟩,
   ⟨2, ⟨0, [.constructor 1 [.variable 0]]⟩, [⟨0, [.variable 0]⟩], true⟩,
   ⟨3, eqByte, [], false⟩]

#guard resolve rules [] [] eqOption ==
    some (.instanceRule 2 [.instanceRule 1 []])

#guard resolve rules [] [[3]] eqOption ==
    some (.instanceRule 2 [.instanceRule 3 []])

#guard resolve rules [eqByte] [] eqByte == some (.local 0)

#guard resolve (⟨4, eqByte, [], true⟩ :: rules) [] [] eqByte == none

#guard resolve [⟨5, eqByte, [eqByte], true⟩] [] [] eqByte == none

-- A rule cannot expand a goal indefinitely by adding another constructor.
private def expanding : Rule :=
  ⟨6, ⟨0, [.variable 0]⟩, [⟨0, [.constructor 1 [.variable 0]]⟩], true⟩

#guard resolve [expanding] [] [] eqByte == none

#guard resolve rules [eqByte] [[3]] eqByte == some (.instanceRule 3 [])

private def diamond : Superclasses := [(3, 1), (3, 2), (1, 0), (2, 0)]
private def childGoal : Goal := { eqByte with trait := 3 }
private def childRule : Rule := ⟨7, childGoal, [], true⟩

-- The two paths from the same dictionary normalize to a single projection.
#guard resolve [childRule] [] [] eqByte (superclasses := diamond) ==
  some (.project 0 (.instanceRule 7 []))

#guard resolve [] [childGoal] [] eqByte (superclasses := diamond) ==
  some (.project 0 (.local 0))

-- Distinct dictionaries at the same priority are ambiguous.
#guard resolve [childRule, ⟨8, { eqByte with trait := 2 }, [], true⟩] [] []
  eqByte (superclasses := diamond) == none

-- An exact default takes priority over inherited defaults.
#guard resolve (childRule :: rules) [] [] eqByte (superclasses := diamond) ==
  some (.instanceRule 1 [])

-- Selecting an explicit child dictionary honors its superclass projection.
#guard resolve ({ childRule with isDefault := false } :: rules) [] [[7]] eqByte
  (superclasses := diamond) == some (.project 0 (.instanceRule 7 []))

private def kinds : Kinds := {
  constructorKind := fun
    | 0 => some .type
    | 1 => some (.arrow .type .type)
    | _ => none
  traitKinds := fun
    | 0 => some [.type]
    | 4 => some [.arrow .type .type]
    | _ => none
}

private def monadOption : Goal := ⟨4, [.constructor 1 []]⟩
private def monadAppliedOption : Goal := ⟨4, eqOption.args⟩

#guard (resolveKinded kinds [⟨9, monadOption, [], true⟩] [] [] monadOption).isSome
#guard (resolveKinded kinds [⟨9, monadAppliedOption, [], true⟩] [] []
  monadAppliedOption).isNone

#guard (resolve [childRule] [] [] eqByte (superclasses := [(3, 0), (0, 3)])).isNone

-- A conflicting default invalidates the package even at an unrelated lookup.
private def typedRules : List Rule := [⟨1, eqByte, [], true⟩, ⟨9, monadOption, [], true⟩]
#guard (resolveKinded kinds (⟨10, eqByte, [], true⟩ :: typedRules) [] []
  monadOption).isNone

-- The overlap check considers a generic head, even if its prerequisites cannot resolve.
private def typedGeneric : Rule := ⟨11, ⟨0, [.variable 0]⟩, [⟨0, [.constructor 1 [.variable 0]]⟩], true⟩
private def kindsWithVariable :=
  { kinds with ruleVariableKind := fun _ _ => some .type }
#guard (resolveKinded kindsWithVariable (typedGeneric :: typedRules) [] []
  monadOption).isNone

-- Repeated variables constrain the entire instance head.
private def pairKinds : Kinds :=
  { kindsWithVariable with constructorKind := fun
      | 2 => some .type
      | 3 => some (.arrow .type (.arrow .type .type))
      | id => kinds.constructorKind id }
private def repeated : Rule :=
  ⟨12, ⟨0, [.constructor 3 [.variable 0, .variable 0]]⟩, [], true⟩
private def heterogeneous : Goal :=
  ⟨0, [.constructor 3 [.constructor 0 [], .constructor 2 []]]⟩
#guard resolveKinded pairKinds [repeated, ⟨13, heterogeneous, [], true⟩] [] []
  heterogeneous == some (.instanceRule 13 [])

end Aethel.TraitResolution

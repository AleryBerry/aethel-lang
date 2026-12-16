import Aethel.Source.EntityMIR

namespace Aethel.Tests.EntityMIRTests

open Aethel.EntityMIR

def litU64 (n : Nat) : Node := ⟨"literal", natTy, toString n, []⟩
def addU64 (l r : Node) : Node := ⟨"binary", natTy, "+", [l, r]⟩
def subU64 (l r : Node) : Node := ⟨"binary", natTy, "-", [l, r]⟩
def mulU64 (l r : Node) : Node := ⟨"binary", natTy, "*", [l, r]⟩

#guard (match (denote [litU64 42] {}).result with | .ok (.int 42) => true | _ => false)
#guard (match (denote [addU64 (litU64 20) (litU64 22)] {}).result with | .ok (.int 42) => true | _ => false)
#guard checkStaticAdmit [addU64 (litU64 20) (litU64 22)] == true
#guard checkStaticAdmit [subU64 (litU64 1) (litU64 2)] == false

def loopProg : List Node :=
  [ ⟨"for", unitTy, "i", [litU64 0, litU64 10, mulU64 ⟨"read", natTy, "i", []⟩ (litU64 2)]⟩ ]

#guard checkStaticAdmit loopProg == true

def spawnProg : List Node :=
  [ ⟨"main", .result natTy, "main",
      [ ⟨"construct", .result (.pool "E"), "p", [litU64 4]⟩
      , ⟨"for", unitTy, "i", [litU64 0, litU64 3, ⟨"spawn", .result (.identity "E"), "p", [litU64 1]⟩]⟩
      ]⟩ ]

#guard checkStaticAdmit spawnProg == true

def overSpawnProg : List Node :=
  [ ⟨"main", .result natTy, "main",
      [ ⟨"construct", .result (.pool "E"), "p", [litU64 2]⟩
      , ⟨"for", unitTy, "i", [litU64 0, litU64 3, ⟨"spawn", .result (.identity "E"), "p", [litU64 1]⟩]⟩
      ]⟩ ]

#guard checkStaticAdmit overSpawnProg == false

example : checkStaticAdmit loopProg = true → AdmitSpec loopProg := (checkStaticAdmit_iff_spec loopProg).mp

end Aethel.Tests.EntityMIRTests

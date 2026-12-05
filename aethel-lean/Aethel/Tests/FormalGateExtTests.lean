import Aethel.Core.ByteHeapSimulation
import Aethel.Layout.TargetMachineAccess
import Aethel.Core.CoreSoundness
import Aethel.Core.EffectfulHigherOrder
import Aethel.Core.GeneralRecursion
import Aethel.Borrow.LinearIndexSolver

namespace Aethel.MeasuredLoop.Tests

private def copyCounter : Statement (Nat × Nat) (fun _ => True) :=
  ⟨fun (counter, _) => (counter, counter), by intros; trivial⟩

private def decrement : Statement (Nat × Nat) (fun _ => True) :=
  ⟨fun (counter, previous) => (counter - 1, previous), by intros; trivial⟩

private def guard (state : Nat × Nat) : Bool := state.1 != 0

example : Runs guard [copyCounter, decrement] (2, 0) (0, 1) := by
  apply Runs.iterate (by decide)
  apply Runs.iterate (by decide)
  exact Runs.exit (by decide)

end Aethel.MeasuredLoop.Tests

namespace Aethel.MeasuredRecursion.Tests

private def count : Nat → Body Nat Nat
  | 0 => .ret 0
  | n + 1 => .call n fun left => .call n fun right => .ret (max left right + 1)

private theorem count_result (n : Nat) : Evaluates count (count n) n := by
  induction n with
  | zero => exact .ret
  | succ n ih =>
    change Evaluates count (.call n fun left => .call n fun right =>
      .ret (max left right + 1)) (n + 1)
    refine .call ih (.call ih ?_)
    simpa using (Evaluates.ret (body := count) (value := n + 1))

example : Steps count (count 3) [] (.ret 3) [] := (count_result 3).smallSteps []

example (n : Nat) : ∃ value, Evaluates count (count n) value := by
  apply total Nat.lt_wfRel.wf count _ n
  intro arg
  cases arg with
  | zero => trivial
  | succ arg =>
    exact ⟨Nat.lt_succ_self arg, fun _ => ⟨Nat.lt_succ_self arg, fun _ => trivial⟩⟩

private def lexCountdown : Nat × Nat → Body (Nat × Nat) Nat
  | (0, 0) => .ret 0
  | (n + 1, 0) => .call (n, 3) fun value => .ret (value + 1)
  | (n, m + 1) => .call (n, m) fun value => .ret (value + 1)

example (arg : Nat × Nat) : ∃ value, Evaluates lexCountdown (lexCountdown arg) value := by
  apply total (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf lexCountdown _ arg
  rintro ⟨n, m⟩
  cases m with
  | zero =>
    cases n with
    | zero => trivial
    | succ n => exact ⟨.left _ _ (Nat.lt_succ_self n), fun _ => trivial⟩
  | succ m =>
    cases n <;> exact ⟨.right _ (Nat.lt_succ_self m), fun _ => trivial⟩

private def finiteCountdown (arg : Fin 4) : Body (Fin 4) (Fin 4) :=
  if arg.val = 0 then .ret 0
  else .call (Fin.ofNat 4 (arg.val - 1)) fun value => .ret (value + 1)

private theorem finiteAccepted : checkFunction (· < ·) finiteCountdown = true := by decide

private def latentSelfCall (arg : Fin 4) : Body (Fin 4) (Fin 4) :=
  if arg.val = 0 then .ret 0
  else .call 0 fun value =>
    if value = 0 then .ret 0 else .call arg fun result => .ret result

example : checkFunction (· < ·) latentSelfCall = false := by decide

example (arg : Fin 4) : ∃ value, Steps finiteCountdown (finiteCountdown arg) [] (.ret value) [] :=
  terminates_smallSteps (measure Fin.val).wf finiteCountdown
    ((checkFunction_exact (· < ·) finiteCountdown).mp finiteAccepted) arg

private abbrev MutualArg := GroupArg 2 4

private def groupSmaller (left right : MutualArg) : Prop := left.2.val < right.2.val

private instance : DecidableRel groupSmaller := fun left right =>
  inferInstanceAs (Decidable (left.2.val < right.2.val))

private def alternating (decrement : Nat) (arg : MutualArg) : Body MutualArg (Fin 2) :=
  if arg.2.val = 0 then .ret arg.1
  else .call (arg.1 + 1, Fin.ofNat 4 (arg.2.val - decrement)) .ret

private theorem groupAdmitted : checkGroup groupSmaller (alternating 1) = true := by decide

example : checkGroup groupSmaller (alternating 0) = false := by decide

example (arg : MutualArg) : ∃ value, Steps (alternating 1) (alternating 1 arg) [] (.ret value) [] :=
  terminates_smallSteps (measure (fun arg : MutualArg => arg.2.val)).wf (alternating 1)
    ((checkGroup_exact groupSmaller _).mp groupAdmitted) arg

end Aethel.MeasuredRecursion.Tests

namespace Aethel.LinearIndexSolver.Tests

private def overflowEnv : Nat → BitVec 8
  | 0 => 31
  | _ => 8

private def rowPlusColumn : LawAutoProver.LinearForm := ⟨0, [(0, 8), (1, 1)]⟩

example : noWrapLinear overflowEnv rowPlusColumn = false := by decide
example : (wordEval overflowEnv rowPlusColumn).toNat = 0 := by decide

private def tileCoordinates (tile lane : BitVec 8) : Nat → BitVec 8
  | 0 => tile
  | _ => lane

example : (wordEval (tileCoordinates 14 15) (rowMajorForm 16)).toNat <
    (wordEval (tileCoordinates 15 0) (rowMajorForm 16)).toNat :=
  rowMajorWord_lt (by decide) (by decide) (by decide) (by decide)

private def rowColumn : LawAutoProver.LawExpr := .add (.mulConst 8 (.var 0)) (.var 1)
private def firstSlice : Slice := ⟨rowColumn, .add rowColumn (.const 1)⟩
private def secondSlice : Slice :=
  ⟨.add rowColumn (.const 1), .add rowColumn (.const 2)⟩

example {index : Nat} :
    ¬ ((⟨11, 12⟩ : Interval).Contains index ∧ (⟨12, 13⟩ : Interval).Contains index) :=
  certifyDisjoint_sound (env := tileCoordinates 1 3) (left := firstSlice) (right := secondSlice)
    (by decide) (by decide) (by decide)

example : firstSlice.resolve overflowEnv = none := by decide

end Aethel.LinearIndexSolver.Tests

namespace Aethel.OriginSet.Tests

open Core

private def caller : State :=
  (({} : State).addAllocation 0 [11, 23]).addHandle 5 ⟨⟨0, 0⟩, .shared⟩
    |>.addHandle 6 ⟨⟨0, 1⟩, .exclusive⟩

private def origins : OriginSet := [.param 0, .param 1]

example : OriginSet.check origins [5, 6] caller ⟨9, ⟨0, 0⟩, .shared⟩ = true := by decide
example : OriginSet.check origins [5, 6] caller ⟨9, ⟨0, 1⟩, .shared⟩ = true := by decide
example : OriginSet.check origins [5, 6] caller ⟨9, ⟨0, 0⟩, .exclusive⟩ = false := by decide
example : OriginSet.check [.fresh] [5, 6] caller ⟨9, ⟨0, 0⟩, .shared⟩ = false := by decide

example (guard : Bool) :
    (ViewReturn.branch guard (.argument (.param 0)) (.argument (.param 1))).admitted origins =
      true := rfl

example :
    (ViewReturn.branch true (.argument (.param 0)) (.argument .fresh)).admitted origins =
      false := rfl

example :
    (ViewReturn.branch false (.argument (.param 0)) (.argument (.param 2))).admitted origins =
      false := rfl

private def alternatives : ViewReturn := .branch false (.argument (.param 0)) (.argument (.param 1))

example : alternatives.checkCaller origins [5, 6] caller .shared = true := by decide
example : alternatives.checkCaller origins [5, 6] caller .exclusive = false := by decide
example : alternatives.checkCaller origins [5, 99] caller .shared = false := by decide

example : alternatives.resolveChecked origins [5, 6] caller .shared 9 =
    some (.param 1, ⟨9, ⟨0, 1⟩, .shared⟩) := by decide

example : alternatives.resolveChecked origins [5, 5] caller .shared 9 =
    some (.param 1, ⟨9, ⟨0, 0⟩, .shared⟩) := by decide

example : alternatives.resolveChecked origins [99, 6] caller .shared 9 = none := by decide

end Aethel.OriginSet.Tests

namespace Aethel.ScopedCallback.Tests

open Core

private def position : ByteLocation := ⟨0, 0⟩
private def root : Handle := ⟨position, .exclusive⟩
private def initial : State := (({} : State).addAllocation 0 [11, 23]).addHandle 5 root
private def entered : State := initial.addView ⟨9, position, .exclusive⟩
private def returned : State := entered.store position 37
private def finalState : State := returned.removeView 9

private theorem applies : Applies (.write 37 (.ret .unit)) 5 9 .exclusive
    initial finalState .unit := by
  refine .invoke (root := root) (entered := entered) (returned := returned) rfl
    (execute_sound (by decide)) ?_ (execute_sound (by decide))
  exact .write (view := ⟨9, position, .exclusive⟩) rfl rfl
    (execute_sound (by decide)) .ret

example : finalState.view 9 = none := applies.released
example : finalState.byte position = some 37 := by decide
example : finalState.byte ⟨0, 1⟩ = some 23 := by decide

end Aethel.ScopedCallback.Tests

namespace Aethel.TargetMachineAccess.Tests

open CacheLayout

example : (wordAddress 32 (2 ^ 32 - 24) (collectionSlot .aos 3 2 2 1) 4).toNat =
    2 ^ 32 - 4 :=
  (targetWordAccess_refines_natAccess (layout := .aos) (by trivial)
    (by decide) (by decide) (by decide) (by decide)).1

example : (wordAddress 64 (2 ^ 64 - 24) (collectionSlot .soa 3 2 2 1) 4).toNat =
    2 ^ 64 - 4 :=
  (targetWordAccess_refines_natAccess (layout := .soa) (by trivial)
    (by decide) (by decide) (by decide) (by decide)).1

example : (wordAddress 64 128 (collectionSlot (.aosoa 16) 32 2 16 1) 4).toNat % 64 = 0 :=
  aosoa_wordTile_aligned (tile := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide)

example : (BitVec.ofNat 64 128 + wordSlot 64 32 2 17 1 (.aosoa 16) * 4).toNat =
    128 + collectionSlot (.aosoa 16) 32 2 17 1 * 4 :=
  wordLayoutAccess_exact (layout := .aosoa 16) (show 0 < 16 by decide) (by decide) (by decide)
    (by decide) (by decide) (by intro tile equal; cases equal; decide) (by decide)

example :
    (BitVec.ofNat 32 (2 ^ 32 - 24) + wordSlot 32 3 2 2 1 .aos * 4 + 3).toNat =
      2 ^ 32 - 1 :=
  wordLayoutByte_exact (layout := .aos) (by trivial) (by decide)
    (by decide) (by decide) (by decide) (by intro tile equal; cases equal) (by decide)

end Aethel.TargetMachineAccess.Tests

namespace Aethel.PackedControl.Tests

open AutomaticLayout

def run : IO Unit := do
  let linearSum : Functional.Term [] .nat :=
    .natAdd (.natScale 8 (.byteToNat (.byte 17))) (.byteToNat (.byte 5))
  let facts : Structured.BranchFacts [] := []
  unless facts.natUpper linearSum == some 141 &&
      ((facts.byteCandidates (.natToByte linearSum)).map Fin.val).max? == some 141 &&
      facts.checkArms (.natLt linearSum (.nat 256)) (fun _ => true) (fun _ => false) &&
      !facts.checkArms (.natLt linearSum (.nat 141)) (fun _ => true) (fun _ => false) do
    throw (IO.userError "formal gate: linear capture bounds")
  let schema : PackedSchema := .record [
    (.mayShareByte, .value (.raw 8) ⟨1, 1⟩),
    (.mayShareByte, .value (.tagged [.raw 0, .raw 0]) ⟨1, 1⟩)]
  let some record := PackedRecord.plan .natural schema 0
    | throw (IO.userError "formal gate: packed control layout")
  let some initial := record.allocate {} (fun path => if path == [0] then some 3 else some 0)
    | throw (IO.userError "formal gate: packed control allocation")
  let some (scope, opened) := initial.openScope [] .exclusive
    | throw (IO.userError "formal gate: packed control scope")
  let mut commands : List Command := [
    .branch [0] (· == 3) [.write [1] 1] [.write [1] 0],
    .loop [0] (· != 0) [.write [0] 0]]
  let mut memory := opened
  for _ in [:5] do
    let some (remaining, next) := advance scope commands memory
      | throw (IO.userError "formal gate: packed control step")
    commands := remaining
    memory := next
  unless commands.isEmpty && memory.readInScope scope [0] == some 0 &&
      memory.readInScope scope [1] == some 1 && memory.generation [1] == 1 do
    throw (IO.userError "formal gate: packed control result")
  let some closed := memory.closeScope scope
    | throw (IO.userError "formal gate: packed control close")
  if closed.scopeActive scope then
    throw (IO.userError "formal gate: packed control leaked scope")

end Aethel.PackedControl.Tests

namespace Aethel.SourceVerification.Tests

private def conditionalViewSource : String :=
  "type Pair { left: u8, right: u8, }\n" ++
  "fn choose(pair: Pair ~>.{left, right}) -> View(u8, Shared) {\n" ++
  "  return if pair.left == 0 { pair.right } else { pair.left }\n" ++
  "}\n" ++
  "fn main() -> u8 { let mut pair = Pair { left: 0, right: 7, }; pair.right }"

private def checkConditionalViewParser : IO Unit := do
  let .ok source := parseSource (tokens conditionalViewSource)
    | throw (IO.userError "conditional view return did not parse")
  let [⟨_, _, _, _, .viewIf .shared guard .equal (.literal 0) yes no, []⟩] := source.functions
    | throw (IO.userError "conditional view return lost its branch")
  unless (guard.tokens, yes.tokens, no.tokens) ==
      (["pair", ".", "left"], ["pair", ".", "right"], ["pair", ".", "left"]) do
    throw (IO.userError "conditional view return changed a field")

#eval checkConditionalViewParser

private def checkRecordParameterParser : IO Unit := do
  let input := tokens (conditionalViewSource
    |>.replace "pair: Pair ~>.{left, right}" "pair: Pair ~>.{left}, other: Pair ~>.{right}"
    |>.replace "{ pair.right } else" "{ other.right } else")
  let .ok source := parseSource input
    | throw (IO.userError "multiple record parameters did not parse")
  let [helper] := source.functions
    | throw (IO.userError "missing helper declaration")
  let [other] := helper.additionalParameters
    | throw (IO.userError "missing second record parameter")
  unless helper.parameter == "pair" && helper.paths == ["left"] &&
      other.name == "other" && other.paths == ["right"] && source.tokens == input do
    throw (IO.userError "record parameter names or contracts changed")

private def checkRecordCallParser : IO Unit := do
  let input := tokens (conditionalViewSource
    |>.replace "pair: Pair ~>.{left, right}" "pair: Pair ~>.{left}, other: Pair ~>.{right}"
    |>.replace "{ pair.right } else" "{ other.right } else"
    |>.replace "; pair.right }"
      "; let mut other = Pair { left: 5, right: 9, }; let loan = choose(pair, other); pair.right = loan; pair.right }")
  let .ok source := parseSource input
    | throw (IO.userError "multiple record call did not parse")
  let [other] := source.additionalRecords
    | throw (IO.userError "missing second record initializer")
  let .bindViewMany binding callee first [second] _ := source.body
    | throw (IO.userError "missing multiple record call")
  unless other.name == "other" && binding == "loan" && callee == "choose" &&
      first == "pair" && second == "other" && source.tokens == input do
    throw (IO.userError "record call did not preserve argument order")
  let [helper] := source.functions
    | throw (IO.userError "missing view helper")
  let [secondParameter] := helper.additionalParameters
    | throw (IO.userError "missing second parameter contract")
  let firstParameter : RecordParameter := ⟨helper.parameter, helper.paths⟩
  let .ok left := resolveCallerField source other firstParameter secondParameter ⟨"pair", "left"⟩
    | throw (IO.userError "first caller field did not resolve")
  let .ok right := resolveCallerField source other firstParameter secondParameter ⟨"other", "right"⟩
    | throw (IO.userError "second caller field did not resolve")
  unless left.val.1.handle source.fields.length left.val.2 == 0 &&
      right.val.1.handle source.fields.length right.val.2 == 3 do
    throw (IO.userError "record-specific field handles did not match the entry layout")
  if let .ok _ := resolveCallerField source other firstParameter secondParameter ⟨"other", "left"⟩ then
    throw (IO.userError "caller field resolution bypassed the second parameter contract")

#eval checkRecordCallParser

#eval checkRecordParameterParser

end Aethel.SourceVerification.Tests

namespace Aethel.SourceVerification.Tests

open Core

example :
    (do
      let entered ← Core.run {} (twoRecordEntry [11, 12] [21, 22])
      let left := ViewReturn.argument (.param 0)
      let right := ViewReturn.argument (.param 1)
      let origins : OriginSet := [.param 0, .param 1]
      let yes ← (ViewReturn.branch true left right).resolveChecked origins [1, 3] entered .shared 9
      let no ← (ViewReturn.branch false left right).resolveChecked origins [1, 3] entered .shared 9
      pure (yes.2.location, no.2.location)) = some (⟨0, 1⟩, ⟨1, 1⟩) := by decide

end Aethel.SourceVerification.Tests

namespace Aethel.SourceVerification.Tests

open Core

example :
    (do
      let entered ← Core.run {} (recordEntries 0 0 [[11, 12], [], [31], [41, 42]])
      let first ← entered.handle 1
      let third ← entered.handle 2
      let fourth ← entered.handle 3
      pure [first.location, third.location, fourth.location]) =
    some [⟨0, 1⟩, ⟨2, 0⟩, ⟨3, 0⟩] := by decide

end Aethel.SourceVerification.Tests

namespace Aethel.SourceVerification.Tests

open Core Functional Structured TwoRecordReturn

private def checkSourceContinuation : IO Unit := do
  let input := "type Pair { cell: u8, } " ++
    "fn choose(x: Pair ~>.{cell}, y: Pair ~>.{cell}) -> View(u8, Shared) { y.cell } " ++
    "fn main() -> u8 { let mut first = Pair { cell: 0, }; let mut second = Pair { cell: 17, }; " ++
    "let loan = choose(first, second); first.cell = loan; first.cell }"
  let .ok source := parseSource (tokens input)
    | throw (IO.userError "source continuation fixture did not parse")
  let .ok verified := TwoRecordReturn.verify source none
    | throw (IO.userError "source continuation fixture did not verify")
  let later : RawCode := .instruction (.alloc 2 [0])
    (.instruction (.alias 0 2 0 .exclusive)
      (.write (.handle 0) (.var 0)
        (.instruction (.read 0) (.instruction (.destroy 2) .finish))))
  let .ok accepted := checkContinuation verified later
    | throw (IO.userError "fresh continuation rejected")
  let some (_, final) := runCode (Env.empty.extend (ty := .byte) accepted.value)
      accepted.handoff accepted.code
    | throw (IO.userError "fresh continuation did not execute")
  unless final.observations.head? == some 17 do
    throw (IO.userError "continuation lost the source result")
  let .error .resourceConflict :=
    checkContinuation verified (.instruction (.alloc 0 [0]) (.instruction (.destroy 0) .finish))
    | throw (IO.userError "continuation reused a retired record owner")
  let .ok handoff := checkContinuation verified .finish
    | throw (IO.userError "packed handoff rejected")
  let schema : AutomaticLayout.PackedSchema := .value (.raw 8) ⟨1, 1⟩
  let values := fun (byte : UInt8) (_ : List Nat) => some byte.toNat
  let some record := AutomaticLayout.PackedRecord.plan .natural schema 2
    | throw (IO.userError "packed handoff layout failed")
  let some memory := handoff.allocatePacked record values
    | throw (IO.userError "packed handoff allocation failed")
  unless memory.heap.byte ⟨2, 0⟩ == some 17 do
    throw (IO.userError "packed handoff lost the source byte")
  let some (scope, opened) := memory.openScope [] .exclusive
    | throw (IO.userError "packed handoff scope failed")
  let commands : List PackedControl.Command := [
    .branch [] (· == 17) [.write [] 29] [.write [] 0]]
  unless (PackedControl.run scope 1 commands opened).isNone do
    throw (IO.userError "packed continuation accepted incomplete execution")
  let some updated := PackedControl.run scope 2 commands opened
    | throw (IO.userError "packed continuation did not finish")
  unless updated.readInScope scope [] == some 29 do
    throw (IO.userError "packed continuation ignored the initialized byte")
  let some finished := closePackedContinuation scope updated
    | throw (IO.userError "packed continuation did not clean up")
  unless finished.allocations.isEmpty && finished.views.isEmpty && finished.issued.contains 2 do
    throw (IO.userError "packed continuation left live resources or lost the retired owner")
  let some retired := AutomaticLayout.PackedRecord.plan .natural schema 0
    | throw (IO.userError "retired packed layout failed")
  unless (handoff.allocatePacked retired values).isNone do
    throw (IO.userError "packed handoff reused a retired record owner")
  let packedInput := "type Pair { first: u8, second: u8, } " ++
    "type Sample { flag: u1, pair: Pair, head: u17, } " ++
    "fn main() -> u8 { let mut row = Sample { flag: 1, pair: Pair { first: 7, second: 9, }, head: 131071, }; " ++
    "view exclusive pair = row.pair { pair.first = 255; }; row.pair.second }"
  let .ok packed := SourcePacked.verify packedInput
    | throw (IO.userError "packed source replay fixture did not verify")
  let .ok replayed := handoff.replayPackedSource packed 2
    | throw (IO.userError "packed source replay with fresh owner failed")
  unless replayed.final.observations.head? == some 9 && replayed.finished.allocations.isEmpty do
    throw (IO.userError "packed source replay did not return 9 and clean up")
  let .error .resourceConflict := handoff.replayPackedSource packed 0
    | throw (IO.userError "packed source replay accepted a retired owner")
  let template := "type Row { cell: u8, } " ++
    "fn main() -> u8 { let mut row = Row { cell: @incoming, }; row.cell }"
  let .ok transferred := handoff.replayPackedTemplate template 2
    | throw (IO.userError "packed source template rejected the handoff byte")
  unless transferred.replayed.final.observations.head? == some 17 do
    throw (IO.userError "packed source template lost the handoff byte")
  let .error (.syntax _) := instantiatePackedTemplate "@incoming @incoming" (17 : UInt8)
    | throw (IO.userError "packed source template accepted two input markers")

#eval checkSourceContinuation

end Aethel.SourceVerification.Tests

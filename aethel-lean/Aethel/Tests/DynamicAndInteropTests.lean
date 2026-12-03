import Aethel.Layout.DynamicMemory
import Aethel.Layout.SegmentedAoSoA
import Aethel.Math.StdContainers
import Aethel.Laws.MIRValidator
import Aethel.RustInterop.CargoInterop
import Aethel.RustInterop.ProcMacroInterop
import Aethel.RustInterop.RustDataLifting
import Aethel.RustInterop.RustInteropPerf

namespace Aethel.Tests.DynamicAndInterop

open Aethel Aethel.Core Aethel.CacheLayout Aethel.DynamicMemory Aethel.StdContainers Aethel.MIRValidator Aethel.CargoInterop Aethel.ProcMacroInterop Aethel.RustDataLifting Aethel.RustInteropPerf

private def require (msg : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def runDynamicMemoryTests : IO Unit := do
  require "initial growCap 0 == 8" (growCap 0 == 8)
  require "double growCap 8 == 16" (growCap 8 == 16)
  require "aosoaTileCap 8 10 == 2" (aosoaTileCap 8 10 == 2)

  let stFree : Core.State := { allocations := [⟨0, [1, 2, 3, 4]⟩], issued := [0] }
  require "unreserved owner permits realloc/drop" (checkUnreserved stFree 0)

  let stPinned : Core.State :=
    { allocations := [⟨0, [1, 2, 3, 4]⟩], views := [⟨9, ⟨0, 1⟩, .shared⟩], issued := [0] }
  require "active view blocks realloc/drop" (!checkUnreserved stPinned 0)

  -- Three-way Perceus in-place push + migration across AoS, DynSoA, DynAoSoA(8)
  let initTbl : ScalarTable := fun _ _ => 0
  let row0 : Nat → Nat := fun f => f + 10
  let row1 : Nat → Nat := fun f => f + 20
  for lay in [CollectionLayout.aos, CollectionLayout.soa, CollectionLayout.aosoa 8] do
    let s0 : SlotStore := fun _ => 0
    let s1 := pushSlotInPlace lay 8 2 0 row0 s0
    let s2 := pushSlotInPlace lay 8 2 1 row1 s1
    require "in-place push writes row0 and row1"
      (s2 (dynVecSlot lay 8 2 0 0) == 10 &&
       s2 (dynVecSlot lay 8 2 0 1) == 11 &&
       s2 (dynVecSlot lay 8 2 1 0) == 20 &&
       s2 (dynVecSlot lay 8 2 1 1) == 21)
    let mig := migrateStore lay 8 16 2 2 s2 (fun _ => 0)
    require "realloc migration preserves all slots across growCap"
      (mig (dynVecSlot lay 16 2 0 0) == 10 &&
       mig (dynVecSlot lay 16 2 0 1) == 11 &&
       mig (dynVecSlot lay 16 2 1 0) == 20 &&
       mig (dynVecSlot lay 16 2 1 1) == 21)
    let _ := initTbl

  require "autoScopeDrop unmoved emits destroy" (emitScopeDrop false 3 == [.destroy 3])
  require "autoScopeDrop moved emits empty" (emitScopeDrop true 3 == [])

private def runSegmentedGrowthTests : IO Unit := do
  let row (value : UInt8) : SegmentedAoSoA.Row := fun field => value + UInt8.ofNat field
  let some (initial, one) := SegmentedAoSoA.push {} {} 2 2 0 (row 17)
    | throw (IO.userError "segmented growth allocates its first tile")
  for mode in [AccessMode.shared, .exclusive] do
    let some borrowed := Core.run initial [.alias 0 0 0 .exclusive, .reserve 0 0 mode]
      | throw (IO.userError "borrow an earlier row before append")
    let some (inTile, two) := SegmentedAoSoA.push borrowed one 2 2 1 (row 23)
      | throw (IO.userError "append to a spare lane with a live view")
    require "spare-lane append preserves the original view and initializes both fields"
      (two.tiles == #[0] && inTile.issued == [0] &&
        (execute inTile (.readView 0)).map State.observations == some [17] &&
        SegmentedAoSoA.get inTile two 2 2 1 0 == some 23 &&
        SegmentedAoSoA.get inTile two 2 2 1 1 == some 24)
    require "growth rejects a previously issued tile owner"
      ((SegmentedAoSoA.push inTile two 2 2 0 (row 42)).isNone)
    let some (grown, three) := SegmentedAoSoA.push inTile two 2 2 1 (row 42)
      | throw (IO.userError "append at a tile boundary with a live view")
    require "new-tile append preserves the original view and initializes the new row"
      (three.tiles == #[0, 1] && three.length == 3 &&
        (execute grown (.readView 0)).map State.observations == some [17] &&
        SegmentedAoSoA.get grown three 2 2 1 1 == some 24 &&
        SegmentedAoSoA.get grown three 2 2 2 1 == some 43)
    require "active views still block conflicting writes and destruction"
      ((execute grown (.write 0 99)).isNone && (execute grown (.destroy 0)).isNone)
    if mode == .exclusive then
      require "exclusive view still authorizes mutation after growth"
        ((execute grown (.writeView 0 99)).bind (fun state =>
          SegmentedAoSoA.get state three 2 2 0 0) == some 99)
  let some pinnedLane := Core.run initial [.alias 1 0 1 .exclusive, .reserve 1 1 .shared]
    | throw (IO.userError "reserve a spare byte through the raw byte machine")
  require "append rejects a write to a reserved spare byte"
    ((SegmentedAoSoA.push pinnedLane one 2 2 1 (row 23)).isNone)
  let some retired := Core.run {} [.alloc 6 [], .destroy 6]
    | throw (IO.userError "retire an allocation before append")
  require "growth rejects a retired allocation identity"
    ((SegmentedAoSoA.push retired {} 2 2 6 (row 17)).isNone)

private def runStdContainerTests : IO Unit := do
  require "SwissTable load 14/16 valid" (checkSwissLoad 14 16)
  require "SwissTable load 15/16 exceeds 7/8" (!checkSwissLoad 15 16)

  let m0 : FlatMap Nat Nat := FlatMap.empty
  let m1 := m0.insert 42 100
  let m2 := m1.insert 7 200
  let m3 := m2.remove 42
  require "FlatMap insert/lookup/remove semantics"
    (m2.lookup 42 == some 100 && m2.lookup 7 == some 200 &&
     m3.lookup 42 == none && m3.lookup 7 == some 200)

  let d0 : RingDeque Nat := RingDeque.empty
  let d1 := (d0.pushBack 10).pushBack 20
  let d2 := d1.pushFront 5
  require "RingDeque pushFront/popFront FIFO order"
    (match d2.popFront with
     | some (x, rest) => x == 5 && rest.popBack.map Prod.fst == some 20
     | none => false)
  require "ringIndex wraps within capacity" (ringIndex 14 16 3 == 1)

private def runDynVecMIRTests : IO Unit := do
  let validMir :=
    "mir_version 1\n" ++
    "dyn_vec Particles aosoa 8 3 8\n" ++
    "fn dyn_realloc_ok\n" ++
    "  alloc 0 8\n" ++
    "  alloc 1 16\n" ++
    "  destroy 0\n" ++
    "  destroy 1\n" ++
    "end_fn\n"
  match validateMIRText validMir with
  | .ok cert =>
    require "dyn_vec + realloc MIR accepted" (cert.functionCount == 1)
  | .error e =>
    throw (IO.userError s!"expected valid dyn_vec MIR, got error: {e}")

  let badReallocMir :=
    "mir_version 1\n" ++
    "dyn_vec Particles soa 2 8\n" ++
    "fn realloc_with_active_view\n" ++
    "  alloc 0 8\n" ++
    "  alias 0 0 0 shared\n" ++
    "  reserve 0 0 shared\n" ++
    "  destroy 0\n" ++
    "end_fn\n"
  match validateMIRText badReallocMir with
  | .ok _ => throw (IO.userError "expected realloc under active view to be rejected")
  | .error _ => pure ()

private def runCargoInteropTests : IO Unit := do
  let st : Core.State := { allocations := [⟨0, [0x48, 0x69, 0x21]⟩], issued := [0] }
  require "valid UTF-8 borrowed &str accepted"
    (checkRustStr st ⟨⟨0, 0, 3, 1, 1, .shared, false⟩, [0x48, 0x69, 0x21]⟩)
  require "invalid UTF-8 rejected"
    (!checkRustStr st ⟨⟨0, 0, 1, 1, 1, .shared, false⟩, [0xFF]⟩)
  require "exclusive &mut str rejected"
    (!checkRustStr st ⟨⟨0, 0, 0, 1, 1, .exclusive, false⟩, []⟩)

  let okCb : AethelCallbackSpec := ⟨"greet_person", 0, false, [.borrowedStr], .unit⟩
  let badCb : AethelCallbackSpec := ⟨"leaky_cb", 1, false, [.borrowedStr], .unit⟩
  require "stateless Aethel -> Rust callback accepted" (checkStatelessCallback okCb)
  require "capturing callback rejected" (!checkStatelessCallback badCb)

  let bevyDep : CargoDepSpec := ⟨"bevy", true, false, false, ["bevy_state"]⟩
  let manifest : ProjectManifestSpec := ⟨"bevy_hello", "src/main.aethel", [bevyDep]⟩
  require "valid Cargo manifest accepted" (checkManifestValid manifest)
  require "declared crate bevy allowed" (checkCrateTargetDeclared manifest "bevy")
  require "undeclared crate rejected" (!checkCrateTargetDeclared manifest "tokio")

private def runProcMacroInteropTests : IO Unit := do
  let serdeDerive : RustMacroAttachment := .deriveTrait (some "serde") "Serialize"
  let serdeHelper : RustMacroAttachment := .inertHelperAttr "serde" "rename = \"target_fps\""
  let reprAttr : RustMacroAttachment := .inertHelperAttr "repr" "packed"
  let badAttr : RustMacroAttachment := .rewritingAttrMacro "tokio::main"
  require "derive + serde helper allowed on flat record"
    (checkMirroredRecordDerives true [serdeDerive, serdeHelper])
  require "non-flat record derive rejected"
    (!checkMirroredRecordDerives false [serdeDerive])
  require "repr helper override rejected" (!checkMacroAttachment reprAttr)
  require "rewriting attribute macro rejected" (!checkMacroAttachment badAttr)

  let depSerde : CargoDepSpec := ⟨"serde", true, false, false, ["derive"]⟩
  let manifest : ProjectManifestSpec := ⟨"ecs_app", "src/main.aethel", [depSerde]⟩
  require "declared serde derive accepted" (checkAttachmentCrateDeclared manifest serdeDerive)
  require "undeclared bevy derive rejected"
    (!checkAttachmentCrateDeclared manifest (.deriveTrait (some "bevy") "Component"))

  let extCb : ExtendedCallbackSpec :=
    ⟨"move_entities", 0, false,
      [.borrowedFlatView .exclusive 8 4, .borrowedSlice .shared 4 4], .unit⟩
  require "extended view/slice callback accepted" (checkExtendedCallback extCb)

private def runRustDataLiftingTests : IO Unit := do
  require "closedOpaque selects bitPackedIso"
    (selectLiftStrategy .closedOpaque true == .bitPackedIso)
  require "fieldProjected selects permutedZeroPad"
    (selectLiftStrategy .fieldProjected true == .permutedZeroPad)
  require "cAbiPinned selects flatPinned"
    (selectLiftStrategy .cAbiPinned true == .flatPinned)
  require "rustBoolIsoU1 round-trips"
    (rustBoolIsoU1.fromRep (rustBoolIsoU1.toRep true) == true &&
     rustBoolIsoU1.fromRep (rustBoolIsoU1.toRep false) == false)
  require "rustOptionBoolIsoU2 round-trips"
    (rustOptionBoolIsoU2.fromRep (rustOptionBoolIsoU2.toRep (some true)) == some true &&
     rustOptionBoolIsoU2.fromRep (rustOptionBoolIsoU2.toRep none) == none)

  let pairLens : Lens (Nat × Nat) Nat :=
    { get := (·.1)
      put := fun p a => (a, p.2)
      put_get := fun _ _ => rfl
      get_put := fun _ => rfl
      put_put := fun _ _ _ => rfl }
  let resPair := runLensBracket pairLens (· + 5) (10, 99)
  require "Lens bracket updates target and preserves sibling"
    (resPair.1 == 15 && resPair.2 == 99)

  let validMIR := "mir_version 1\nlifted_rust Foo bit_packed closed_opaque 24 8\n"
  match validateMIRText validMIR with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"expected valid lifted_rust MIR, got error: {e}"

  let badObsMIR := "mir_version 1\nlifted_rust Bar bit_packed field_projected 24 8\n"
  match validateMIRText badObsMIR with
  | .ok _ => throw <| IO.userError "expected bit_packed + field_projected MIR to fail"
  | .error _ => pure ()

  let badSizeMIR := "mir_version 1\nlifted_rust Baz permuted_flat closed_opaque 16 24\n"
  match validateMIRText badSizeMIR with
  | .ok _ => throw <| IO.userError "expected liftedSize > flatSize MIR to fail"
  | .error _ => pure ()

private def runRustInteropPerfTests : IO Unit := do
  let cbExpr : AethelCallbackExpr := .bin .addSat (.bin .mulSat (.var 0) (.constU64 3)) (.constU64 1)
  match lowerCallbackCandidate (.pureScalar cbExpr) with
  | some rk =>
    let res := evalRustInlineScalar (fun _ => 10) (fun _ => 0) rk
    require "pure scalar callback specializes to identical result" (res == some 31)
  | none => throw <| IO.userError "expected pure scalar callback to inline"

  require "impure callback rejected from inlining"
    (lowerCallbackCandidate .impureExternal == none)

  let lits : List PackedFlagLit :=
    [.pos ⟨0, by decide⟩, .neg ⟨1, by decide⟩, .pos ⟨2, by decide⟩]
  match compileBitmask lits with
  | some (m, e) =>
    require "compileBitmask matches evalFlagConj on 0b00000101"
      (((0b00000101#8 &&& m) == e) == evalFlagConj 0b00000101#8 lits && evalFlagConj 0b00000101#8 lits)
    require "compileBitmask rejects 0b00000111"
      (((0b00000111#8 &&& m) == e) == evalFlagConj 0b00000111#8 lits && !evalFlagConj 0b00000111#8 lits)
  | none => throw <| IO.userError "expected valid bitmask compilation"

  let badLits : List PackedFlagLit := [.pos ⟨0, by decide⟩, .neg ⟨0, by decide⟩]
  require "contradictory flags rejected" (compileBitmask badLits == none)

  let cbMIR := "mir_version 1\ninlined_rust_cb reduce_word scalar\ninlined_rust_cb fma_chunk slice_map\ninlined_rust_cb check_pkt record_mask\ninlined_rust_cb fold_pkts slice_fold\nutf8_str bench_regex 0\n"
  match validateMIRText cbMIR with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"expected valid inlined_rust_cb/utf8_str MIR, got error: {e}"

  let badCbMIR := "mir_version 1\ninlined_rust_cb bad_fn unknown_kind\n"
  match validateMIRText badCbMIR with
  | .ok _ => throw <| IO.userError "expected invalid inlined_rust_cb kind to fail"
  | .error _ => pure ()

  let validUtf8Expr : Utf8ProvenanceExpr :=
    .repeatStr (.concat (.verifiedLit [0x49, 0x4E, 0x46, 0x4F]) (.verifiedLit [0xC3, 0xA9])) 4
  require "UTF-8 provenance accepts concat+repeat of valid UTF-8"
    (checkUtf8Provenance validUtf8Expr && isValidUtf8Bytes (evalUtf8ProvenanceExpr validUtf8Expr))

  let badSliceUtf8Expr : Utf8ProvenanceExpr :=
    .rawSlice (.verifiedLit [0xC3, 0xA9]) 0 1
  require "UTF-8 provenance rejects mid-codepoint rawSlice"
    (!checkUtf8Provenance badSliceUtf8Expr && !isValidUtf8Bytes (evalUtf8ProvenanceExpr badSliceUtf8Expr))

  match lowerExtendedCallback (.recordMaskBranch lits (.constU64 42) (.constU64 7)) with
  | some rk =>
    require "recordMaskBranch evaluates identically on matching packed byte"
      (evalExtendedRecordMask (fun _ => 0) (fun _ => 0) 0b00000101#8 rk == some 42)
    require "recordMaskBranch evaluates identically on non-matching packed byte"
      (evalExtendedRecordMask (fun _ => 0) (fun _ => 0) 0b00000111#8 rk == some 7)
  | none => throw <| IO.userError "expected recordMaskBranch to compile"

  require "impure slice fold rejected from callback specialization"
    (lowerExtendedCallback .impureSliceEscape == none)

def run : IO Unit := do
  runDynamicMemoryTests
  runSegmentedGrowthTests
  runStdContainerTests
  runDynVecMIRTests
  runCargoInteropTests
  runProcMacroInteropTests
  runRustDataLiftingTests
  runRustInteropPerfTests

end Aethel.Tests.DynamicAndInterop

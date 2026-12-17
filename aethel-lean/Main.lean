import Aethel.Source.EntityMIR
import Aethel.Laws.Companion
import Aethel.Laws.Descent
import Aethel.Tests.Tests
import Aethel.Tests.CoreTests
import Aethel.Tests.FunctionalTests
import Aethel.Tests.StructuredTests
import Aethel.Tests.AutomaticLayoutTests
import Aethel.Tests.PackedMIRTests
import Aethel.Tests.RecordRuntimeTests
import Aethel.Tests.FunctionSummariesTests
import Aethel.Tests.BorrowGraphTests
import Aethel.Tests.IterationTests
import Aethel.Tests.CoreASTTests
import Aethel.Tests.RepresentationTests
import Aethel.Tests.CoreSoundnessTests
import Aethel.Tests.BorrowAndStateTests
import Aethel.Tests.LayoutAndCacheTests
import Aethel.Tests.CategoricalFusionTests
import Aethel.Tests.ConstitutionalLawTests
import Aethel.Tests.MirAndFfiTests
import Aethel.Tests.TraitBridgeTests
import Aethel.Tests.DynamicAndInteropTests
import Aethel.Tests.IntInferenceTests
import Aethel.Tests.LitmusCorpus
import Aethel.Source.SourceTraitComparison
import Aethel.Source.SourceVerification
import Aethel.Source.SourcePacked
import Aethel.Layout.RecordInvariant
import Aethel.Laws.LawPackage
import Aethel.Laws.PointPackage
import Aethel.Laws.PointSource
import Aethel.Laws.TypedExpression
import Aethel.Laws.TypedCompanion
import Aethel.Laws.PointMIR
import Aethel.Laws.PointRecordSource
import Aethel.Source.SourceLaws
import Aethel.Source.SourcePureLaws
import Aethel.Source.SourceCollection
import Aethel.Source.SourceCollectionLaws
import Aethel.Source.SourceOwnership
import Aethel.Source.SequentialVerification
import Aethel.Native.Correspondence
import Aethel.Native.RetainedPacked
import Aethel.Native.EntityELF
import Aethel.Native.PointELF
import Aethel.Native.PointRecordELF
import Aethel.Native.PointCollectionELF
import Aethel.Native.GeneralPacked
import Aethel.Native.RetainedMixed
import Aethel.Native.FixedExit
import Aethel.Native.FixedArm

open Aethel
open Aethel.LitmusCorpus

private def usage :=
  "Usage: aethel-check [--self-test | --help | <file.mir> | --source <file.aethel> [--model <file.json>]
" ++
  "  | --emit-trait-comparison <file.aethel> | --check-trait-comparison <file.aethel> <file.json>\n" ++
  "  | --emit-fixed-mir <file.aethel>\n" ++
  "  | --emit-source-mir <file.aethel> | --source-mir <file.aethel> <file.mir> [--model <file.json>]\n" ++
  "  | --law-package <entry.aethel> | --source-law <file.aethel> <laws.aethel> | --packed-mir <file.json>\n" ++
  "  | --packed-source <file.aethel> | --emit-packed-mir <file.aethel>\n" ++
  "  | --check-native <file.aethel> <file.mir> <executable> [--model <file.json>]\n" ++
  "  | --verify-typed-proof-source <proof-package.json>\n" ++
  "  | --emit-typed-law-goals <file.aethel>\n" ++
  "  | --typed-proof-driver <file.aethel> <proofs.lean>\n" ++
  "  | --packed-source-mir <file.aethel> <file.json>\n" ++
  "  | --source-chain <producer.aethel> <template.aethel> | --mixed-source <file.aethel> | --mixed-source-mir <file.aethel> <file.json>]"

private def fixedResult (input : String) (status : UInt8) (emit : Bool)
    (candidate : Option String) : IO UInt32 := do
  let expected := FixedProgram.artifact input status
  if let some mir := candidate then
    if mir.trimAscii.toString != expected then
      IO.eprintln "fixed-point MIR differs from the checked source"
      return 1
  if emit then IO.println expected
  else IO.println s!"Source verified (u8 result: {status})"
  return 0

private def checkSourceFile (path : String) (emit : Bool) (mirPath modelPath : Option String := none) : IO UInt32 := do
  let operation := if mirPath.isSome then "Source MIR verification" else "Source verification"
  try
    let input ← IO.FS.readFile path
    let candidate ← mirPath.mapM IO.FS.readFile
    if modelPath.isNone && input.contains "fix64" then
      if let .ok status := FixedProgram.evaluate input then
        return ← fixedResult input status emit candidate
    match checkReferenceSource input candidate with
    | .error err =>
      IO.eprintln s!"{operation} failed: {repr err}"
      return 1
    | .ok verified =>
      if emit then
        IO.println verified.emitMIR
        return 0
      let models ← modelPath.mapM IO.FS.readFile
      match verified.observe models with
      | .error err =>
        IO.eprintln s!"{operation} failed: {repr err}"
        return 1
      | .ok value =>
        IO.println s!"Source verified (u8 result: {value})"
        return 0
  catch err =>
    IO.eprintln s!"{operation} failed: {err}"
    return 1

private def sourceLawBudget : Nat := 65536

private def checkRecordLaws {input : String} (accepted : SourceVerification.Verified input)
    (laws : String) : IO UInt32 := do
  match SourceVerification.checkReturnLaws accepted laws sourceLawBudget with
  | .error err =>
    IO.eprintln s!"Source law verification failed: {repr err}"
    return 1
  | .ok checked =>
    let mut exitCode := 0
    for report in checked.reports do
      let name := report.law.name
      match report.checked with
      | .error err =>
        IO.eprintln s!"Law {name} verification failed: {repr err}"
        exitCode := 1
      | .ok result =>
        match result.verdict with
        | .proved _ =>
          if result.emptyPremise then
            IO.println s!"Law {name} proved vacuously (no initialized input satisfies the guard)"
          else IO.println s!"Law {name} proved for all {256 ^ accepted.mir.fields.length} initialized inputs"
        | .falsified initial value _ _ _ _ =>
          let values := String.intercalate ", " (initial.map (toString ·.toNat))
          IO.eprintln s!"Law {name} is false on [{values}] with result {value}"
          exitCode := 1
    return exitCode

private def displayLawInput : CoreAST.CoreExpr → String
  | .unit => "()"
  | .bool value => toString value
  | .int false 8 value => s!"{value}"
  | .pair left right => s!"({displayLawInput left}, {displayLawInput right})"
  | .inject side _ payload =>
    let constructor := if side then "Ok" else "Err"
    s!"{constructor}({displayLawInput payload})"
  | expression => reprStr expression

private def checkPureLaws {input : String} (accepted : SourceVerification.VerifiedPure input)
    (laws : String) : IO UInt32 := do
  match SourceVerification.parsePureInputLaws laws with
  | .error err =>
    IO.eprintln s!"Source law verification failed: {repr err}"
    return 1
  | .ok parsed =>
    let mut exitCode := 0
    for law in parsed.declarations do
      match SourceVerification.bindPureLaw accepted law sourceLawBudget with
      | .error err =>
        IO.eprintln s!"Law {law.name} verification failed: {repr err}"
        exitCode := 1
      | .ok bound =>
        match bound.verdict with
        | .proved =>
          IO.println s!"Law {law.name} proved for all {bound.count} typed inputs"
        | .falsified code =>
          let witness := displayLawInput (bound.shape.decode code)
          IO.eprintln s!"Law {law.name} is false on {witness} with result {(bound.evaluate code).value}"
          exitCode := 1
    return exitCode

private def checkCollectionLaws {input : String}
    (accepted : SourceVerification.VerifiedCollection input) (laws : String) : IO UInt32 := do
  match SourceVerification.parseCollectionLaws laws with
  | .error err =>
    IO.eprintln s!"Collection law syntax error: {repr err}"
    return 1
  | .ok parsed =>
    let mut status : UInt32 := 0
    for law in parsed.declarations do
      match accepted.observeColumn law.field with
      | .error message =>
        IO.eprintln s!"Law {law.name} verification failed: {message}"
        status := 1
      | .ok observation =>
        if law.kind.check observation.initial observation.current then
          IO.println s!"Law {law.name} proved for the closed collection execution"
        else
          IO.eprintln s!"Law {law.name} is false for the closed collection execution"
          status := 1
    return status

private def checkSourceLawFile (path lawPath : String) : IO UInt32 := do
  try
    let input ← IO.FS.readFile path
    let laws ← IO.FS.readFile lawPath
    match checkReferenceSource input none with
    | .error err =>
      IO.eprintln s!"Source verification failed: {repr err}"
      return 1
    | .ok (.record accepted) => checkRecordLaws accepted laws
    | .ok (.pure accepted) => checkPureLaws accepted laws
    | .ok (.collection accepted) => checkCollectionLaws accepted laws
    | .ok (.twoRecords ..) | .ok (.recursive _) | .ok (.ownership _) | .ok (.rust _) =>
      IO.eprintln "Source law verification requires a supported pure, byte-record, or fixed collection program"
      return 1
  catch err =>
    IO.eprintln s!"Source law verification failed: {err}"
    return 1

private def checkLawPackage (path : String) : IO UInt32 := do
  try
    let pkg ← LawPackage.load path
    let mut code := 0
    unless pkg.equalities.isEmpty do
      match RecordInvariant.checkProgram pkg.source pkg.record pkg.equalities with
      | .error err => IO.eprintln err; code := 1
      | .ok () =>
        for (name, _, _) in pkg.equalities do IO.println s!"Invariant {name} proved for every observed state"
    if pkg.propositions.isEmpty && pkg.equalities.isEmpty then
      IO.println "No laws checked"
    unless pkg.propositions.isEmpty do
      match checkReferenceSource pkg.source none with
      | .error err => IO.eprintln s!"Source verification failed: {repr err}"; return 1
      | .ok verified =>
        for decl in pkg.propositions do
          IO.println s!"Checking {decl.name}"
          let status ← match verified with
            | .record accepted => checkRecordLaws accepted decl.text
            | .pure accepted => checkPureLaws accepted decl.text
            | _ => IO.eprintln "Unsupported law target"; pure 1
          if status != 0 then code := 1
    return code
  catch err =>
    IO.eprintln s!"Law package verification failed: {err}"
    return 1

private def checkPackedMIRFile (path : String) : IO UInt32 := do
  try
    let contents ← IO.FS.readFile path
    match PackedMIR.parse contents with
    | .error err =>
      IO.eprintln s!"Invalid packed MIR: {err}"
      return 1
    | .ok mir =>
      match PackedMIR.validate mir with
      | .ok accepted =>
        IO.println s!"Packed MIR verified (v{mir.version}, bytes={mir.layout.byteCount}, observations={accepted.final.observations.reverse})"
        return 0
      | .error err =>
        IO.eprintln s!"Packed MIR verification failed: {err}"
        return 1
  catch err =>
    IO.eprintln s!"Failed to read '{path}': {err}"
    return 1

private def checkPackedSourceFile (path : String) (emit : Bool)
    (certificate : Option String := none) : IO UInt32 := do
  try
    let input ← IO.FS.readFile path
    let result ← match certificate with
      | none => pure (SourcePacked.verify input)
      | some candidate => do
        let text ← IO.FS.readFile candidate
        pure ((SourcePacked.verifyMIR input text).map SourcePacked.Matched.accepted)
    match result with
    | .error err =>
      IO.eprintln s!"Packed source verification failed: {repr err}"
      return 1
    | .ok proof =>
      if emit then
        IO.println (Lean.toJson proof.mir).compress
      else
        let some value := proof.result
          | IO.eprintln "Packed source returned no value"; return 1
        IO.println s!"Packed source verified ({proof.source.resultKind.spelling} result: {value}, bytes: {proof.mir.layout.byteCount})"
      return 0
  catch err =>
    IO.eprintln s!"Packed source verification failed: {err}"
    return 1

private def checkMixedSourceFile (path : String) (mirPath : Option String := none) : IO UInt32 := do
  try
    let input ← IO.FS.readFile path
    let result ← match mirPath with
      | none => pure (MixedSource.verify input)
      | some artifact => do
        let text ← IO.FS.readFile artifact
        pure ((MixedSource.verifyMIR input text).map MixedSource.Matched.accepted)
    match result with
    | .error err =>
      IO.eprintln s!"Mixed source verification failed: {repr err}"
      return 1
    | .ok accepted =>
      let some result := accepted.packed.result
        | IO.eprintln "Mixed source returned no value"; return 1
      IO.println s!"Mixed source verified ({accepted.packed.source.resultKind.spelling} result: {result})"
      return 0
  catch err =>
    IO.eprintln s!"Mixed source verification failed: {err}"
    return 1

private inductive NativeAdmission where
  | source | mixed | packed

private def admitNativeSourceMIR (path mirPath : String) (format : NativeAdmission) : IO UInt32 := do
  try
    let input ← IO.FS.readFile path
    let candidate ← IO.FS.readFile mirPath
    if let .source := format then
      if input.contains "fix64" then
        if let .ok status := FixedProgram.evaluate input then
          return ← fixedResult input status false (some candidate)
    let admitted := match format with
      | .mixed => (MixedSource.verifyMIR input candidate).bind MixedSource.Matched.nativePlan
      | .packed => (SourcePacked.verifyMIR input candidate).bind MixedSource.nativePackedPlan
      | .source => (checkReferenceSource input (some candidate)).map fun _ => Lean.Json.null
    match admitted with
    | .error error =>
      IO.eprintln s!"Native source MIR admission failed: {repr error}"
      return 1
    | .ok plan =>
      if !plan.isNull then IO.println plan.compress
      return 0
  catch error =>
    IO.eprintln s!"Native source MIR admission failed: {error}"
    return 1

private def checkNativeFiles (sourcePath mirPath binaryPath : String)
    (modelPath : Option String := none) (zigPoint : Bool := false) : IO UInt32 := do
  try
    let source ← IO.FS.readFile sourcePath
    let candidate ← IO.FS.readFile mirPath
    let binary ← IO.FS.readBinFile binaryPath
    if modelPath.isNone && source.contains "fix64" then
      if let .ok _ := FixedProgram.evaluate source then
        match FixedProgram.checkNative source candidate binary with
        | .ok _ => IO.println "Fixed-point native correspondence verified"; return 0
        | .error msg => IO.eprintln msg; return 1
    let verdict ← match modelPath with
      | some path =>
        let model ← IO.FS.readFile path
        pure ((NativeLinuxX86.checkRetainedForeign source candidate binary model).map fun _ => ())
      | none =>
        if let .ok _ := (do
          let mir ← Lean.Json.parse candidate
          let _ ← mir.getObjVal? "schema"
          mir.getObjVal? "layout" : Except String Lean.Json) then
          match NativeLinuxX86.checkRetainedPacked source candidate binary with
          | .ok _ => pure (.ok ())
          | .error _ => pure ((NativeLinuxX86.checkGeneralPacked source candidate binary).map fun _ => ())
        else if let .ok _ := (Lean.Json.parse candidate).bind (·.getObjVal? "producer") then
          pure ((NativeLinuxX86.checkRetainedMixed source candidate binary).map fun _ => ())
        else if let .ok (.str "aethel.entity.v1") := (Lean.Json.parse candidate).bind (·.getObjVal? "format") then
          pure ((NativeLinuxX86.checkEntityELF source candidate binary).map fun _ => ())
        else if let .ok (.str "aethel-record-proof-mir") := (Lean.Json.parse candidate).bind (·.getObjVal? "format") then
          pure ((PointRecordELF.check source candidate binary).map fun _ => ())
        else if let .ok (.str "aethel-point-mir") := (Lean.Json.parse candidate).bind (·.getObjVal? "format") then
          if let .ok (.str "collection") := (Lean.Json.parse candidate).bind (·.getObjVal? "kind") then
            pure ((PointCollectionELF.check source candidate binary).map fun _ => ())
          else if zigPoint then pure ((PointELF.checkPointELF source candidate binary).map fun _ => ())
          else pure ((PointX86.checkNative source candidate binary).map fun _ => ())
        else match NativeLinuxX86.checkNative source candidate binary with
        | .ok checked =>
          if NativeLinuxX86.exitOnly checked.record.mir then pure (.ok ())
          else pure ((NativeLinuxX86.checkRetainedRecord source candidate binary).map fun _ => ())
        | .error _ =>
          pure ((NativeLinuxX86.checkRetainedRecord source candidate binary).map fun _ => ())
    match verdict with
    | .error error =>
      IO.eprintln s!"Native correspondence failed: {error}"
      return 1
    | .ok _ => return 0
  catch error =>
    IO.eprintln s!"Native correspondence failed: {error}"
    return 1

private def checkSourceChainFiles (producer template : String) : IO UInt32 := do
  try
    let source ← IO.FS.readFile producer
    let packed ← IO.FS.readFile template
    match SourceVerification.TwoRecordReturn.verifySourceChain source packed with
    | .error err =>
      IO.eprintln s!"Source chain verification failed: {repr err}"
      return 1
    | .ok verified =>
      let result := verified.continuation.packed
      let some value := result.result
        | IO.eprintln "Source chain returned no value"; return 1
      IO.println s!"Source chain verified ({result.source.resultKind.spelling} result: {value})"
      return 0
  catch err =>
    IO.eprintln s!"Source chain verification failed: {err}"
    return 1

def main (args : List String) : IO UInt32 := do
  if let ["--emit-entity-mir", path] := args then return ← Aethel.EntityMIR.run path none
  if let ["--admit-entity-mir", path, candidate] := args then return ← Aethel.EntityMIR.run path (some candidate)
  if let ["--check-descent", bits, steps] := args then
    return ← Descent.verify (bits.toNat?.getD 0) (steps.toNat?.getD 0)
  match args with
  | [] | ["--self-test"] =>
    Tests.run
    Core.Tests.runTests
    Functional.Tests.run
    Functional.Tests.runSearch
    Structured.Tests.run
    Structured.Tests.runWideAndFacts
    AutomaticLayout.Tests.run
    AutomaticLayout.Tests.runCrossBoundary
    AutomaticLayout.Tests.runPackedNested
    AutomaticLayout.Tests.runPackedCodecs
    AutomaticLayout.Tests.runPackedRecordMachine
    PackedMIR.Tests.run
    AutomaticLayout.Tests.runAccess
    AutomaticLayout.Tests.runRecordRuntime
    AutomaticLayout.Tests.runCrossBoundaryPermissions
    AutomaticLayout.Tests.runSourceRecords
    AutomaticLayout.Tests.runInferredScopes
    AutomaticLayout.Tests.runScopeCoalescing
    FunctionSummaries.Tests.runFunctionSummaries
    BorrowGraph.Tests.runBorrowGraphTests
    Iteration.Tests.runIterationTests
    CoreAST.Tests.runCoreASTTests
    Representation.Tests.runRepresentationTests
    CoreSoundness.Tests.run
    Tests.BorrowAndState.run
    Tests.LayoutAndCache.run
    Tests.CategoricalFusion.run
    Tests.ConstitutionalLaw.run
    Tests.MirAndFfi.run
    Tests.TraitBridge.run
    Tests.DynamicAndInterop.run
    IntInference.Tests.run
    PackedControl.Tests.run
    runLitmusCorpus
    IO.println "Lean component checks passed. Full program checker and safety gate remain open."
    return 0
  | ["--help"] =>
    IO.println usage
    IO.println "Runs Lean foundation, layout, borrow, law, MIR validator, fork/join, Rust FFI, and 250 Lean litmus fixtures, or validates a versioned .mir file."
    IO.println "Use --source to check a reference byte record, indexed collection, or pure function program."
    IO.println "Supply a JSON adapter trace with --model when the reference program calls Rust."
    IO.println "Use --emit-source-mir to emit its operations, or --source-mir to compare it with supplied reference MIR."
    IO.println "Use --source-law to check byte-record return laws or finite pure predicates."
    IO.println "Use --packed-mir to validate a typed packed record and its byte-access trace."
    return 0
  | ["--source"] | ["--emit-source-mir"] | ["--source-mir"] | ["--source-mir", _] |
    ["--source-law"] | ["--source-law", _] | ["--packed-mir"] | ["--packed-source"] |
    ["--emit-packed-mir"] | ["--packed-source-mir"] | ["--packed-source-mir", _] |
    ["--source-chain"] | ["--source-chain", _] | ["--mixed-source"] =>
    IO.eprintln usage
    return 2
  | ["--source", path] => checkSourceFile path false
  | ["--source", path, "--model", model] => checkSourceFile path false none (some model)
  | ["--emit-fixed-mir", path] =>
    let input ← IO.FS.readFile path
    match FixedProgram.evaluate input with
    | .ok status => fixedResult input status true none
    | .error msg => IO.eprintln s!"fix64 admission failed: {msg}"; return 1
  | ["--emit-source-mir", path] => checkSourceFile path true
  | ["--check-native-arm", source, mir, binary] =>
    match FixedArm.checkNative (← IO.FS.readFile source) (← IO.FS.readFile mir)
        (← IO.FS.readBinFile binary) with
    | .ok _ => IO.println "AArch64 fixed-point correspondence verified"; return 0
    | .error msg => IO.eprintln msg; return 1
  | ["--check-native", source, mir, binary, "--zig-point"] => checkNativeFiles source mir binary none true
  | ["--check-native", source, mir, binary] => checkNativeFiles source mir binary
  | ["--check-native", source, mir, binary, "--model", model] =>
    checkNativeFiles source mir binary (some model)
  | "--check-native" :: _ =>
    IO.eprintln usage
    return 2
  | ["--admit-source-mir", path, mirPath] => admitNativeSourceMIR path mirPath .source
  | ["--lower-mixed-source-mir", path, mirPath] => admitNativeSourceMIR path mirPath .mixed
  | ["--lower-packed-source-mir", path, mirPath] => admitNativeSourceMIR path mirPath .packed
  | ["--emit-trait-comparison", path] =>
    match Aethel.TraitResolution.emitComparisonArtifact (← IO.FS.readFile path) with
    | .ok text => IO.println text; return 0
    | .error msg => IO.eprintln msg; return 1
  | ["--check-trait-comparison", path, artifact] =>
    match Aethel.TraitResolution.checkComparisonText (← IO.FS.readFile path)
        (← IO.FS.readFile artifact) with
    | .ok _ => IO.println "trait comparison admitted"; return 0
    | .error msg => IO.eprintln msg; return 1
  | ["--source-mir", path, mirPath] => checkSourceFile path false (some mirPath)
  | ["--source-mir", path, mirPath, "--model", model] => checkSourceFile path false (some mirPath) (some model)
  | ["--verify-record-proof-source", path] =>
    let text ← IO.FS.readFile path
    match Aethel.PointPackage.decode text >>= Aethel.PointRecords.checkRecordSource with
    | .ok _ => IO.println "Record proof source verified"; return 0
    | .error message => IO.eprintln message; return 1
  | ["--lower-record-proof-mir", path, candidate] =>
    match PointRecordELF.lower (← IO.FS.readFile path) (← IO.FS.readFile candidate) with
    | .ok code => IO.print code; return 0
    | .error message => IO.eprintln message; return 1
  | ["--admit-record-proof-mir", path, candidate] =>
    let text ← IO.FS.readFile path
    let mirText ← IO.FS.readFile candidate
    match Aethel.PointPackage.decode text >>= (Aethel.PointRecords.validateRecordProofMIR · mirText) with
    | .ok mir => IO.println (Aethel.SourceVerification.encodeMIR mir); return 0
    | .error message => IO.eprintln message; return 1
  | ["--emit-law-goals", path, "--all"] =>
    match PointPackage.decode (← IO.FS.readFile path) >>= PointPackage.emitAllGoals with
    | .ok code => IO.print code; return 0
    | .error msg => IO.eprintln msg; return 1
  | [mode@"--emit-law-goals", path] | [mode@"--proof-driver", path] =>
    let text ← IO.FS.readFile path
    let generate := if mode == "--emit-law-goals" then PointPackage.emitGoals else PointPackage.proofDriver
    match PointPackage.decode text >>= generate with
    | .ok code => IO.print code; return 0
    | .error msg => IO.eprintln msg; return 1
  | ["--emit-proof-mir", path] =>
    let text ← IO.FS.readFile path
    let result : Except String String := do
      let snapshot ← Aethel.PointPackage.decode text
      PointPackage.checkNamedGoals snapshot
      Aethel.PointPackage.emitAnyProofMIR snapshot
    match result with
    | .ok mir => IO.println mir; return 0
    | .error message => IO.eprintln message; return 1
  | [mode@"--lower-proof-mir-llvm", path, candidate]
  | [mode@"--lower-proof-mir-llvm", path, candidate, "--no-fold-laws"]
  | [mode@"--lower-proof-mir", path, candidate]
  | [mode@"--lower-proof-mir-lib", path, candidate]
  | [mode@"--lower-proof-mir", path, candidate, "--no-fold-laws"]
  | [mode@"--lower-proof-mir-lib", path, candidate, "--no-fold-laws"] =>
    let text ← IO.FS.readFile path
    let candidateText ← IO.FS.readFile candidate
    let result : Except String String := do
      let snapshot ← Aethel.PointPackage.decode text
      PointPackage.checkNamedGoals snapshot
      if mode == "--lower-proof-mir-llvm" then
        let matched ← PointPackage.checkMIR snapshot candidateText
        matched.lowerLLVMInput (args.length == 3)
      else if mode == "--lower-proof-mir" && PointPackage.isCollectionSource snapshot then
        PointCollectionELF.lower snapshot candidateText
      else
        PointPackage.checkAndLowerAnyProofMIR snapshot candidateText
          (args.length == 3) (mode == "--lower-proof-mir-lib")
    match result with
    | .ok zig => IO.print zig; return 0
    | .error message => IO.eprintln message; return 1
  | ["--verify-proof-source", path] =>
    try
      let text ← IO.FS.readFile path
      let result : Except String String := do
        let snapshot ← Aethel.PointPackage.decode text
        PointPackage.checkNamedGoals snapshot
        Aethel.PointPackage.admitAnyProofSource snapshot
      match result with
      | .ok name =>
        IO.println s!"[PROVED] Proof source verified: {name}"
        return 0
      | .error message =>
        IO.eprintln message
        return 1
    catch err =>
      IO.eprintln s!"Failed to read '{path}': {err}"
      return 1
  | ["--verify-typed-proof-source", path] =>
    try
      let text ← IO.FS.readFile path
      let result : Except String Nat := do
        let snapshot ← Aethel.PointPackage.decode text
        let functions ← Aethel.PointPackage.CheckedSnapshot.admitTypedEntry snapshot
        if functions.isEmpty then throw "typed proof package contains no function bodies"
        return functions.length
      match result with
      | .ok count =>
        IO.println s!"[PROVED] Typed proof source verified ({count} function(s))"
        return 0
      | .error message =>
        IO.eprintln message
        return 1
    catch err =>
      IO.eprintln s!"Failed to read '{path}': {err}"
      return 1
  | ["--emit-typed-law-goals", path] =>
    try
      let text ← IO.FS.readFile path
      let source : Aethel.PointPackage.Source := ⟨"typed", text⟩
      match Aethel.Laws.TypedExpression.emitTypedLawGoals source with
      | .ok code => IO.print code; return 0
      | .error message => IO.eprintln message; return 1
    catch err =>
      IO.eprintln s!"Failed to read '{path}': {err}"
      return 1
  | ["--typed-proof-driver", path, proofsPath] =>
    try
      let text ← IO.FS.readFile path
      let proofs ← IO.FS.readFile proofsPath
      let source : Aethel.PointPackage.Source := ⟨"typed", text⟩
      match Aethel.Laws.TypedExpression.typedProofDriver source proofs with
      | .ok code => IO.print code; return 0
      | .error message => IO.eprintln message; return 1
    catch err =>
      IO.eprintln s!"Failed to read typed companion inputs: {err}"
      return 1
  | ["--read-proof-package-snapshot", path] =>
    try
      match Aethel.PointPackage.decode (← IO.FS.readFile path) with
      | .ok checked =>
        IO.println (Lean.toJson checked.snapshot).compress
        return 0
      | .error message =>
        IO.eprintln message
        return 1
    catch err =>
      IO.eprintln s!"Failed to read '{path}': {err}"
      return 1
  | ["--law-package", path] => checkLawPackage path
  | ["--source-law", path, lawPath] => checkSourceLawFile path lawPath
  | ["--packed-mir", path] => checkPackedMIRFile path
  | ["--source-chain", producer, template] => checkSourceChainFiles producer template
  | ["--mixed-source", path] => checkMixedSourceFile path
  | ["--mixed-source-mir", path, candidate] => checkMixedSourceFile path (some candidate)
  | ["--packed-source", path] => checkPackedSourceFile path false
  | ["--emit-packed-mir", path] => checkPackedSourceFile path true
  | ["--packed-source-mir", path, certificate] => checkPackedSourceFile path false (some certificate)
  | [mirPath] =>
    try
      let contents ← IO.FS.readFile mirPath
      match Aethel.MIRValidator.validateMIRText contents with
      | .ok cert =>
        IO.println s!"MIR verified (v{cert.version}, records={cert.recordSizes.length}, functions={cert.functionCount}, laws={cert.lawCount})"
        return 0
      | .error err =>
        IO.eprintln s!"MIR verification failed: {err}"
        return 1
    catch err =>
      IO.eprintln s!"Failed to read '{mirPath}': {err}"
      return 1
  | _ =>
    IO.eprintln usage
    return 2

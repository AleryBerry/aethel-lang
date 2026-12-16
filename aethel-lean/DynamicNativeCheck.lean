import Aethel.Native.DynamicELF
import Aethel.Native.DynamicSlice
import Aethel.Native.DynamicTypedExpression

open Aethel.NativeDynamicX86

private def require (condition : Bool) (message : String) : IO Unit :=
  if condition then pure () else throw (IO.userError message)

private def tamperScalar (file : ByteArray) (accepted : Accepted file "aethel_identity") :
    IO ByteArray := do
  let some segment := accepted.image.segments.find? fun segment =>
    segment.executable && segment.address ≤ accepted.target.value &&
      accepted.target.value < segment.address + segment.size
    | throw (IO.userError "identity symbol is outside executable load segment")
  let offset := segment.offset + (accepted.target.value - segment.address)
  return file.set! offset (UInt8.ofNat (file[offset]!.toNat + 1))

private def tamperSlice (file : ByteArray)
    (accepted : Aethel.NativeDynamicX86.Slice.Accepted file "aethel_slice_write") : IO ByteArray := do
  let some segment := accepted.image.segments.find? fun segment =>
    segment.executable && segment.address ≤ accepted.target.value &&
      accepted.target.value < segment.address + segment.size
    | throw (IO.userError "slice symbol is outside executable load segment")
  let offset := segment.offset + (accepted.target.value - segment.address)
  return file.set! offset (UInt8.ofNat (file[offset]!.toNat + 1))

private def checkIdentity (path sourcePath mismatchPath : String) : IO Unit := do
  let file ← IO.FS.readBinFile path
  let sourceText ← IO.FS.readFile sourcePath
  let mismatchText ← IO.FS.readFile mismatchPath
  match checkNative file "aethel_identity" with
  | .error error => throw (IO.userError s!"identity admission failed: {error}")
  | .ok accepted =>
    let source ← match Aethel.NativeDynamicX86.TypedSource.admitSource sourceText with
      | .error error => throw (IO.userError s!"typed identity source admission failed: {error}")
      | .ok source => pure source
    match Aethel.NativeDynamicX86.TypedSource.admitSource mismatchText with
    | .error _ => pure ()
    | .ok _ => throw (IO.userError s!"mismatched typed identity source admitted: {mismatchPath}")
    for value in [0, 1, 0xdeadbeef, 0xffffffff] do
      let input : CallInput :=
        { value := UInt32.ofNat value, outputAddress := 4096, outputBytes := #[0, 0, 0, 0] }
      have validInput : validScalarInput input := by
        simp [validScalarInput, input]
      let _correspondence := accepted.correspondence input validInput
      let _typedCorrespondence :=
        Aethel.NativeDynamicX86.TypedSource.Accepted.correspondence_with_typed_source
          accepted source input validInput
      pure ()
    let changed ← tamperScalar file accepted
    match checkNative changed "aethel_identity" with
    | .error _ => IO.println s!"accepted identity symbol and rejected byte tampering: {path}"
    | .ok _ => throw (IO.userError s!"tampered identity library admitted: {path}")

private def checkSlice (path : String) : IO Unit := do
  let file ← IO.FS.readBinFile path
  match Aethel.NativeDynamicX86.Slice.checkNative file "aethel_slice_write" with
  | .error error => throw (IO.userError s!"slice admission failed: {error}")
  | .ok accepted =>
    let empty : Aethel.NativeDynamicX86.Slice.Input :=
      { pointerAddress := 8192, length := 0, value := 0xa5, memory := #[] }
    let one : Aethel.NativeDynamicX86.Slice.Input :=
      { pointerAddress := 8192, length := 1, value := 0xa5, memory := #[0x11] }
    let three : Aethel.NativeDynamicX86.Slice.Input :=
      { pointerAddress := 8192, length := 3, value := 0xa5, memory := #[0x11, 0x11, 0x11] }
    have emptyValid : Aethel.NativeDynamicX86.Slice.valid empty := by
      simp [Aethel.NativeDynamicX86.Slice.valid, empty] <;> omega
    have oneValid : Aethel.NativeDynamicX86.Slice.valid one := by
      simp [Aethel.NativeDynamicX86.Slice.valid, one] <;> omega
    have threeValid : Aethel.NativeDynamicX86.Slice.valid three := by
      simp [Aethel.NativeDynamicX86.Slice.valid, three] <;> omega
    let _emptyProof := accepted.correspondence empty emptyValid
    let _oneProof := accepted.correspondence one oneValid
    let _threeProof := accepted.correspondence three threeValid
    let changed ← tamperSlice file accepted
    match Aethel.NativeDynamicX86.Slice.checkNative changed "aethel_slice_write" with
    | .error _ => IO.println s!"accepted slice symbol and rejected byte tampering: {path}"
    | .ok _ => throw (IO.userError s!"tampered slice library admitted: {path}")

def main (args : List String) : IO Unit := do
  let [zigIdentity, clangIdentity, zigSlice, clangSlice, source, mismatch] := args
    | throw (IO.userError "usage: DynamicNativeCheck.lean <zig-identity.so> <clang-identity.so> <zig-slice.so> <clang-slice.so> <identity.aethel> <identity-mismatch.aethel>")
  checkIdentity zigIdentity source mismatch
  checkIdentity clangIdentity source mismatch
  checkSlice zigSlice
  checkSlice clangSlice

import Aethel.Native.LinuxX86

/-!
Dynamic libraries are checked independently of the source-side checker. This
profile admits the SysV AMD64 `u32` identity function with C ABI
`(u32, *u32) -> u8`. The output pointer is caller-owned and points to four
writable bytes. The shared object must export the named function in its
dynamic symbol table. The dynamic loader is assumed to map the file-backed
PT_LOAD segments with one load bias, resolve the requested symbol to exactly
the selected dynamic-symbol value in `target.value`, and make the mapped bytes
at that address agree with the checked file-backed bytes. It also initializes
the SysV integer argument registers and provides a writable call stack. These
leaf instruction sequences contain no relocations or calls. This theorem
does not model the Linux dynamic loader, process isolation, or arbitrary ELF
relocations; it proves the effect of the checked function bytes after those
stated call preconditions hold.
-/

namespace Aethel.NativeDynamicX86

private def word (file : ByteArray) (offset width : Nat) : Option Nat := do
  if offset + width > file.size then none else
    return (List.range width).foldl
      (fun result i => result + file[offset + i]!.toNat * 256 ^ i) 0

private def cString (file : ByteArray) (offset limit : Nat) : Option String := do
  if offset >= file.size then none else
    let bytes := (List.range (min limit (file.size - offset))).map fun i => file[offset + i]!
    let payload := bytes.takeWhile (· != 0)
    if payload.length == bytes.length then none else
      return String.ofList (payload.map fun b => Char.ofNat b.toNat)

structure LoadSegment where
  offset : Nat
  address : Nat
  size : Nat
  executable : Bool
  deriving Repr, DecidableEq

structure Section where
  kind : Nat
  offset : Nat
  size : Nat
  link : Nat
  entrySize : Nat
  deriving Repr, DecidableEq, Inhabited

structure Image where
  segments : List LoadSegment
  sections : Array Section
  hasDynamicSegment : Bool
  deriving Repr

private def readLoad (file : ByteArray) (header : Nat) : Option LoadSegment := do
  let kind ← word file header 4
  let flags ← word file (header + 4) 4
  let offset ← word file (header + 8) 8
  let address ← word file (header + 16) 8
  let fileSize ← word file (header + 32) 8
  let memorySize ← word file (header + 40) 8
  let align ← word file (header + 48) 8
  if kind != 1 || (flags != 4 && flags != 5 && flags != 6) || fileSize == 0 ||
      fileSize > memorySize || offset + fileSize > file.size || align != 4096 ||
      offset % 4096 != address % 4096 then none
  else return ⟨offset, address, fileSize, flags == 5⟩

private def readSection (file : ByteArray) (header : Nat) : Option Section := do
  let kind ← word file (header + 4) 4
  let offset ← word file (header + 24) 8
  let size ← word file (header + 32) 8
  let link ← word file (header + 40) 4
  let entrySize ← word file (header + 56) 8
  if kind != 8 && offset + size > file.size then none else
    return ⟨kind, offset, size, link, entrySize⟩

/-- Parse the load segments and section headers of a little-endian ELF64
AMD64 ET_DYN shared object. Dynamic symbol tables are required for admission.
The parser does not resolve relocations; this profile admits only leaf code
whose accepted instructions have no address-dependent relocation. -/
def parse (file : ByteArray) : Option Image := do
  if file.size < 64 then none else
  let magic ← word file 0 4
  let elfClass ← word file 4 1
  let endian ← word file 5 1
  let identVersion ← word file 6 1
  let kind ← word file 16 2
  let machine ← word file 18 2
  let version ← word file 20 4
  let phoff ← word file 32 8
  let shoff ← word file 40 8
  let ehsize ← word file 52 2
  let phsize ← word file 54 2
  let phnum ← word file 56 2
  let shsize ← word file 58 2
  let shnum ← word file 60 2
  if magic != 0x464c457f || elfClass != 2 || endian != 1 || identVersion != 1 ||
      kind != 3 || machine != 62 || version != 1 || ehsize != 64 || phsize != 56 ||
      phnum == 0 || phnum > 128 || phoff + phnum * phsize > file.size ||
      shsize != 64 || shnum == 0 || shnum > 4096 || shoff + shnum * shsize > file.size then
    none
  else
    let mut segments := []
    for i in [:phnum] do
      if (← word file (phoff + i * phsize) 4) == 1 then
        let segment ← readLoad file (phoff + i * phsize)
        segments := segment :: segments
    let mut sections := #[]
    for i in [:shnum] do
      let sec ← readSection file (shoff + i * shsize)
      sections := sections.push sec
    let mut hasDynamicSegment := false
    for i in [:phnum] do
      if (← word file (phoff + i * phsize) 4) == 2 then
        hasDynamicSegment := true
    if hasDynamicSegment && segments.any (fun seg => seg.executable) &&
        sections.any (fun sec => sec.kind == 11) then
      return ⟨segments.reverse, sections, hasDynamicSegment⟩
    else none

structure Symbol where
  value : Nat
  size : Nat
  deriving Repr, DecidableEq

/-- Locate a global/weak function by its exact dynamic symbol name. -/
def lookupSymbol (image : Image) (file : ByteArray) (wanted : String) : Option Symbol := do
  let dynIndex ← (List.range image.sections.size).find? fun index =>
    image.sections[index]!.kind == 11
  let dynsym := image.sections[dynIndex]!
  if dynsym.entrySize != 24 || dynsym.size % 24 != 0 || dynsym.link ≥ image.sections.size then none else
  let dynstr := image.sections[dynsym.link]!
  if dynstr.kind != 3 then none else
  (List.range (dynsym.size / 24)).findSome? fun entry => do
    let offset := dynsym.offset + entry * 24
    let nameOffset ← word file offset 4
    let info ← word file (offset + 4) 1
    let sectionIndex ← word file (offset + 6) 2
    let value ← word file (offset + 8) 8
    let size ← word file (offset + 16) 8
    let name ← cString file (dynstr.offset + nameOffset) (dynstr.size - nameOffset)
    if sectionIndex != 0 && info % 16 == 2 && info / 16 ≥ 1 && name == wanted then
      some ⟨value, size⟩
    else none

/-- Read bytes mapped by a file-backed load segment. -/
def Image.fetch (image : Image) (file : ByteArray) (address width : Nat) :
    Option (List UInt8) := do
  let segment ← image.segments.find? fun segment =>
    segment.executable && segment.address ≤ address &&
      address + width ≤ segment.address + segment.size
  (List.range width).mapM fun i => file[segment.offset + (address - segment.address) + i]?

/-! ## Independent call semantics -/

structure CallInput where
  value : UInt32
  outputAddress : Nat
  outputBytes : Array UInt8
  deriving Repr

structure CallOutput where
  status : UInt8
  outputBytes : Array UInt8
  deriving Repr, DecidableEq

def initialOutput (input : CallInput) : Array UInt8 := input.outputBytes

def u32Bytes (value : UInt32) : Array UInt8 := Id.run do
  let mut result := #[]
  for index in [:4] do
    result := result.push (UInt8.ofNat (value.toNat / 256 ^ index))
  return result

/-- Mathematical specification for the admitted scalar function. It copies
the runtime `u32` argument to the four bytes at the supplied output pointer,
and returns status zero. The initial memory must contain those four bytes. -/
def scalarSpec (input : CallInput) : CallOutput :=
  { status := 0, outputBytes := u32Bytes input.value }

def validScalarInput (input : CallInput) : Prop :=
  input.outputAddress < 2 ^ 47 ∧ input.outputAddress % 4 = 0 ∧
  input.outputAddress + 4 < 2 ^ 47 ∧ input.outputBytes.size = 4

inductive ScalarInstruction where
  | pushRbp
  | movRbpRsp
  | storeEdiAtRsi
  | xorEaxEax
  | popRbp
  | ret
  deriving Repr, DecidableEq

def decodeScalar (bytes : List UInt8) : Option (List ScalarInstruction) :=
  if bytes == [0x55, 0x48, 0x89, 0xe5, 0x89, 0x3e, 0x31, 0xc0, 0x5d, 0xc3] then
    some [.pushRbp, .movRbpRsp, .storeEdiAtRsi, .xorEaxEax, .popRbp, .ret]
  else if bytes == [0x89, 0x3e, 0x31, 0xc0, 0xc3] then
    some [.storeEdiAtRsi, .xorEaxEax, .ret]
  else none

structure MachineState where
  rax : UInt64
  rdi : UInt32
  rsi : Nat
  outputBase : Nat
  rsp : Nat
  rbp : Nat
  savedRbp : Nat
  outputBytes : Array UInt8
  deriving Repr, DecidableEq

inductive MachineStep : ScalarInstruction → MachineState → (MachineState ⊕ CallOutput) → Prop
  | pushRbp {state} :
      MachineStep .pushRbp state (.inl
        { state with rsp := state.rsp - 8, savedRbp := state.rbp })
  | movRbpRsp {state} :
      MachineStep .movRbpRsp state (.inl { state with rbp := state.rsp })
  | storeEdiAtRsi {state} (aligned : state.rsi % 4 == 0)
      (base : state.outputBase ≤ state.rsi)
      (bound : state.rsi + 4 ≤ state.outputBase + state.outputBytes.size) :
      MachineStep .storeEdiAtRsi state
        (.inl { state with outputBytes := u32Bytes state.rdi })
  | xorEaxEax {state} :
      MachineStep .xorEaxEax state (.inl { state with rax := 0 })
  | popRbp {state} :
      MachineStep .popRbp state (.inl
        { state with rsp := state.rsp + 8, rbp := state.savedRbp })
  | ret {state} :
      MachineStep .ret state (.inr (CallOutput.mk (UInt8.ofNat state.rax.toNat)
        state.outputBytes))

/-- Executable semantics of the checked instruction sequence. This is kept
separate from `scalarSpec`; the correspondence proof bridges them. -/
private def runScalarAux (input : CallInput) (state : MachineState) :
    List ScalarInstruction → Option CallOutput
  | [] => none
  | .pushRbp :: rest => runScalarAux input { state with rsp := state.rsp - 8 } rest
  | .movRbpRsp :: rest => runScalarAux input { state with rbp := state.rsp } rest
  | .storeEdiAtRsi :: rest =>
      if state.rsi % 4 = 0 && state.outputBase ≤ state.rsi &&
          state.rsi + 4 ≤ state.outputBase + state.outputBytes.size then
        runScalarAux input { state with outputBytes := u32Bytes state.rdi } rest
      else none
  | .xorEaxEax :: rest => runScalarAux input { state with rax := 0 } rest
  | .popRbp :: rest => runScalarAux input { state with rsp := state.rsp + 8, rbp := 0 } rest
  | .ret :: _ => some { status := UInt8.ofNat state.rax.toNat, outputBytes := state.outputBytes }

def initialMachineState (input : CallInput) : MachineState :=
  { rax := 0, rdi := input.value, rsi := input.outputAddress,
    outputBase := input.outputAddress,
    rsp := 128, rbp := 0, savedRbp := 0, outputBytes := input.outputBytes }

def runScalar (input : CallInput) (instructions : List ScalarInstruction) : Option CallOutput :=
  runScalarAux input (initialMachineState input) instructions

inductive MachineRuns : List ScalarInstruction → MachineState → CallOutput → Prop
  | halt {state output} (step : MachineStep .ret state (.inr output)) :
      MachineRuns [.ret] state output
  | next {instruction rest state next output}
      (step : MachineStep instruction state (.inl next))
      (tail : MachineRuns rest next output) :
      MachineRuns (instruction :: rest) state output

theorem identity_machine_run (input : CallInput) (valid : validScalarInput input) :
    MachineRuns [.pushRbp, .movRbpRsp, .storeEdiAtRsi, .xorEaxEax, .popRbp, .ret]
      (initialMachineState input) (scalarSpec input) := by
  have size' : input.outputBytes.size = 4 := valid.2.2.2
  have align := valid.2.1
  let s0 := initialMachineState input
  let s1 := { s0 with rsp := s0.rsp - 8, savedRbp := s0.rbp }
  let s2 := { s1 with rbp := s1.rsp }
  let s3 := { s2 with outputBytes := u32Bytes input.value }
  let s4 := { s3 with rax := 0 }
  let s5 := { s4 with rsp := s4.rsp + 8, rbp := s4.savedRbp }
  have hpush : MachineStep .pushRbp s0 (.inl s1) := by
    simp only [s0, s1]
    exact MachineStep.pushRbp
  have hframe : MachineStep .movRbpRsp s1 (.inl s2) := by
    simp only [s1, s2]
    exact MachineStep.movRbpRsp
  have hstore : MachineStep .storeEdiAtRsi s2 (.inl s3) := by
    refine MachineStep.storeEdiAtRsi ?_ ?_ ?_
    · simpa [s2, s1, s0, initialMachineState] using align
    · simp [s2, s1, s0, initialMachineState]
    · simp [s2, s1, s0, initialMachineState, size']
  have hzero : MachineStep .xorEaxEax s3 (.inl s4) := by
    simp only [s3, s4]
    exact MachineStep.xorEaxEax
  have hpop : MachineStep .popRbp s4 (.inl s5) := by
    simp only [s4, s5]
    exact MachineStep.popRbp
  have hret : MachineStep .ret s5 (.inr (scalarSpec input)) := by
    simpa [s5, s4, s3, s2, s1, s0, initialMachineState, scalarSpec] using
      (MachineStep.ret (state := s5))
  change MachineRuns [.pushRbp, .movRbpRsp, .storeEdiAtRsi, .xorEaxEax, .popRbp, .ret] s0
    (scalarSpec input)
  exact .next hpush (.next hframe (.next hstore (.next hzero (.next hpop (.halt hret)))))

theorem identity_machine_run_clang (input : CallInput) (valid : validScalarInput input) :
    MachineRuns [.storeEdiAtRsi, .xorEaxEax, .ret]
      (initialMachineState input) (scalarSpec input) := by
  have size' : input.outputBytes.size = 4 := valid.2.2.2
  have align := valid.2.1
  let s0 := initialMachineState input
  let s1 := { s0 with outputBytes := u32Bytes input.value }
  let s2 := { s1 with rax := 0 }
  have hstore : MachineStep .storeEdiAtRsi s0 (.inl s1) := by
    refine MachineStep.storeEdiAtRsi ?_ ?_ ?_
    · simpa [s0, initialMachineState] using align
    · simp [s0, initialMachineState]
    · simp [s0, initialMachineState, size']
  have hzero : MachineStep .xorEaxEax s1 (.inl s2) := by
    simp only [s1, s2]
    exact MachineStep.xorEaxEax
  have hret : MachineStep .ret s2 (.inr (scalarSpec input)) := by
    simpa [s2, s1, s0, initialMachineState, scalarSpec] using
      (MachineStep.ret (state := s2))
  change MachineRuns [.storeEdiAtRsi, .xorEaxEax, .ret] s0 (scalarSpec input)
  exact .next hstore (.next hzero (.halt hret))

theorem runScalar_identity (input : CallInput) (valid : validScalarInput input) :
    runScalar input [.pushRbp, .movRbpRsp, .storeEdiAtRsi, .xorEaxEax, .popRbp, .ret] =
      some (scalarSpec input) := by
  have size' : input.outputBytes.size = 4 := valid.2.2.2
  have align := valid.2.1
  simp [runScalar, runScalarAux, scalarSpec, u32Bytes, initialMachineState, size', align]

theorem runScalar_identity_clang (input : CallInput) (valid : validScalarInput input) :
    runScalar input [.storeEdiAtRsi, .xorEaxEax, .ret] = some (scalarSpec input) := by
  have size' : input.outputBytes.size = 4 := valid.2.2.2
  have align := valid.2.1
  simp [runScalar, runScalarAux, scalarSpec, u32Bytes, initialMachineState, size', align]

structure Accepted (file : ByteArray) (symbol : String) where
  image : Image
  target : Symbol
  code : List UInt8
  instructions : List ScalarInstruction
  parsed : parse file = some image
  found : lookupSymbol image file symbol = some target
  fetched : image.fetch file target.value target.size = some code
  decoded : decodeScalar code = some instructions

def checkNative (file : ByteArray) (symbol : String) : Except String (Accepted file symbol) := do
  match parsed : parse file with
  | none => throw "unsupported x86-64 Linux ET_DYN image"
  | some image =>
    match found : lookupSymbol image file symbol with
    | none => throw s!"missing exported dynamic function symbol: {symbol}"
    | some target =>
      match fetched : image.fetch file target.value target.size with
      | none => throw "function symbol is outside a file-backed load segment"
      | some code =>
        match decoded : decodeScalar code with
        | none => throw "unsupported dynamic scalar function instructions"
        | some instructions =>
          return ⟨image, target, code, instructions, parsed, found, fetched, decoded⟩

/-- Every admitted function returns status zero and copies its first `u32`
argument to the provided four-byte output buffer, for every runtime value and
every valid aligned output address. -/
theorem Accepted.correspondence {file : ByteArray} {symbol : String}
    (accepted : Accepted file symbol) (input : CallInput)
    (_valid : validScalarInput input) :
    MachineRuns accepted.instructions (initialMachineState input) (scalarSpec input) ∧
      runScalar input accepted.instructions = some (scalarSpec input) := by
  have h : accepted.instructions =
      [.pushRbp, .movRbpRsp, .storeEdiAtRsi, .xorEaxEax, .popRbp, .ret] ∨
      accepted.instructions = [.storeEdiAtRsi, .xorEaxEax, .ret] := by
    have dec := accepted.decoded
    by_cases zigBytes : accepted.code ==
        [0x55, 0x48, 0x89, 0xe5, 0x89, 0x3e, 0x31, 0xc0, 0x5d, 0xc3]
    · simp [decodeScalar, zigBytes] at dec
      exact Or.inl dec.symm
    · by_cases clangBytes : accepted.code == [0x89, 0x3e, 0x31, 0xc0, 0xc3]
      · simp [decodeScalar, zigBytes, clangBytes] at dec
        exact Or.inr dec.symm
      · simp [decodeScalar, zigBytes, clangBytes] at dec
  cases h with
  | inl h => rw [h]; exact ⟨identity_machine_run input _valid, runScalar_identity input _valid⟩
  | inr h => rw [h]; exact ⟨identity_machine_run_clang input _valid,
      runScalar_identity_clang input _valid⟩

end Aethel.NativeDynamicX86

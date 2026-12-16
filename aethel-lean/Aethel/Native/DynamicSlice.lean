import Aethel.Native.DynamicELF

/-!
The second ET_DYN profile is a one-element byte-slice write. It admits the
SysV AMD64 C ABI `(u8*, usize, u8) -> u8`. A zero length returns status one
without writing; a positive length stores the byte at index zero and returns
status zero. The exported machine-code sequence is checked in full, including
both branches. The ELF and call preconditions are the ones documented in
`DynamicELF`: the theorem begins at the resolved symbol after Linux has mapped
the object and established its ABI registers and stack. The pointer denotes
the start of the modeled slice memory, whose extent covers `length` bytes.
The machine profile supports the observed Zig/LLVM and Clang 17 leaf sequences;
arbitrary compiler output, loader behavior, and unrelated ELF relocations are
outside this model.
-/

namespace Aethel.NativeDynamicX86.Slice

open Aethel.NativeDynamicX86

structure Input where
  pointerAddress : Nat
  length : Nat
  value : UInt8
  memory : Array UInt8
  deriving Repr, DecidableEq

structure Output where
  status : UInt8
  memory : Array UInt8
  deriving Repr, DecidableEq

def valid (input : Input) : Prop :=
  input.pointerAddress < 2 ^ 47 ∧ input.pointerAddress + input.length < 2 ^ 47 ∧
    (input.length = 0 ∨ input.length ≤ input.memory.size)

def writeFirst (memory : Array UInt8) (value : UInt8) : Array UInt8 :=
  memory.set! 0 value

/-- Source-level slice contract, defined independently of ELF parsing and the
instruction decoder. -/
def specification (input : Input) : Output :=
  if input.length == 0 then ⟨1, input.memory⟩
  else ⟨0, writeFirst input.memory input.value⟩

inductive Instruction where
  | pushRbp
  | movRbpRsp
  | testRsi
  | branchZero
  | storeDlAtRdi
  | xorEax
  | returnOne
  | popRbp
  | ret
  deriving Repr, DecidableEq

private def instructionSize : Instruction → Nat
  | .pushRbp | .popRbp | .ret => 1
  | .movRbpRsp | .testRsi => 3
  | .branchZero | .storeDlAtRdi | .xorEax | .returnOne => 2

private def zigProgram : List Instruction :=
  [.pushRbp, .movRbpRsp, .testRsi, .branchZero, .storeDlAtRdi,
    .xorEax, .popRbp, .ret, .returnOne, .popRbp, .ret]

private def clangProgram : List Instruction :=
  [.testRsi, .branchZero, .storeDlAtRdi, .xorEax, .ret, .returnOne, .ret]

/-- Fetch the instruction beginning at a byte offset in a decoded program.
The decoder admits only the two layouts below, whose instruction sizes are
fixed by the x86 encodings. This connects execution steps to decoded bytes. -/
def fetchAt (program : List Instruction) (pc : Nat) : Option Instruction :=
  go program 0
where
  go : List Instruction → Nat → Option Instruction
    | [], _ => none
    | instruction :: rest, offset =>
        if pc == offset then some instruction
        else go rest (offset + instructionSize instruction)

def decode (bytes : List UInt8) : Option (List Instruction) :=
  if bytes == [0x55, 0x48, 0x89, 0xe5, 0x48, 0x85, 0xf6, 0x74, 0x06,
      0x88, 0x17, 0x31, 0xc0, 0x5d, 0xc3, 0xb0, 0x01, 0x5d, 0xc3] then
    some [.pushRbp, .movRbpRsp, .testRsi, .branchZero, .storeDlAtRdi,
      .xorEax, .popRbp, .ret, .returnOne, .popRbp, .ret]
  else if bytes == [0x48, 0x85, 0xf6, 0x74, 0x05, 0x88, 0x17,
      0x31, 0xc0, 0xc3, 0xb0, 0x01, 0xc3] then
    some [.testRsi, .branchZero, .storeDlAtRdi, .xorEax, .ret, .returnOne, .ret]
  else none

structure State where
  pc : Nat
  status : UInt8
  pointerAddress : Nat
  pointerOffset : Nat
  length : Nat
  value : UInt8
  memory : Array UInt8
  rsp : Nat
  rbp : Nat
  savedRbp : Nat
  zeroFlag : Bool
  deriving Repr, DecidableEq

def initial (input : Input) : State :=
  { pc := 0, status := 0, pointerAddress := input.pointerAddress,
    pointerOffset := 0, length := input.length,
    value := input.value, memory := input.memory, rsp := 128, rbp := 0,
    savedRbp := 0, zeroFlag := false }

private def pushState (s : State) : State :=
  ⟨1, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp - 8,
    s.rbp, s.rbp, s.zeroFlag⟩
private def frameState (s : State) : State :=
  ⟨4, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rsp, s.savedRbp, s.zeroFlag⟩
private def testState (s : State) : State :=
  ⟨7, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.length == 0⟩
private def zeroBranchState (s : State) : State :=
  ⟨15, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩
private def nonzeroBranchState (s : State) : State :=
  ⟨9, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩
private def storeState (s : State) : State :=
  ⟨11, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value,
    s.memory.set! s.pointerOffset s.value, s.rsp, s.rbp, s.savedRbp, s.zeroFlag⟩
private def xorState (s : State) : State :=
  ⟨13, 0, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩
private def writePopState (s : State) : State :=
  ⟨14, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp + 8,
    s.savedRbp, s.savedRbp, s.zeroFlag⟩
private def emptyPopState (s : State) : State :=
  ⟨18, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp + 8,
    s.savedRbp, s.savedRbp, s.zeroFlag⟩
private def emptyRetState (s : State) : State :=
  ⟨19, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩
private def writeRetState (s : State) : State :=
  ⟨15, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩
private def oneStatusState (s : State) : State :=
  ⟨17, 1, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩
private def clangTestState (s : State) : State :=
  ⟨3, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.length == 0⟩
private def clangZeroBranchState (s : State) : State :=
  ⟨10, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩
private def clangNonzeroBranchState (s : State) : State :=
  ⟨5, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩
private def clangStoreState (s : State) : State :=
  ⟨7, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value,
    s.memory.set! s.pointerOffset s.value, s.rsp, s.rbp, s.savedRbp, s.zeroFlag⟩
private def clangXorState (s : State) : State :=
  ⟨9, 0, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩
private def clangWriteRetState (s : State) : State :=
  ⟨10, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩
private def clangOneState (s : State) : State :=
  ⟨12, 1, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩
private def clangEmptyRetState (s : State) : State :=
  ⟨13, s.status, s.pointerAddress, s.pointerOffset, s.length, s.value, s.memory, s.rsp,
    s.rbp, s.savedRbp, s.zeroFlag⟩

/-- Small-step semantics of the admitted machine profile. `pc` is a byte offset
from the symbol entry; branches use the displacement from the next instruction.
Only the operations used by the checked function have rules. -/
inductive Step (input : Input) : Instruction → State → State → Prop
  | pushRbp {state} (pc : state.pc = 0) :
      Step input .pushRbp state (pushState state)
  | movRbpRsp {state} (pc : state.pc = 1) :
      Step input .movRbpRsp state (frameState state)
  | testRsi {state} (pc : state.pc = 4) :
      Step input .testRsi state (testState state)
  | branchZero {state} (pc : state.pc = 7) (zero : state.zeroFlag = true) :
      Step input .branchZero state (zeroBranchState state)
  | branchNonzero {state} (pc : state.pc = 7) (zero : state.zeroFlag = false) :
      Step input .branchZero state (nonzeroBranchState state)
  | store {state} (pc : state.pc = 9) (positive : state.length > 0)
      (bound : state.pointerOffset < state.memory.size) :
      Step input .storeDlAtRdi state (storeState state)
  | xorEax {state} (pc : state.pc = 11) :
      Step input .xorEax state (xorState state)
  | popRbpWritePath {state} (pc : state.pc = 13) :
      Step input .popRbp state (writePopState state)
  | popRbpEmptyPath {state} (pc : state.pc = 17) :
      Step input .popRbp state (emptyPopState state)
  | retEmpty {state} (pc : state.pc = 18) :
      Step input .ret state (emptyRetState state)
  | retWrite {state} (pc : state.pc = 14) :
      Step input .ret state (writeRetState state)
  | statusOne {state} (pc : state.pc = 15) :
      Step input .returnOne state (oneStatusState state)
  | testRsiClang {state} (pc : state.pc = 0) :
      Step input .testRsi state (clangTestState state)
  | branchZeroClang {state} (pc : state.pc = 3) (zero : state.zeroFlag = true) :
      Step input .branchZero state (clangZeroBranchState state)
  | branchNonzeroClang {state} (pc : state.pc = 3) (zero : state.zeroFlag = false) :
      Step input .branchZero state (clangNonzeroBranchState state)
  | storeClang {state} (pc : state.pc = 5) (positive : state.length > 0)
      (bound : state.pointerOffset < state.memory.size) :
      Step input .storeDlAtRdi state (clangStoreState state)
  | xorEaxClang {state} (pc : state.pc = 7) :
      Step input .xorEax state (clangXorState state)
  | retWriteClang {state} (pc : state.pc = 9) :
      Step input .ret state (clangWriteRetState state)
  | statusOneClang {state} (pc : state.pc = 10) :
      Step input .returnOne state (clangOneState state)
  | retEmptyClang {state} (pc : state.pc = 12) :
      Step input .ret state (clangEmptyRetState state)

inductive Runs (input : Input) : List Instruction → Nat → State → State → List Nat → Prop
  | zero (state : State) : Runs input [] 0 state state []
  | next {instruction rest fuel before after final pcs}
      (step : Step input instruction before after)
      (tail : Runs input rest fuel after final pcs) :
      Runs input (instruction :: rest) (fuel + 1) before final (before.pc :: pcs)

private def fetchesAt (program : List Instruction) : List (Nat × Instruction) → Prop
  | [] => True
  | (pc, instruction) :: rest =>
      fetchAt program pc = some instruction ∧ fetchesAt program rest

/-- A branch-resolved path through the full decoded instruction stream.
Offsets are byte offsets, and every executed instruction must be fetched at
that offset from the decoder's complete program. -/
inductive PcPath : List Instruction → List Instruction → List (Nat × Instruction) → Prop
  | zigEmpty : fetchesAt zigProgram
      [(0, .pushRbp), (1, .movRbpRsp), (4, .testRsi), (7, .branchZero),
        (15, .returnOne), (17, .popRbp), (18, .ret)] →
      PcPath zigProgram [.pushRbp, .movRbpRsp, .testRsi, .branchZero,
        .returnOne, .popRbp, .ret]
      [(0, .pushRbp), (1, .movRbpRsp), (4, .testRsi), (7, .branchZero),
        (15, .returnOne), (17, .popRbp), (18, .ret)]
  | zigWrite : fetchesAt zigProgram
      [(0, .pushRbp), (1, .movRbpRsp), (4, .testRsi), (7, .branchZero),
        (9, .storeDlAtRdi), (11, .xorEax), (13, .popRbp), (14, .ret)] →
      PcPath zigProgram [.pushRbp, .movRbpRsp, .testRsi, .branchZero,
        .storeDlAtRdi, .xorEax, .popRbp, .ret]
      [(0, .pushRbp), (1, .movRbpRsp), (4, .testRsi), (7, .branchZero),
        (9, .storeDlAtRdi), (11, .xorEax), (13, .popRbp), (14, .ret)]
  | clangEmpty : fetchesAt clangProgram
      [(0, .testRsi), (3, .branchZero), (10, .returnOne), (12, .ret)] →
      PcPath clangProgram [.testRsi, .branchZero, .returnOne, .ret]
      [(0, .testRsi), (3, .branchZero), (10, .returnOne), (12, .ret)]
  | clangWrite : fetchesAt clangProgram
      [(0, .testRsi), (3, .branchZero), (5, .storeDlAtRdi), (7, .xorEax), (9, .ret)] →
      PcPath clangProgram [.testRsi, .branchZero, .storeDlAtRdi, .xorEax, .ret]
      [(0, .testRsi), (3, .branchZero), (5, .storeDlAtRdi), (7, .xorEax), (9, .ret)]

/-- The two return paths in the independent step semantics. -/
theorem machine_correct (input : Input) (valid : valid input) :
    ∃ code fuel final pcs, Runs input code fuel (initial input) final pcs ∧
      PcPath zigProgram code (List.zip pcs code) ∧
      Output.mk final.status final.memory = specification input := by
  by_cases zero : input.length == 0
  · have zeroNat : input.length = 0 := of_decide_eq_true zero
    let s0 := initial input
    let s1 := pushState s0
    let s2 := frameState s1
    let s3 := testState s2
    let s4 := zeroBranchState s3
    let s5 := oneStatusState s4
    let s6 := emptyPopState s5
    let s7 := emptyRetState s6
    have h0 : Step input .pushRbp s0 s1 :=
      Step.pushRbp (state := s0) (by simp [s0, initial])
    have h1 : Step input .movRbpRsp s1 s2 :=
      Step.movRbpRsp (state := s1) (by simp [s1, s0, initial, pushState])
    have h2 : Step input .testRsi s2 s3 :=
      Step.testRsi (state := s2) (by simp [s2, s1, s0, initial, pushState, frameState])
    have h3 : Step input .branchZero s3 s4 :=
      Step.branchZero (state := s3)
        (by simp [s3, s2, s1, s0, initial, pushState, frameState, testState])
        (by simp [s3, s2, s1, s0, initial, pushState, frameState, testState, zero])
    have h4 : Step input .returnOne s4 s5 :=
      Step.statusOne (state := s4) (by simp [s4, s3, zeroBranchState])
    have h5 : Step input .popRbp s5 s6 :=
      Step.popRbpEmptyPath (state := s5) (by simp [s5, s4, oneStatusState, zeroBranchState])
    have h6 : Step input .ret s6 s7 :=
      Step.retEmpty (state := s6) (by simp [s6, s5, emptyPopState, oneStatusState])
    have run : Runs input [.pushRbp, .movRbpRsp, .testRsi, .branchZero,
        .returnOne, .popRbp, .ret] 7 s0 s7 [0, 1, 4, 7, 15, 17, 18] := by
      simpa [s0, s1, s2, s3, s4, s5, s6, initial, pushState, frameState,
        testState, zeroBranchState, oneStatusState, emptyPopState] using
        (.next h0 (.next h1 (.next h2 (.next h3 (.next h4 (.next h5
          (.next h6 (.zero s7))))))))
    refine ⟨[.pushRbp, .movRbpRsp, .testRsi, .branchZero, .returnOne, .popRbp, .ret],
      7, s7, [0, 1, 4, 7, 15, 17, 18], ?_, ?_, ?_⟩
    · exact run
    · apply PcPath.zigEmpty
      simp [fetchesAt, fetchAt, fetchAt.go, zigProgram, instructionSize]
    · simp [specification, zero, s7, s6, s5, s4, s3, s2, s1, s0,
        emptyRetState, emptyPopState, oneStatusState, zeroBranchState,
        testState, frameState, pushState, initial]
  · have lengthNe : input.length ≠ 0 := by
      intro lengthZero
      have : input.length == 0 := by simp [lengthZero]
      simp [this] at zero
    have positive : input.length > 0 := by omega
    have nonempty : input.length ≤ input.memory.size := by
      have fact := valid.2.2
      rcases fact with empty | bound
      · have : input.length == 0 := by simp [empty]
        simp [this] at zero
      · exact bound
    let s0 := initial input
    let s1 := pushState s0
    let s2 := frameState s1
    let s3 := testState s2
    let s4 := nonzeroBranchState s3
    let s5 := storeState s4
    let s6 := xorState s5
    let s7 := writePopState s6
    let s8 := writeRetState s7
    have h0 : Step input .pushRbp s0 s1 :=
      Step.pushRbp (state := s0) (by simp [s0, initial])
    have h1 : Step input .movRbpRsp s1 s2 :=
      Step.movRbpRsp (state := s1) (by simp [s1, s0, initial, pushState])
    have h2 : Step input .testRsi s2 s3 :=
      Step.testRsi (state := s2) (by simp [s2, s1, s0, initial, pushState, frameState])
    have h3 : Step input .branchZero s3 s4 :=
      Step.branchNonzero (state := s3)
        (by simp [s3, s2, s1, s0, initial, pushState, frameState, testState])
        (by simp [s3, s2, s1, s0, initial, pushState, frameState, testState, zero])
    have bound : s4.pointerOffset < s4.memory.size := by
      simp [s4, s3, s2, s1, s0, initial, pushState, frameState, testState,
        nonzeroBranchState]
      omega
    have h4 : Step input .storeDlAtRdi s4 s5 :=
      Step.store (state := s4)
        (by simp [s4, s3, nonzeroBranchState]) positive bound
    have h5 : Step input .xorEax s5 s6 :=
      Step.xorEax (state := s5) (by simp [s5, s4, storeState, nonzeroBranchState])
    have h6 : Step input .popRbp s6 s7 :=
      Step.popRbpWritePath (state := s6) (by simp [s6, s5, s4, xorState, storeState,
        nonzeroBranchState])
    have h7 : Step input .ret s7 s8 :=
      Step.retWrite (state := s7) (by simp [s7, s6, writePopState, xorState])
    have run : Runs input [.pushRbp, .movRbpRsp, .testRsi, .branchZero,
        .storeDlAtRdi, .xorEax, .popRbp, .ret] 8 s0 s8 [0, 1, 4, 7, 9, 11, 13, 14] := by
      simpa [s0, s1, s2, s3, s4, s5, s6, s7, initial, pushState, frameState,
        testState, nonzeroBranchState, storeState, xorState, writePopState] using
        (.next h0 (.next h1 (.next h2 (.next h3 (.next h4 (.next h5
          (.next h6 (.next h7 (.zero s8)))))))))
    refine ⟨[.pushRbp, .movRbpRsp, .testRsi, .branchZero,
      .storeDlAtRdi, .xorEax, .popRbp, .ret], 8, s8,
      [0, 1, 4, 7, 9, 11, 13, 14], ?_, ?_, ?_⟩
    · exact run
    · apply PcPath.zigWrite
      simp [fetchesAt, fetchAt, fetchAt.go, zigProgram, instructionSize]
    · simp [specification, zero, s8, s7, s6, s5, s4, s3, s2, s1, s0,
        writeRetState, writePopState, xorState, storeState, nonzeroBranchState,
        testState, frameState, pushState, initial, writeFirst]

theorem machine_correct_clang (input : Input) (valid : valid input) :
    ∃ code fuel final pcs, Runs input code fuel (initial input) final pcs ∧
      PcPath clangProgram code (List.zip pcs code) ∧
      Output.mk final.status final.memory = specification input := by
  by_cases zero : input.length == 0
  · let s0 := initial input
    let s1 := clangTestState s0
    let s2 := clangZeroBranchState s1
    let s3 := clangOneState s2
    let s4 := clangEmptyRetState s3
    have h0 : Step input .testRsi s0 s1 :=
      Step.testRsiClang (state := s0) (by simp [s0, initial])
    have h1 : Step input .branchZero s1 s2 :=
      Step.branchZeroClang (state := s1) (by simp [s1, s0, initial, clangTestState])
        (by simp [s1, s0, initial, clangTestState, zero])
    have h2 : Step input .returnOne s2 s3 :=
      Step.statusOneClang (state := s2) (by simp [s2, s1, clangZeroBranchState, clangTestState])
    have h3 : Step input .ret s3 s4 :=
      Step.retEmptyClang (state := s3)
        (by simp [s3, s2, s1, clangOneState, clangZeroBranchState, clangTestState])
    have run : Runs input [.testRsi, .branchZero, .returnOne, .ret] 4 s0 s4 [0, 3, 10, 12] := by
      simpa [s0, s1, s2, s3, initial, clangTestState, clangZeroBranchState,
        clangOneState] using
        (.next h0 (.next h1 (.next h2 (.next h3 (.zero s4)))))
    refine ⟨[.testRsi, .branchZero, .returnOne, .ret], 4, s4,
      [0, 3, 10, 12], run, ?_, ?_⟩
    · apply PcPath.clangEmpty
      simp [fetchesAt, fetchAt, fetchAt.go, clangProgram, instructionSize]
    · simp [specification, zero, s4, s3, s2, s1, s0, initial,
      clangEmptyRetState, clangOneState, clangZeroBranchState, clangTestState]
  · have lengthNe : input.length ≠ 0 := by
      intro lengthZero
      have : input.length == 0 := by simp [lengthZero]
      simp [this] at zero
    have positive : input.length > 0 := by omega
    have nonempty : input.length ≤ input.memory.size := by
      rcases valid.2.2 with empty | bound
      · have : input.length == 0 := by simp [empty]
        simp [this] at zero
      · exact bound
    let s0 := initial input
    let s1 := clangTestState s0
    let s2 := clangNonzeroBranchState s1
    let s3 := clangStoreState s2
    let s4 := clangXorState s3
    let s5 := clangWriteRetState s4
    have h0 : Step input .testRsi s0 s1 :=
      Step.testRsiClang (state := s0) (by simp [s0, initial])
    have h1 : Step input .branchZero s1 s2 :=
      Step.branchNonzeroClang (state := s1) (by simp [s1, s0, initial, clangTestState])
        (by simp [s1, s0, initial, clangTestState, zero])
    have bound : s2.pointerOffset < s2.memory.size := by
      simp [s2, s1, s0, initial, clangNonzeroBranchState, clangTestState]
      omega
    have h2 : Step input .storeDlAtRdi s2 s3 :=
      Step.storeClang (state := s2)
        (by simp [s2, s1, clangNonzeroBranchState, clangTestState]) positive bound
    have h3 : Step input .xorEax s3 s4 :=
      Step.xorEaxClang (state := s3) (by simp [s3, s2, clangStoreState])
    have h4 : Step input .ret s4 s5 :=
      Step.retWriteClang (state := s4) (by simp [s4, s3, clangXorState, clangStoreState])
    have run : Runs input [.testRsi, .branchZero, .storeDlAtRdi, .xorEax, .ret]
        5 s0 s5 [0, 3, 5, 7, 9] := by
      simpa [s0, s1, s2, s3, s4, initial, clangTestState, clangNonzeroBranchState,
        clangStoreState, clangXorState] using
        (.next h0 (.next h1 (.next h2 (.next h3 (.next h4 (.zero s5))))))
    refine ⟨[.testRsi, .branchZero, .storeDlAtRdi, .xorEax, .ret], 5, s5,
      [0, 3, 5, 7, 9],
      run, ?_, ?_⟩
    · apply PcPath.clangWrite
      simp [fetchesAt, fetchAt, fetchAt.go, clangProgram, instructionSize]
    · simp [specification, zero, s5, s4, s3, s2, s1, s0, initial,
      clangWriteRetState, clangXorState, clangStoreState,
      clangNonzeroBranchState, clangTestState, writeFirst]

structure Accepted (file : ByteArray) (symbol : String) where
  image : Aethel.NativeDynamicX86.Image
  target : Aethel.NativeDynamicX86.Symbol
  code : List UInt8
  instructions : List Instruction
  parsed : Aethel.NativeDynamicX86.parse file = some image
  found : Aethel.NativeDynamicX86.lookupSymbol image file symbol = some target
  fetched : image.fetch file target.value target.size = some code
  decoded : decode code = some instructions

def checkNative (file : ByteArray) (symbol : String) : Except String (Accepted file symbol) := do
  match parsed : Aethel.NativeDynamicX86.parse file with
    | none => throw "unsupported x86-64 Linux ET_DYN image"
    | some image =>
      match found : Aethel.NativeDynamicX86.lookupSymbol image file symbol with
      | none => throw s!"missing exported dynamic function symbol: {symbol}"
      | some target =>
        match fetched : image.fetch file target.value target.size with
        | none => throw "function symbol is outside a file-backed load segment"
        | some code =>
          match decoded : decode code with
          | none => throw "unsupported dynamic slice function instructions"
          | some instructions =>
            return ⟨image, target, code, instructions, parsed, found, fetched, decoded⟩

theorem Accepted.correspondence {file : ByteArray} {symbol : String}
    (accepted : Accepted file symbol) (input : Input) (validInput : valid input) :
    (accepted.code = [0x55, 0x48, 0x89, 0xe5, 0x48, 0x85, 0xf6, 0x74, 0x06,
        0x88, 0x17, 0x31, 0xc0, 0x5d, 0xc3, 0xb0, 0x01, 0x5d, 0xc3] ∧
      accepted.instructions = [.pushRbp, .movRbpRsp, .testRsi, .branchZero,
        .storeDlAtRdi, .xorEax, .popRbp, .ret, .returnOne, .popRbp, .ret] ∧
      (∃ path fuel final pcs, Runs input path fuel (initial input) final pcs ∧
        PcPath accepted.instructions path (List.zip pcs path) ∧
        Output.mk final.status final.memory = specification input)) ∨
    (accepted.code = [0x48, 0x85, 0xf6, 0x74, 0x05, 0x88, 0x17,
        0x31, 0xc0, 0xc3, 0xb0, 0x01, 0xc3] ∧
      accepted.instructions = [.testRsi, .branchZero, .storeDlAtRdi, .xorEax,
        .ret, .returnOne, .ret] ∧
      (∃ path fuel final pcs, Runs input path fuel (initial input) final pcs ∧
        PcPath accepted.instructions path (List.zip pcs path) ∧
        Output.mk final.status final.memory = specification input)) := by
  have decoded := accepted.decoded
  by_cases zig : accepted.code ==
      [0x55, 0x48, 0x89, 0xe5, 0x48, 0x85, 0xf6, 0x74, 0x06,
        0x88, 0x17, 0x31, 0xc0, 0x5d, 0xc3, 0xb0, 0x01, 0x5d, 0xc3]
  · simp [decode, zig] at decoded
    have inst := decoded.symm
    have codeBytes : accepted.code =
        [0x55, 0x48, 0x89, 0xe5, 0x48, 0x85, 0xf6, 0x74, 0x06,
          0x88, 0x17, 0x31, 0xc0, 0x5d, 0xc3, 0xb0, 0x01, 0x5d, 0xc3] := by
      simpa [beq_iff_eq] using zig
    exact Or.inl ⟨codeBytes, inst, by simpa [inst, zigProgram] using
      (machine_correct input validInput)⟩
  · by_cases clang : accepted.code ==
        [0x48, 0x85, 0xf6, 0x74, 0x05, 0x88, 0x17, 0x31, 0xc0, 0xc3, 0xb0, 0x01, 0xc3]
    · simp [decode, zig, clang] at decoded
      have inst := decoded.symm
      have codeBytes : accepted.code =
          [0x48, 0x85, 0xf6, 0x74, 0x05, 0x88, 0x17, 0x31, 0xc0, 0xc3, 0xb0, 0x01, 0xc3] := by
        simpa [beq_iff_eq] using clang
      exact Or.inr ⟨codeBytes, inst, by simpa [inst, clangProgram] using
        (machine_correct_clang input validInput)⟩
    · simp [decode, zig, clang] at decoded

end Aethel.NativeDynamicX86.Slice

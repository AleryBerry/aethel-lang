import Aethel.Native.LinuxX86

namespace Aethel.NativeLinuxX86.Trace

inductive Access where
  | read (slot : Nat) (value : UInt8)
  | write (slot : Nat) (value : UInt8)
  | call (target slot : Nat)
  | ret
  deriving BEq, DecidableEq, Repr

inductive Condition where
  | always | eq | ne | lt | le | gt | ge

inductive Instruction where
  | store (slot : Nat) (value : UInt8)
  | load (slot : Nat)
  | storeAL (slot : Nat)
  | compare (value : UInt8)
  | compareSlot (slot : Nat)
  | subtract (value : UInt8)
  | jump (condition : Condition) (rel : Int)
  | maskHigh
  | setSix
  | extractHigh
  | resultAL
  | resultSlot (slot : Nat)
  | movAL (value : UInt8)
  | movEax (value : Nat)
  | leaArg (slot : Nat)
  | lenOne
  | reserveCallFrame
  | releaseCallFrame
  | call (rel : Int)
  | storeArg (value : UInt8)
  | ret
  | exit

private def unsigned32 (a b c d : UInt8) : Nat :=
  a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat

private def signedWord (width number : Nat) : Int :=
  if number < 2 ^ (width - 1) then number else (number : Int) - 2 ^ width

private def stackSlot (displacement : UInt8) : Option Nat :=
  if displacement.toNat ≥ 128 then some (255 - displacement.toNat) else none

private def jumpCondition (op : Nat) : Option Condition :=
  match op with
  | 2 => some .lt
  | 3 => some .ge
  | 4 => some .eq
  | 5 => some .ne
  | 6 => some .le
  | 7 => some .gt
  | _ => none

/-- Fetches each entire instruction from a single executable segment. Only the
encodings used by the direct LLVM record profile are in this decoder. -/
def decode (image : Image) (file : ByteArray) (pc : Nat) : Option (Nat × Instruction) := do
  let fetch := image.fetch file pc
  let instruction ← fetch 1
  match instruction with
  | [0xc6] =>
    if (← fetch 2) == [0xc6, 0x07] then
      let [0xc6, 0x07, value] ← fetch 3 | none
      return (3, .storeArg value)
    let [0xc6, 0x44, 0x24, displacement, value] ← fetch 5 | none
    return (5, .store (← stackSlot displacement) value)
  | [0x8a] =>
    let [0x8a, 0x44, 0x24, displacement] ← fetch 4 | none
    return (4, .load (← stackSlot displacement))
  | [0x88] =>
    let [0x88, 0x44, 0x24, displacement] ← fetch 4 | none
    return (4, .storeAL (← stackSlot displacement))
  | [0x3a] =>
    let [0x3a, 0x44, 0x24, displacement] ← fetch 4 | none
    return (4, .compareSlot (← stackSlot displacement))
  | [0x3c] =>
    let [0x3c, value] ← fetch 2 | none
    return (2, .compare value)
  | [0x2c] =>
    let [0x2c, value] ← fetch 2 | none
    return (2, .subtract value)
  | [0x24] =>
    let [0x24, 0xf0] ← fetch 2 | none
    return (2, .maskHigh)
  | [0x0c] =>
    let [0x0c, 0x06] ← fetch 2 | none
    return (2, .setSix)
  | [0xc0] =>
    let [0xc0, 0xe8, 0x04] ← fetch 3 | none
    return (3, .extractHigh)
  | [0xb0] =>
    let [0xb0, value] ← fetch 2 | none
    return (2, .movAL value)
  | [0xb8] =>
    let [0xb8, a, b, c, d] ← fetch 5 | none
    return (5, .movEax (unsigned32 a b c d))
  | [0x48] =>
    match ← fetch 5 with
    | [0x48, 0x8d, 0x7c, 0x24, displacement] =>
      return (5, .leaArg (← stackSlot displacement))
    | _ =>
      match ← fetch 7 with
      | [0x48, 0x81, 0xec, 0x80, 0, 0, 0] => return (7, .reserveCallFrame)
      | [0x48, 0x81, 0xc4, 0x80, 0, 0, 0] => return (7, .releaseCallFrame)
      | _ => none
  | [0xbe] =>
    let [0xbe, 1, 0, 0, 0] ← fetch 5 | none
    return (5, .lenOne)
  | [0xe8] =>
    let [0xe8, a, b, c, d] ← fetch 5 | none
    return (5, .call (signedWord 32 (unsigned32 a b c d)))
  | [0xc3] => return (1, .ret)
  | [0xeb] =>
    let [0xeb, rel] ← fetch 2 | none
    return (2, .jump .always (signedWord 8 rel.toNat))
  | [0xe9] =>
    let [0xe9, a, b, c, d] ← fetch 5 | none
    return (5, .jump .always (signedWord 32 (unsigned32 a b c d)))
  | [0x0f] =>
    let [0x0f, op] ← fetch 2 | none
    match op with
    | 5 => return (2, .exit)
    | 0xb6 =>
      match ← fetch 3 with
      | [0x0f, 0xb6, 0xf8] => return (3, .resultAL)
      | _ =>
        let [0x0f, 0xb6, 0x7c, 0x24, displacement] ← fetch 5 | none
        return (5, .resultSlot (← stackSlot displacement))
    | _ =>
      let [0x0f, _, a, b, c, d] ← fetch 6 | none
      let condition ← jumpCondition (op.toNat - 0x80)
      return (6, .jump condition (signedWord 32 (unsigned32 a b c d)))
  | [op] =>
    let [_, rel] ← fetch 2 | none
    let condition ← jumpCondition (op.toNat - 0x70)
    return (2, .jump condition (signedWord 8 rel.toNat))
  | _ => none

/-- Slots are byte addresses relative to the unchanged entry stack pointer.
`none` denotes a byte whose entry value cannot be relied on. -/
structure State where
  pc : Nat
  al : Option UInt8 := none
  raxHigh : Option Nat := none
  rdi : Option Nat := none
  argSlot : Option Nat := none
  lenOne : Bool := false
  callFrame : Bool := false
  returnPC : Option Nat := none
  flags : Option (UInt8 × UInt8) := none
  slots : Array (Option UInt8)

def initial (image : Image) (size : Nat) : State :=
  { pc := image.entry, slots := Array.replicate size none }

private def readSlot (s : State) (slot : Nat) : Option UInt8 :=
  s.slots[slot]?.join

private def writeSlot (s : State) (slot : Nat) (value : UInt8) : Option State :=
  if slot < s.slots.size then some { s with slots := s.slots.set! slot (some value) } else none

private def test (s : State) : Condition → Option Bool
  | .always => some true
  | condition => do
    let (a, b) ← s.flags
    return match condition with
      | .always => true
      | .eq => a == b
      | .ne => a != b
      | .lt => a < b
      | .le => a ≤ b
      | .gt => a > b
      | .ge => a ≥ b

private def relativeTarget (base : Nat) (displacement : Int) : Option Nat :=
  let target := (base : Int) + displacement
  if target ≥ 0 ∧ target < 2 ^ 47 then some target.toNat else none

private def advance (s : State) (width : Nat) : State :=
  { s with pc := s.pc + width }

private def executeOrdinary (s : State) (width : Nat) (instruction : Instruction) :
    Option (List Access × (State ⊕ UInt8)) := do
  let next := advance s width
  match instruction with
  | .store slot value =>
    return ([.write slot value], .inl (← writeSlot next slot value))
  | .load slot =>
    let value ← readSlot s slot
    return ([.read slot value], .inl { next with al := some value })
  | .storeAL slot =>
    let value ← s.al
    return ([.write slot value], .inl (← writeSlot next slot value))
  | .compare value =>
    let al ← s.al
    return ([], .inl { next with flags := some (al, value) })
  | .compareSlot slot =>
    let al ← s.al
    let value ← readSlot s slot
    return ([.read slot value], .inl { next with flags := some (al, value) })
  | .subtract value =>
    let al ← s.al
    return ([], .inl { next with al := some (al - value), flags := some (al, value) })
  | .jump condition displacement =>
    let taken ← test s condition
    let pc ← if taken then relativeTarget next.pc displacement else some next.pc
    return ([], .inl { next with pc })
  | .maskHigh =>
    let al ← s.al
    return ([], .inl { next with al := some (al &&& 0xf0), flags := none })
  | .setSix =>
    let al ← s.al
    return ([], .inl { next with al := some (al ||| 6), flags := none })
  | .extractHigh =>
    let al ← s.al
    return ([], .inl { next with al := some (al >>> 4), flags := none })
  | .resultAL =>
    let al ← s.al
    return ([], .inl { next with rdi := some al.toNat, argSlot := none })
  | .resultSlot slot =>
    let value ← readSlot s slot
    return ([.read slot value], .inl { next with rdi := some value.toNat, argSlot := none })
  | .movAL value => return ([], .inl { next with al := some value })
  | .movEax value =>
    return ([], .inl { next with al := some (UInt8.ofNat value), raxHigh := some (value / 256) })
  | .leaArg slot =>
    if slot ≥ s.slots.size then none else
      return ([], .inl { next with argSlot := some slot, rdi := none })
  | .lenOne =>
    return ([], .inl { next with lenOne := true })
  | .reserveCallFrame =>
    return ([], .inl { next with callFrame := true, flags := none })
  | .exit =>
    if s.al != some 60 || s.raxHigh != some 0 then none else
      return ([], .inr (UInt8.ofNat (← s.rdi)))
  | _ => none

/-- Instruction effects independently of the ELF decoder and run checker.
The entry stack is assumed to have 136 writable private bytes below its stack
pointer. The first 128 hold data and scratch slots, and a call temporarily
uses the next eight bytes for the return address. Only the supported leaf
operations can execute while a call frame is live. -/
def execute (s : State) (width : Nat) (instruction : Instruction) :
    Option (List Access × (State ⊕ UInt8)) := do
  let next := advance s width
  let inside := s.returnPC.isSome
  match instruction with
  | .storeArg value =>
    if !inside then none else
    let slot ← s.argSlot
    return ([.write slot value], .inl (← writeSlot next slot value))
  | .ret =>
    let pc ← s.returnPC
    return ([.ret], .inl { next with pc, returnPC := none })
  | .call displacement =>
    if !s.callFrame || inside || !s.lenOne then none else
    let slot ← s.argSlot
    let _ ← readSlot s slot
    let pc ← relativeTarget next.pc displacement
    return ([.call pc slot], .inl { next with pc, returnPC := some next.pc })
  | .releaseCallFrame =>
    if !s.callFrame || inside then none else
    return ([], .inl { next with callFrame := false, flags := none })
  | _ =>
    if s.callFrame then none else
    executeOrdinary s width instruction

/-- Declarative effects of ordinary instructions in the entry frame. -/
inductive OrdinaryStep (s : State) (width : Nat) :
    Instruction → List Access → (State ⊕ UInt8) → Prop
  | store {slot value after} (write : writeSlot (advance s width) slot value = some after) :
      OrdinaryStep s width (.store slot value) [.write slot value] (.inl after)
  | load {slot value} (read : readSlot s slot = some value) :
      OrdinaryStep s width (.load slot) [.read slot value]
        (.inl { advance s width with al := some value })
  | storeAL {slot al after} (value : s.al = some al)
      (write : writeSlot (advance s width) slot al = some after) :
      OrdinaryStep s width (.storeAL slot) [.write slot al] (.inl after)
  | compare {al value} (left : s.al = some al) :
      OrdinaryStep s width (.compare value) []
        (.inl { advance s width with flags := some (al, value) })
  | compareSlot {al slot value} (left : s.al = some al) (read : readSlot s slot = some value) :
      OrdinaryStep s width (.compareSlot slot) [.read slot value]
        (.inl { advance s width with flags := some (al, value) })
  | subtract {al value} (left : s.al = some al) :
      OrdinaryStep s width (.subtract value) []
        (.inl { advance s width with al := some (al - value), flags := some (al, value) })
  | taken {cond rel pc} (holds : test s cond = some true)
      (target : relativeTarget (s.pc + width) rel = some pc) :
      OrdinaryStep s width (.jump cond rel) [] (.inl { advance s width with pc })
  | fallthrough {cond rel} (fails : test s cond = some false) :
      OrdinaryStep s width (.jump cond rel) [] (.inl (advance s width))
  | maskHigh {al} (value : s.al = some al) :
      OrdinaryStep s width .maskHigh []
        (.inl { advance s width with al := some (al &&& 0xf0), flags := none })
  | setSix {al} (value : s.al = some al) :
      OrdinaryStep s width .setSix []
        (.inl { advance s width with al := some (al ||| 6), flags := none })
  | extractHigh {al} (value : s.al = some al) :
      OrdinaryStep s width .extractHigh []
        (.inl { advance s width with al := some (al >>> 4), flags := none })
  | resultAL {al} (value : s.al = some al) :
      OrdinaryStep s width .resultAL []
        (.inl { advance s width with rdi := some al.toNat, argSlot := none })
  | resultSlot {slot value} (read : readSlot s slot = some value) :
      OrdinaryStep s width (.resultSlot slot) [.read slot value]
        (.inl { advance s width with rdi := some value.toNat, argSlot := none })
  | movAL {value} :
      OrdinaryStep s width (.movAL value) [] (.inl { advance s width with al := some value })
  | movEax {value} :
      OrdinaryStep s width (.movEax value) []
        (.inl { advance s width with al := some (UInt8.ofNat value), raxHigh := some (value / 256) })
  | leaArg {slot} (bound : slot < s.slots.size) :
      OrdinaryStep s width (.leaArg slot) []
        (.inl { advance s width with argSlot := some slot, rdi := none })
  | lenOne :
      OrdinaryStep s width .lenOne [] (.inl { advance s width with lenOne := true })
  | reserveCallFrame :
      OrdinaryStep s width .reserveCallFrame []
        (.inl { advance s width with callFrame := true, flags := none })
  | exit {status} (number : s.al = some 60) (high : s.raxHigh = some 0)
      (argument : s.rdi = some status) :
      OrdinaryStep s width .exit [] (.inr (UInt8.ofNat status))

/-- The modeled SysV call reserves return-address storage separate from
the logical slots. The leaf can write its single byte slice and return. -/
inductive InstructionStep (s : State) (width : Nat) :
    Instruction → List Access → (State ⊕ UInt8) → Prop
  | ordinary {instruction events result} (entryFrame : s.callFrame = false)
      (step : OrdinaryStep s width instruction events result) :
      InstructionStep s width instruction events result
  | storeArg {value slot after pc} (inside : s.returnPC = some pc)
      (argument : s.argSlot = some slot)
      (write : writeSlot (advance s width) slot value = some after) :
      InstructionStep s width (.storeArg value) [.write slot value] (.inl after)
  | ret {pc} (returning : s.returnPC = some pc) :
      InstructionStep s width .ret [.ret] (.inl { advance s width with pc, returnPC := none })
  | call {rel slot value pc}
      (reserved : s.callFrame = true) (outside : s.returnPC = none)
      (length : s.lenOne = true) (argument : s.argSlot = some slot)
      (initialized : readSlot s slot = some value)
      (target : relativeTarget (s.pc + width) rel = some pc) :
      InstructionStep s width (.call rel) [.call pc slot]
        (.inl { advance s width with pc, returnPC := some (s.pc + width) })
  | releaseCallFrame (reserved : s.callFrame = true) (outside : s.returnPC = none) :
      InstructionStep s width .releaseCallFrame []
        (.inl { advance s width with callFrame := false, flags := none })

private theorem executeOrdinary_sound {s width instruction events result}
    (checked : executeOrdinary s width instruction = some (events, result)) :
    OrdinaryStep s width instruction events result := by
  cases instruction <;> simp only [executeOrdinary] at checked
  all_goals try contradiction
  all_goals try (cases checked; constructor)
  case store slot value =>
    cases h : writeSlot (advance s width) slot value <;> simp [h] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .store h
  case load slot =>
    cases h : readSlot s slot <;> simp [h] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .load h
  case storeAL slot =>
    cases h : s.al <;> simp [h] at checked
    rename_i al
    cases hw : writeSlot (advance s width) slot al <;> simp [hw] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .storeAL h hw
  case compare value =>
    cases h : s.al <;> simp [h] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .compare h
  case compareSlot slot =>
    cases h : s.al <;> simp [h] at checked
    cases hr : readSlot s slot <;> simp [hr] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .compareSlot h hr
  case subtract value =>
    cases h : s.al <;> simp [h] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .subtract h
  case jump condition rel =>
    cases h : test s condition <;> simp [h] at checked
    rename_i taken
    cases taken <;> simp at checked
    · obtain ⟨rfl, rfl⟩ := checked
      exact .fallthrough h
    · cases ht : relativeTarget (advance s width).pc rel <;> simp [ht] at checked
      obtain ⟨rfl, rfl⟩ := checked
      exact .taken h ht
  case maskHigh =>
    cases h : s.al <;> simp [h] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .maskHigh h
  case setSix =>
    cases h : s.al <;> simp [h] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .setSix h
  case extractHigh =>
    cases h : s.al <;> simp [h] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .extractHigh h
  case resultAL =>
    cases h : s.al <;> simp [h] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .resultAL h
  case resultSlot slot =>
    cases h : readSlot s slot <;> simp [h] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .resultSlot h
  case leaArg slot =>
    by_cases h : slot < s.slots.size
    · simp [Nat.not_le.mpr h] at checked
      obtain ⟨rfl, rfl⟩ := checked
      exact .leaArg h
    · simp [Nat.le_of_not_gt h] at checked
  case exit =>
    by_cases hal : s.al = some 60 <;> simp [hal] at checked
    by_cases hh : s.raxHigh = some 0 <;> simp [hh] at checked
    cases hr : s.rdi <;> simp [hr] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .exit hal hh hr

theorem execute_sound {s width instruction events result}
    (checked : execute s width instruction = some (events, result)) :
    InstructionStep s width instruction events result := by
  cases instruction <;> simp only [execute] at checked
  all_goals try (
    cases hFrame : s.callFrame <;> simp [hFrame] at checked
    exact .ordinary hFrame (executeOrdinary_sound checked))
  case storeArg value =>
    cases hc : s.returnPC <;> simp [hc] at checked
    cases ha : s.argSlot <;> simp [ha] at checked
    rename_i slot
    cases hw : writeSlot (advance s width) slot value <;> simp [hw] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .storeArg hc ha hw
  case ret =>
    cases hc : s.returnPC <;> simp [hc] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .ret hc
  case call rel =>
    cases hf : s.callFrame <;> simp [hf] at checked
    cases hr : s.returnPC <;> simp [hr] at checked
    cases hl : s.lenOne <;> simp [hl] at checked
    cases ha : s.argSlot <;> simp [ha] at checked
    rename_i slot
    cases hm : readSlot s slot <;> simp [hm] at checked
    cases ht : relativeTarget (advance s width).pc rel <;> simp [ht] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .call hf hr hl ha hm ht
  case releaseCallFrame =>
    cases hf : s.callFrame <;> simp [hf] at checked
    cases hr : s.returnPC <;> simp [hr] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact .releaseCallFrame hf hr

inductive Runs (image : Image) (file : ByteArray) : State → List Access → UInt8 → Prop
  | halt {s width instruction events status}
      (decoded : decode image file s.pc = some (width, instruction))
      (executed : InstructionStep s width instruction events (.inr status)) :
      Runs image file s events status
  | next {s width instruction events after tailEvents status}
      (decoded : decode image file s.pc = some (width, instruction))
      (executed : InstructionStep s width instruction events (.inl after))
      (tail : Runs image file after tailEvents status) :
      Runs image file s (events ++ tailEvents) status

/-- Bounded evaluation rejects undecodable, unsafe, or unfinished execution. -/
def run (fuel : Nat) (image : Image) (file : ByteArray) (s : State) :
    Option (List Access × UInt8) :=
  match fuel with
  | 0 => none
  | n + 1 => do
    let (width, instruction) ← decode image file s.pc
    let (events, result) ← execute s width instruction
    match result with
    | .inr status => return (events, status)
    | .inl after =>
      let (tailEvents, status) ← run n image file after
      return (events ++ tailEvents, status)

theorem run_sound {fuel image file state events status}
    (checked : run fuel image file state = some (events, status)) :
    Runs image file state events status := by
  induction fuel generalizing state events with
  | zero => simp [run] at checked
  | succ fuel ih =>
    cases hDecode : decode image file state.pc with
    | none => simp [run, hDecode] at checked
    | some decoded =>
      obtain ⟨width, instruction⟩ := decoded
      cases hExecute : execute state width instruction with
      | none => simp [run, hDecode, hExecute] at checked
      | some executed =>
        obtain ⟨headEvents, result⟩ := executed
        cases result with
        | inr actual =>
          simp [run, hDecode, hExecute] at checked
          obtain ⟨rfl, rfl⟩ := checked
          exact .halt hDecode (execute_sound hExecute)
        | inl after =>
          cases hTail : run fuel image file after with
          | none => simp [run, hDecode, hExecute, hTail] at checked
          | some tail =>
            obtain ⟨rest, actual⟩ := tail
            simp [run, hDecode, hExecute, hTail] at checked
            obtain ⟨rfl, rfl⟩ := checked
            exact .next hDecode (execute_sound hExecute) (ih hTail)

end Aethel.NativeLinuxX86.Trace

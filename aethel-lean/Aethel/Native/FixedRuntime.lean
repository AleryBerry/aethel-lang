import Aethel.Math.Fixed64
import Init.Data.BitVec.Bitblast

/-!
System V AMD64 leaf profile for checked Q32.32 addition and subtraction.
Arguments are RDI and RSI. The pair of return words is RAX and RDX.
The model assumes execution at the beginning of the checked sequence and
a valid ABI return address at RSP. It stops at RET and observes only the
return words. The proof does not cover the caller, loader or hardware.
-/
namespace Aethel.Native.FixedRuntime

inductive Op where
  | add | sub
  deriving DecidableEq, BEq, Repr

def bytes (op : Op) : List UInt8 :=
  [0x48, 0x89, 0xf8, 0x48, if op == .add then 0x01 else 0x29, 0xf0,
   0x0f, 0x90, 0xc2, 0x0f, 0xb6, 0xd2, 0xc3]

def check (op : Op) (code : List UInt8) : Bool := code == bytes op

def eval (op : Op) (x y : BitVec 64) : Except Fixed64.Error (BitVec 64) :=
  match op with
  | .add => Fixed64.add x y
  | .sub => Fixed64.sub x y

def observe (r : BitVec 64 × BitVec 64) : Except Fixed64.Error (BitVec 64) :=
  if r.2 = 0 then .ok r.1 else .error .overflow

/-- SETO DL writes one byte. MOVZX EDX, DL clears the rest of EDX.
    The 32-bit register write also clears the upper half of RDX. -/
def status (overflow : Bool) : BitVec 64 :=
  let dl : BitVec 8 := if overflow then 1 else 0
  (dl.zeroExtend 32).zeroExtend 64

/-- Decode only the supported instruction sequence. The arithmetic path
    computes the wrapped ALU result and OF from operand and result signs. -/
def run (code : List UInt8) (rdi rsi : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  match code with
  | [0x48, 0x89, 0xf8, 0x48, opcode, 0xf0, 0x0f, 0x90, 0xc2, 0x0f, 0xb6, 0xd2, 0xc3] =>
    let rax := rdi
    match opcode with
    | 0x01 =>
      let sum := rax + rsi
      let oflag := rax.msb == rsi.msb && !(sum.msb == rax.msb)
      some (sum, status oflag)
    | 0x29 =>
      let diff := rax - rsi
      let oflag := (!rax.msb && rsi.msb && diff.msb) || (rax.msb && !rsi.msb && !diff.msb)
      some (diff, status oflag)
    | _ => none
  | _ => none

private theorem run_add (x y : BitVec 64) :
    run (bytes .add) x y = some (x + y, status (x.saddOverflow y)) := by
  rw [BitVec.saddOverflow_eq]
  rfl

private theorem run_sub (x y : BitVec 64) :
    run (bytes .sub) x y = some (x - y, status (x.ssubOverflow y)) := by
  rw [BitVec.ssubOverflow_eq]
  rfl

private theorem result_correct (value : BitVec 64) (n : Int) (flag : Bool)
    (overflow : flag = true → n < Fixed64.minRaw ∨ Fixed64.maxRaw < n)
    (fits : ¬flag → value.toInt = n) :
    observe (value, status flag) = Fixed64.pack n ∧
      (status flag = 0 ∨ status flag = 1) := by
  cases flag
  · exact ⟨((Fixed64.pack_ok_iff n value).mpr (fits (by decide))).symm, .inl rfl⟩
  · exact ⟨((Fixed64.pack_overflow_iff n).mpr (overflow rfl)).symm, .inr rfl⟩

theorem check_sound {op code} (h : check op code = true) (x y : BitVec 64) :
    ∃ r, run code x y = some r ∧ observe r = eval op x y ∧
      (r.2 = 0 ∨ r.2 = 1) := by
  have hc : code = bytes op := eq_of_beq h
  subst code
  cases op
  · refine ⟨_, run_add x y, result_correct _ (x.toInt + y.toInt) _ ?_ BitVec.toInt_add_of_not_saddOverflow⟩
    simp [BitVec.saddOverflow, Fixed64.minRaw, Fixed64.maxRaw]
    omega
  · refine ⟨_, run_sub x y, result_correct _ (x.toInt - y.toInt) _ ?_ BitVec.toInt_sub_of_not_ssubOverflow⟩
    simp [BitVec.ssubOverflow, Fixed64.minRaw, Fixed64.maxRaw]
    omega
end Aethel.Native.FixedRuntime

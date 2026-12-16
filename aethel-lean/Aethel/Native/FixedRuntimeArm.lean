import Aethel.Native.FixedRuntime

/-!
AAPCS64 leaf profile. Assume aligned execution at the checked code and a
valid return address in X30. ADDS/SUBS write X0 and the NZCV flags, of
which only V is read. CSET X1, VS writes one on overflow and zero otherwise.
Stop at RET, observing both return words and no memory effects.
-/
namespace Aethel.Native.FixedRuntimeArm

open FixedRuntime (Op observe eval)

def bytes (op : Op) : List UInt8 :=
  [0x00, 0x00, 0x01, if op == .add then 0xab else 0xeb,
   0xe1, 0x77, 0x9f, 0x9a, 0xc0, 0x03, 0x5f, 0xd6]

def check (op : Op) (code : List UInt8) : Bool := code == bytes op

/-- Only the unshifted X0, X0, X1 encodings are supported. -/
def run (code : List UInt8) (x0 x1 : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  match code with
  | [0x00, 0x00, 0x01, op, 0xe1, 0x77, 0x9f, 0x9a, 0xc0, 0x03, 0x5f, 0xd6] =>
    match op with
    | 0xab => some (x0 + x1, if x0.saddOverflow x1 then 1 else 0)
    | 0xeb => some (x0 - x1, if x0.ssubOverflow x1 then 1 else 0)
    | _ => none
  | _ => none

/-- Even the wrapped payload on overflow agrees with the AMD64 model. -/
theorem same_words (op : Op) (x y : BitVec 64) :
    run (bytes op) x y = FixedRuntime.run (FixedRuntime.bytes op) x y := by
  cases op
  · dsimp [run, bytes, FixedRuntime.run, FixedRuntime.bytes, FixedRuntime.status]
    rw [BitVec.saddOverflow_eq]
    cases (x.msb == y.msb && !((x + y).msb == x.msb)) <;> rfl
  · dsimp [run, bytes, FixedRuntime.run, FixedRuntime.bytes, FixedRuntime.status]
    rw [BitVec.ssubOverflow_eq]
    cases ((!x.msb && y.msb && (x - y).msb) || (x.msb && !y.msb && !(x - y).msb)) <;> rfl

theorem check_sound {op code} (h : check op code = true) (x y : BitVec 64) :
    ∃ r, run code x y = some r ∧ observe r = eval op x y ∧ (r.2 = 0 ∨ r.2 = 1) := by
  have hc : code = bytes op := eq_of_beq h
  subst code
  rw [same_words]
  exact FixedRuntime.check_sound (op := op) (code := FixedRuntime.bytes op) (beq_self_eq_true _) x y

end Aethel.Native.FixedRuntimeArm

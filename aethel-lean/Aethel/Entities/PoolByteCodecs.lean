import Aethel.Entities.Pool

/-!
Fixed-width little-endian byte codecs for `UInt8`, `UInt32`, `UInt64`,
packed handles, and `SlotWord` (24 + 20 + 1 + 1 + 1 + 17 = 64 bits).
-/
namespace Aethel.Entities.Pool.Byte

structure Codec (α : Type u) where
  width : Nat
  encode : α → List UInt8
  decode : List UInt8 → Option α
  encode_length : ∀ x, (encode x).length = width
  decode_encode : ∀ x, decode (encode x) = some x

def encodeLE (n : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => UInt8.ofNat (n % 256) :: encodeLE (n / 256) k

def decodeLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decodeLE bs

theorem encodeLE_length (n k : Nat) : (encodeLE n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [encodeLE, ih]

theorem decodeLE_encodeLE (n k : Nat) (h : n < 2 ^ (8 * k)) :
    decodeLE (encodeLE n k) = n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at h
    have : n = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    have hdiv : n / 256 < 2 ^ (8 * k) := by
      rw [Nat.mul_succ, Nat.pow_add] at h
      omega
    simp only [encodeLE, decodeLE, ih (n / 256) hdiv]
    have hmod : n % 256 < 256 := Nat.mod_lt n (by decide)
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hmod]
    omega

def uint8Codec : Codec UInt8 where
  width := 1
  encode b := [b]
  decode
    | [b] => some b
    | _ => none
  encode_length _ := rfl
  decode_encode _ := rfl

def uint32Codec : Codec UInt32 where
  width := 4
  encode x := encodeLE x.toNat 4
  decode bs :=
    if bs.length == 4 then some (UInt32.ofNat (decodeLE bs))
    else none
  encode_length x := encodeLE_length x.toNat 4
  decode_encode x := by
    simp only [encodeLE_length, beq_self_eq_true, ↓reduceIte]
    rw [decodeLE_encodeLE x.toNat 4 (by simpa using x.toNat_lt)]
    simp [UInt32.ofNat_toNat]

def uint64Codec : Codec UInt64 where
  width := 8
  encode x := encodeLE x.toNat 8
  decode bs :=
    if bs.length == 8 then some (UInt64.ofNat (decodeLE bs))
    else none
  encode_length x := encodeLE_length x.toNat 8
  decode_encode x := by
    simp only [encodeLE_length, beq_self_eq_true, ↓reduceIte]
    rw [decodeLE_encodeLE x.toNat 8 (by simpa using x.toNat_lt)]
    simp [UInt64.ofNat_toNat]

def packedHandleCodec : Codec UInt64 := uint64Codec

structure SlotWord where
  dense_or_next : Fin slotLimit
  generation : Fin generationLimit
  occupied : Bool
  retired : Bool
  inFreeList : Bool
  padding : Fin (2 ^ 17)
  deriving DecidableEq, Repr

def SlotWord.toNat (w : SlotWord) : Nat :=
  w.dense_or_next.val +
  slotLimit * (w.generation.val +
  generationLimit * ((if w.occupied then 1 else 0) +
  2 * ((if w.retired then 1 else 0) +
  2 * ((if w.inFreeList then 1 else 0) +
  2 * w.padding.val))))

theorem SlotWord.toNat_lt (w : SlotWord) : w.toNat < 2 ^ 64 := by
  have hd : w.dense_or_next.val < 2 ^ 24 := by
    have := w.dense_or_next.isLt
    unfold slotLimit at this
    exact this
  have hg : w.generation.val < 2 ^ 20 := by
    have := w.generation.isLt
    unfold generationLimit at this
    exact this
  have hp : w.padding.val < 2 ^ 17 := w.padding.isLt
  unfold SlotWord.toNat slotLimit generationLimit
  cases w.occupied <;> cases w.retired <;> cases w.inFreeList <;> simp <;> omega

def SlotWord.ofNat (n : Nat) : Option SlotWord :=
  if _ : n < 2 ^ 64 then
    let d := n % slotLimit
    let n1 := n / slotLimit
    let g := n1 % generationLimit
    let n2 := n1 / generationLimit
    let occ := n2 % 2 == 1
    let n3 := n2 / 2
    let ret := n3 % 2 == 1
    let n4 := n3 / 2
    let inf := n4 % 2 == 1
    let pad := (n4 / 2) % (2 ^ 17)
    some ⟨⟨d, Nat.mod_lt _ (by unfold slotLimit; decide)⟩,
          ⟨g, Nat.mod_lt _ (by unfold generationLimit; decide)⟩,
          occ, ret, inf,
          ⟨pad, Nat.mod_lt _ (by decide)⟩⟩
  else none

theorem SlotWord.ofNat_toNat (w : SlotWord) : SlotWord.ofNat w.toNat = some w := by
  have hlt := w.toNat_lt
  simp only [SlotWord.ofNat, hlt, ↓reduceDIte]
  have hd : w.dense_or_next.val < slotLimit := w.dense_or_next.isLt
  have hg : w.generation.val < generationLimit := w.generation.isLt
  have hp : w.padding.val < 2 ^ 17 := w.padding.isLt
  have hsl : 0 < slotLimit := by unfold slotLimit; decide
  have hgl : 0 < generationLimit := by unfold generationLimit; decide
  cases w with
  | mk dense gen occ ret inf pad =>
    cases occ <;> cases ret <;> cases inf <;>
    simp only [SlotWord.toNat, slotLimit, generationLimit, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, SlotWord.mk.injEq, Fin.ext_iff, beq_iff_eq, beq_eq_false_iff_ne] at * <;>
    repeat (first | constructor | omega)

def slotWordCodec : Codec SlotWord where
  width := 8
  encode w := encodeLE w.toNat 8
  decode bs :=
    if bs.length == 8 then SlotWord.ofNat (decodeLE bs)
    else none
  encode_length w := encodeLE_length w.toNat 8
  decode_encode w := by
    simp only [encodeLE_length, beq_self_eq_true, ↓reduceIte]
    rw [decodeLE_encodeLE w.toNat 8 w.toNat_lt]
    exact SlotWord.ofNat_toNat w

end Aethel.Entities.Pool.Byte

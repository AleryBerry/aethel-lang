import Aethel.Laws.PointCollections
import Aethel.Layout.CacheLayout
import Aethel.Layout.Structured

namespace Aethel.CollectionBytes

open Aethel.PointCollections Aethel.PointLaws

/-! ## Eight-byte little-endian cell codec

Every logical collection cell occupies one fixed eight-byte slot. The slot
stores the low eight bytes of the natural value, least significant byte first;
bytes above bit 63 are discarded by the encoding (and absent for every
supported width, which is at most 32 bits). -/

/-- Encode a natural value as eight little-endian bytes. -/
def encodeCollectionCell (value : Nat) : Array UInt8 :=
  Array.ofFn fun i : Fin 8 => UInt8.ofNat ((value / 256 ^ i.val) % 256)

/-- The `k`-th byte of a cell array, as a natural, defaulting to zero outside
the array. -/
def collectionCellByte (bytes : Array UInt8) (k : Nat) : Nat :=
  (bytes[k]?.getD 0).toNat

/-- Decode eight little-endian bytes (`collectionCellByte bytes 0` is the least
significant byte) into a natural value. -/
def decodeCollectionCell (bytes : Array UInt8) : Nat :=
  collectionCellByte bytes 0 + 256 * collectionCellByte bytes 1 +
  256 ^ 2 * collectionCellByte bytes 2 + 256 ^ 3 * collectionCellByte bytes 3 +
  256 ^ 4 * collectionCellByte bytes 4 + 256 ^ 5 * collectionCellByte bytes 5 +
  256 ^ 6 * collectionCellByte bytes 6 + 256 ^ 7 * collectionCellByte bytes 7

theorem encodeCollectionCell_size (value : Nat) :
    (encodeCollectionCell value).size = 8 := by
  simp [encodeCollectionCell]

theorem collectionCellByte_encodeCollectionCell (value k : Nat) (hk : k < 8) :
    collectionCellByte (encodeCollectionCell value) k = (value / 256 ^ k) % 256 := by
  simp [collectionCellByte, encodeCollectionCell, hk]

theorem encodeCollectionCell_getD (value k : Nat) (hk : k < 8) :
    (encodeCollectionCell value)[k]?.getD 0 =
      UInt8.ofNat ((value / 256 ^ k) % 256) := by
  simp [encodeCollectionCell, hk]

/-- Decoding an encoded cell returns the value for every 64-bit value. -/
theorem decodeCollectionCell_encodeCollectionCell (value : Nat) (hv : value < 2 ^ 64) :
    decodeCollectionCell (encodeCollectionCell value) = value := by
  simp only [decodeCollectionCell,
    collectionCellByte_encodeCollectionCell _ _ (by decide : 0 < 8),
    collectionCellByte_encodeCollectionCell _ _ (by decide : 1 < 8),
    collectionCellByte_encodeCollectionCell _ _ (by decide : 2 < 8),
    collectionCellByte_encodeCollectionCell _ _ (by decide : 3 < 8),
    collectionCellByte_encodeCollectionCell _ _ (by decide : 4 < 8),
    collectionCellByte_encodeCollectionCell _ _ (by decide : 5 < 8),
    collectionCellByte_encodeCollectionCell _ _ (by decide : 6 < 8),
    collectionCellByte_encodeCollectionCell _ _ (by decide : 7 < 8)]
  omega

/-- Values fitting in 32 bits have zero bytes in positions 4 through 7. -/
theorem encodeCollectionCell_high_bytes_zero {value : Nat} (hv : value < 2 ^ 32)
    {k : Nat} (hk4 : 4 ≤ k) (hk8 : k < 8) :
    (encodeCollectionCell value)[k]?.getD 0 = 0 := by
  rw [encodeCollectionCell_getD value k hk8]
  have hge : (256 : Nat) ^ 4 ≤ 256 ^ k := Nat.pow_le_pow_right (by decide) hk4
  have hlt : value < 256 ^ k := by omega
  rw [Nat.div_eq_of_lt hlt]
  rfl

/-- A value fitting its declared width (at most 32 bits in this profile) is
zero-extended into its slot: the upper four bytes are zero. -/
theorem encodeCollectionCell_high_bytes_zero_of_fitsWidth {width value : Nat}
    (hwidth : width ≤ 32) (hfit : fitsWidth width value) {k : Nat}
    (hk4 : 4 ≤ k) (hk8 : k < 8) :
    (encodeCollectionCell value)[k]?.getD 0 = 0 := by
  apply encodeCollectionCell_high_bytes_zero _ hk4 hk8
  calc
    value < 2 ^ width := hfit
    _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hwidth

/-! ## Codec tests -/

example : encodeCollectionCell 0 = #[0, 0, 0, 0, 0, 0, 0, 0] := by rfl

example : encodeCollectionCell 1 = #[1, 0, 0, 0, 0, 0, 0, 0] := by rfl

example : encodeCollectionCell 255 = #[255, 0, 0, 0, 0, 0, 0, 0] := by rfl

example : encodeCollectionCell 256 = #[0, 1, 0, 0, 0, 0, 0, 0] := by rfl

example : encodeCollectionCell (2 ^ 32 - 1) = #[255, 255, 255, 255, 0, 0, 0, 0] := by
  decide

example : encodeCollectionCell (2 ^ 64 - 1) =
    #[255, 255, 255, 255, 255, 255, 255, 255] := by decide

example (v : Nat) : (encodeCollectionCell v).size = 8 := encodeCollectionCell_size v

example (v : Nat) (hv : v < 2 ^ 64) :
    decodeCollectionCell (encodeCollectionCell v) = v :=
  decodeCollectionCell_encodeCollectionCell v hv

example : decodeCollectionCell #[0x78, 0x56, 0x34, 0x12, 0, 0, 0, 0] = 0x12345678 := by
  decide

example : decodeCollectionCell #[0, 1, 0, 0, 0, 0, 0, 0] = 256 := by decide

/-! ## Allocation descriptors and the representation relation -/

/-- Static physical allocation descriptor for one logical array identifier.
`base` is the byte offset of the region inside its owner's allocation and
`limit` bounds the whole region in the machine address model. -/
structure CollectionArrayAlloc where
  arrId : Nat
  owner : Core.OwnerId
  width : Nat
  capacity : Nat
  base : Nat
  limit : Nat
  deriving Repr, DecidableEq

/-- Byte size of the owned region: eight bytes per capacity cell. -/
def CollectionArrayAlloc.regionSize (a : CollectionArrayAlloc) : Nat :=
  a.capacity * 8

/-- Exclusive end offset of the owned region. -/
def CollectionArrayAlloc.regionEnd (a : CollectionArrayAlloc) : Nat :=
  a.base + a.regionSize

/-- Offset of cell `i` inside its owner's allocation. -/
def CollectionArrayAlloc.cellBase (a : CollectionArrayAlloc) (i : Nat) : Nat :=
  a.base + i * 8

/-- The whole region fits below the machine address limit. -/
def CollectionArrayAlloc.fitsLimit (a : CollectionArrayAlloc) : Prop :=
  a.regionEnd ≤ a.limit

/-- Two regions (in possibly different owner allocations) are disjoint. -/
def CollectionArrayAlloc.RegionsDisjoint (a b : CollectionArrayAlloc) : Prop :=
  a.regionEnd ≤ b.base ∨ b.regionEnd ≤ a.base

/-- Allocations do not overlap: distinct owners have separate byte lists, and
allocations sharing an owner have disjoint offset regions. -/
def CollectionArrayAlloc.NonOverlapping (a b : CollectionArrayAlloc) : Prop :=
  a.owner ≠ b.owner ∨ a.RegionsDisjoint b

/-- Eight-byte alignment of the region base. Every cell slot is eight-byte
aligned exactly when the base is. -/
def CollectionArrayAlloc.Aligned (a : CollectionArrayAlloc) : Prop :=
  a.base % 8 = 0

theorem cellBase_mod_eight {a : CollectionArrayAlloc} (h : a.Aligned) (i : Nat) :
    a.cellBase i % 8 = 0 := by
  have hb : a.base % 8 = 0 := h
  simp only [CollectionArrayAlloc.cellBase]
  omega

theorem cellByte_mod_eight {a : CollectionArrayAlloc} (h : a.Aligned)
    {i k : Nat} (hk : k < 8) :
    (a.cellBase i + k) % 8 = k := by
  have hb : a.base % 8 = 0 := h
  simp only [CollectionArrayAlloc.cellBase]
  omega


theorem cellByteOffset_lt_regionEnd (a : CollectionArrayAlloc) {i k : Nat}
    (hi : i < a.capacity) (hk : k < 8) :
    a.cellBase i + k < a.regionEnd := by
  simp only [CollectionArrayAlloc.cellBase, CollectionArrayAlloc.regionEnd,
    CollectionArrayAlloc.regionSize]
  omega

theorem cellBase_add_eight_le_regionEnd (a : CollectionArrayAlloc) {i : Nat}
    (hi : i < a.capacity) :
    a.cellBase i + 8 ≤ a.regionEnd := by
  simp only [CollectionArrayAlloc.cellBase, CollectionArrayAlloc.regionEnd,
    CollectionArrayAlloc.regionSize]
  omega

theorem cellBase_aligned_lt_limit {a : CollectionArrayAlloc} (h : a.Aligned)
    (hfit : a.fitsLimit) {i : Nat} (hi : i < a.capacity) :
    a.cellBase i < a.limit ∧ a.cellBase i % 8 = 0 := by
  refine ⟨?_, cellBase_mod_eight h i⟩
  have hfit' : a.regionEnd ≤ a.limit := hfit
  have h1 := cellByteOffset_lt_regionEnd a hi (k := 0) (by decide)
  simp only [Nat.add_zero] at h1
  omega

theorem cellByteOffset_lt_limit (a : CollectionArrayAlloc)
    (hfit : a.regionEnd ≤ a.limit) {i k : Nat}
    (hi : i < a.capacity) (hk : k < 8) :
    a.cellBase i + k < a.limit := by
  have h := cellByteOffset_lt_regionEnd a hi hk
  omega

theorem cellBase_injOn (a : CollectionArrayAlloc) {i j : Nat}
    (h : a.cellBase i = a.cellBase j) : i = j := by
  simp only [CollectionArrayAlloc.cellBase] at h
  omega

/-- Distinct cell bytes have distinct offsets. -/
theorem cellByteOffset_inj (a : CollectionArrayAlloc) {i j k l : Nat}
    (hk : k < 8) (hl : l < 8)
    (h : a.cellBase i + k = a.cellBase j + l) : i = j ∧ k = l := by
  simp only [CollectionArrayAlloc.cellBase] at h
  constructor <;> omega

/-- Flattened eight-byte encoding of `capacity` cells; cells at or beyond
`arr.len` are zero. -/
def encodeCollectionArray (arr : ArrVal) (capacity : Nat) : Array UInt8 :=
  Array.ofFn fun j : Fin (capacity * 8) =>
    (encodeCollectionCell
      (if j.val / 8 < arr.len then arr.data (j.val / 8) else 0))[j.val % 8]?.getD 0

theorem encodeCollectionArray_size (arr : ArrVal) (capacity : Nat) :
    (encodeCollectionArray arr capacity).size = capacity * 8 := by
  simp [encodeCollectionArray]

theorem encodeCollectionArray_getD (arr : ArrVal) {capacity i k : Nat}
    (hi : i < capacity) (hk : k < 8) :
    (encodeCollectionArray arr capacity)[i * 8 + k]?.getD 0 =
      (encodeCollectionCell (if i < arr.len then arr.data i else 0))[k]?.getD 0 := by
  have hlt : i * 8 + k < capacity * 8 := by omega
  have hdiv : (i * 8 + k) / 8 = i := by omega
  have hmod : (i * 8 + k) % 8 = k := by omega
  simp [encodeCollectionArray, hlt, hdiv, hmod]

/-- Bytes of a fresh allocation: `base` zero bytes of prefix followed by the
flattened cell encoding. -/
def allocBytes (a : CollectionArrayAlloc) (arr : ArrVal) : List UInt8 :=
  List.replicate a.base 0 ++ (encodeCollectionArray arr a.capacity).toList

theorem allocBytes_length (a : CollectionArrayAlloc) (arr : ArrVal) :
    (allocBytes a arr).length = a.regionEnd := by
  simp [allocBytes, CollectionArrayAlloc.regionEnd, CollectionArrayAlloc.regionSize,
    encodeCollectionArray_size]

theorem allocBytes_getElem?_cell (a : CollectionArrayAlloc) (arr : ArrVal)
    {i k : Nat} (hi : i < a.capacity) (hk : k < 8) :
    (allocBytes a arr)[a.cellBase i + k]? =
      some ((encodeCollectionCell (if i < arr.len then arr.data i else 0))[k]?.getD 0) := by
  have hlt : i * 8 + k < a.capacity * 8 := by omega
  have hdiv : (i * 8 + k) / 8 = i := by omega
  have hmod : (i * 8 + k) % 8 = k := by omega
  have hlt' : i * 8 + k < (encodeCollectionArray arr a.capacity).size := by
    rw [encodeCollectionArray_size]
    exact hlt
  have hsome : (encodeCollectionArray arr a.capacity)[i * 8 + k]? =
      some ((encodeCollectionCell (if i < arr.len then arr.data i else 0))[k]?.getD 0) := by
    rw [Array.getElem?_eq_some_iff]
    exact ⟨hlt', by simp [encodeCollectionArray, hdiv, hmod]⟩
  have hidx : a.cellBase i + k - a.base = i * 8 + k := by
    simp [CollectionArrayAlloc.cellBase]
    omega
  simp only [allocBytes]
  rw [List.getElem?_append_right (by
    simp only [List.length_replicate, CollectionArrayAlloc.cellBase]
    omega)]
  simp only [List.length_replicate, Array.getElem?_toList]
  rw [hidx]
  exact hsome

/-- The representation relation: state `s` owns exactly the region
`[a.base, a.regionEnd)` of owner `a.owner`, logical cells below `arr.len`
hold the eight-byte encoding of `arr.data`, capacity cells at or beyond
`arr.len` are zero, every logical value fits the declared width, and the
width is in the supported range (at most 32 bits). -/
structure CollectionArrayRep (a : CollectionArrayAlloc) (arr : ArrVal)
    (s : Core.State) : Prop where
  owned : s.resources.extent a.owner = some a.regionEnd
  len_le_capacity : arr.len ≤ a.capacity
  width_le : a.width ≤ 32
  fits : arr.Fits a.width
  cell : ∀ i, i < arr.len → ∀ k, k < 8 →
    s.byte ⟨a.owner, a.cellBase i + k⟩ =
      some ((encodeCollectionCell (arr.data i))[k]?.getD 0)
  padding : ∀ i, arr.len ≤ i → i < a.capacity → ∀ k, k < 8 →
    s.byte ⟨a.owner, a.cellBase i + k⟩ = some 0

theorem CollectionArrayRep.byte_none_of_ge_regionEnd {s : Core.State}
    {a : CollectionArrayAlloc} {arr : ArrVal} (h : CollectionArrayRep a arr s)
    {offset : Nat} (hoff : a.regionEnd ≤ offset) :
    s.byte ⟨a.owner, offset⟩ = none := by
  cases hb : s.byte ⟨a.owner, offset⟩ with
  | none => rfl
  | some byte =>
    have hlive : s.resources.live ⟨a.owner, offset⟩ = true := by
      rw [Core.State.resources_live]
      simp [hb]
    simp [Core.ResourceState.live, h.owned, Nat.not_lt.mpr hoff] at hlive

theorem CollectionArrayRep.byte_at_regionEnd_none {s : Core.State}
    {a : CollectionArrayAlloc} {arr : ArrVal} (h : CollectionArrayRep a arr s) :
    s.byte ⟨a.owner, a.regionEnd⟩ = none :=
  h.byte_none_of_ge_regionEnd (by omega)

theorem CollectionArrayRep.byte_isSome_of_lt_regionEnd {s : Core.State}
    {a : CollectionArrayAlloc} {arr : ArrVal} (h : CollectionArrayRep a arr s)
    {offset : Nat} (hoff : offset < a.regionEnd) :
    (s.byte ⟨a.owner, offset⟩).isSome = true := by
  have hlive : s.resources.live ⟨a.owner, offset⟩ = true := by
    simp [Core.ResourceState.live, h.owned, hoff]
  rwa [Core.State.resources_live] at hlive

/-- Allocating `allocBytes` establishes the representation. -/
theorem collectionArrayRep_addAllocation (a : CollectionArrayAlloc) (arr : ArrVal)
    (s : Core.State) (hlen : arr.len ≤ a.capacity) (hwidth : a.width ≤ 32)
    (hfit : arr.Fits a.width) :
    CollectionArrayRep a arr (s.addAllocation a.owner (allocBytes a arr)) := by
  have hbyte : ∀ i k, i < a.capacity → k < 8 →
      (s.addAllocation a.owner (allocBytes a arr)).byte ⟨a.owner, a.cellBase i + k⟩ =
        some ((encodeCollectionCell (if i < arr.len then arr.data i else 0))[k]?.getD 0) := by
    intro i k hi hk
    have hmem := allocBytes_getElem?_cell a arr hi hk
    dsimp [Core.State.byte, Core.State.addAllocation, Core.State.allocation]
    simp only [List.find?_cons]
    have heq : (a.owner == a.owner) = true := by simp
    rw [heq]
    dsimp only
    exact hmem
  refine ⟨?_, hlen, hwidth, hfit, ?_, ?_⟩
  · rw [Core.State.resources_extent]
    simp [Core.State.allocation, Core.State.addAllocation, allocBytes_length]
  · intro i hi k hk
    have hcap : i < a.capacity := by omega
    have h := hbyte i k hcap hk
    rwa [ite_eq_left hi] at h
  · intro i hge hi k hk
    have h := hbyte i k hi hk
    rw [ite_eq_right (by omega : ¬ i < arr.len)] at h
    rw [h]
    congr 1
    rw [encodeCollectionCell_getD 0 k hk]
    simp

theorem CollectionArrayRep.of_alloc_step {s s' : Core.State}
    {a : CollectionArrayAlloc} {arr : ArrVal}
    (hstep : Core.Step s (.alloc a.owner (allocBytes a arr)) s')
    (hlen : arr.len ≤ a.capacity) (hwidth : a.width ≤ 32)
    (hfit : arr.Fits a.width) :
    CollectionArrayRep a arr s' := by
  cases hstep
  exact collectionArrayRep_addAllocation a arr s hlen hwidth hfit

/-! ## Allocation extent tests -/

example (a : CollectionArrayAlloc) (i k : Nat) (hi : i < a.capacity) (hk : k < 8) :
    a.cellBase i + k < a.regionEnd :=
  cellByteOffset_lt_regionEnd a hi hk

example (a : CollectionArrayAlloc) (i : Nat) (hi : i < a.capacity) :
    a.cellBase i + 8 ≤ a.regionEnd :=
  cellBase_add_eight_le_regionEnd a hi

example (arr : ArrVal) (capacity : Nat) :
    (encodeCollectionArray arr capacity).size = capacity * 8 :=
  encodeCollectionArray_size arr capacity

example {s : Core.State} {a : CollectionArrayAlloc} {arr : ArrVal}
    (h : CollectionArrayRep a arr s) :
    s.byte ⟨a.owner, a.regionEnd⟩ = none :=
  CollectionArrayRep.byte_at_regionEnd_none h

example {s : Core.State} {a : CollectionArrayAlloc} {arr : ArrVal}
    (h : CollectionArrayRep a arr s) {offset : Nat} (hoff : a.regionEnd ≤ offset) :
    s.byte ⟨a.owner, offset⟩ = none :=
  CollectionArrayRep.byte_none_of_ge_regionEnd h hoff

example (a : CollectionArrayAlloc) {i j : Nat} (h : a.cellBase i = a.cellBase j) :
    i = j :=
  cellBase_injOn a h

example (a : CollectionArrayAlloc) (hfit : a.regionEnd ≤ a.limit) {i k : Nat}
    (hi : i < a.capacity) (hk : k < 8) :
    a.cellBase i + k < a.limit :=
  cellByteOffset_lt_limit a hfit hi hk

/-! ## Store-level cell writes and frame lemmas -/

/-- Write the first `n` bytes of `cell` at `base` in order. -/
def writeCellBytes (owner base : Nat) (cell : Array UInt8) :
    Nat → Core.State → Core.State
  | 0, s => s
  | n + 1, s =>
      writeCellBytes owner base cell n (s.store ⟨owner, base + n⟩ (cell[n]?.getD 0))

theorem writeCellBytes_byte_other {owner base : Nat} {cell : Array UInt8}
    {loc : ByteLocation} :
    ∀ {n : Nat} {s : Core.State},
      (∀ t, t < n → (⟨owner, base + t⟩ : ByteLocation) ≠ loc) →
      (writeCellBytes owner base cell n s).byte loc = s.byte loc := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hne
    show (writeCellBytes owner base cell n
      (s.store ⟨owner, base + n⟩ (cell[n]?.getD 0))).byte loc = s.byte loc
    rw [ih (fun t ht => hne t (by omega)),
      Core.State.store_byte_other s _ loc _ (hne n (by omega))]

theorem writeCellBytes_byte_lt {owner base : Nat} {cell : Array UInt8} :
    ∀ {n : Nat} {s : Core.State},
      (∀ j, j < n → ∃ b, s.byte ⟨owner, base + j⟩ = some b) →
      ∀ {k : Nat}, k < n →
      (writeCellBytes owner base cell n s).byte ⟨owner, base + k⟩ =
        some (cell[k]?.getD 0) := by
  intro n
  induction n with
  | zero => intro s _ k hk; omega
  | succ n ih =>
    intro s hlive k hk
    by_cases hkn : k = n
    · subst k
      obtain ⟨old, hold⟩ := hlive n (by omega)
      show (writeCellBytes owner base cell n
        (s.store ⟨owner, base + n⟩ (cell[n]?.getD 0))).byte ⟨owner, base + n⟩ = _
      rw [writeCellBytes_byte_other (loc := ⟨owner, base + n⟩)
        (fun t ht hEq => by
          have hoff : base + t = base + n := congrArg ByteLocation.offset hEq
          omega),
        Core.State.store_byte_written s ⟨owner, base + n⟩ old _ hold]
    · have hk' : k < n := by omega
      show (writeCellBytes owner base cell n
        (s.store ⟨owner, base + n⟩ (cell[n]?.getD 0))).byte ⟨owner, base + k⟩ = _
      apply ih _ hk'
      intro j hj
      obtain ⟨b, hb⟩ := hlive j (by omega)
      refine ⟨b, ?_⟩
      rw [Core.State.store_byte_other s _ _ _
        (fun hEq => by
          have hoff : base + n = base + j := congrArg ByteLocation.offset hEq
          omega)]
      exact hb

theorem writeCellBytes_resources {owner base : Nat} {cell : Array UInt8} :
    ∀ {n : Nat} {s : Core.State},
      (writeCellBytes owner base cell n s).resources = s.resources := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    show (writeCellBytes owner base cell n
      (s.store ⟨owner, base + n⟩ (cell[n]?.getD 0))).resources = s.resources
    rw [ih]
    simp

theorem writeCellBytes_handles {owner base : Nat} {cell : Array UInt8} :
    ∀ {n : Nat} {s : Core.State},
      (writeCellBytes owner base cell n s).handles = s.handles := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    show (writeCellBytes owner base cell n
      (s.store ⟨owner, base + n⟩ (cell[n]?.getD 0))).handles = s.handles
    rw [ih]
    rfl

theorem writeCellBytes_views {owner base : Nat} {cell : Array UInt8} :
    ∀ {n : Nat} {s : Core.State},
      (writeCellBytes owner base cell n s).views = s.views := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    show (writeCellBytes owner base cell n
      (s.store ⟨owner, base + n⟩ (cell[n]?.getD 0))).views = s.views
    rw [ih]
    rfl

/-- Store one full eight-byte cell. -/
def writeCell (s : Core.State) (a : CollectionArrayAlloc) (i value : Nat) :
    Core.State :=
  writeCellBytes a.owner (a.cellBase i) (encodeCollectionCell value) 8 s

theorem CollectionArrayRep.writeCell {s : Core.State} {a : CollectionArrayAlloc}
    {arr : ArrVal} (h : CollectionArrayRep a arr s) {i : Nat} (hi : i < arr.len)
    {value : Nat} (hv : fitsWidth a.width value) :
    CollectionArrayRep a (arr.write i value) (Aethel.CollectionBytes.writeCell s a i value) := by
  have hlenw : (arr.write i value).len = arr.len := rfl
  have hcap : arr.len ≤ a.capacity := h.len_le_capacity
  have hdata : ∀ j, (arr.write i value).data j = if j = i then value else arr.data j := by
    intro j
    simp [ArrVal.write]
  have hbyte : ∀ j k, j ≠ i → k < 8 →
      (Aethel.CollectionBytes.writeCell s a i value).byte ⟨a.owner, a.cellBase j + k⟩ =
        s.byte ⟨a.owner, a.cellBase j + k⟩ := by
    intro j k hji hk
    apply writeCellBytes_byte_other
    intro t ht hEq
    have hoff : a.cellBase i + t = a.cellBase j + k :=
      congrArg ByteLocation.offset hEq
    have hinj := (cellByteOffset_inj a ht hk hoff).1
    exact hji hinj.symm
  refine ⟨?_, h.len_le_capacity, h.width_le,
    ArrVal.write_fits arr a.width i value h.fits hv, ?_, ?_⟩
  · show (writeCellBytes a.owner (a.cellBase i) (encodeCollectionCell value) 8
      s).resources.extent a.owner = _
    rw [writeCellBytes_resources]
    exact h.owned
  · intro j hj k hk
    by_cases hji : j = i
    · rw [hji]
      have hlive : ∀ t, t < 8 → ∃ b,
          s.byte ⟨a.owner, a.cellBase i + t⟩ = some b :=
        fun t ht => ⟨_, h.cell i hi t ht⟩
      have hlt := writeCellBytes_byte_lt (owner := a.owner)
        (base := a.cellBase i) (cell := encodeCollectionCell value) hlive hk
      rw [hdata i]
      simp only [↓reduceIte]
      exact hlt
    · rw [hbyte j k hji hk, hdata j]
      simp only [ite_eq_right hji]
      exact h.cell j hj k hk
  · intro j hj hjcap k hk
    have hji : j ≠ i := by omega
    rw [hbyte j k hji hk]
    exact h.padding j hj hjcap k hk

theorem CollectionArrayRep.writeCell_frame_other {s : Core.State}
    {a b : CollectionArrayAlloc} {arrB : ArrVal}
    (hdis : a.NonOverlapping b) (h : CollectionArrayRep b arrB s)
    {i : Nat} (hi : i < a.capacity) (value : Nat) :
    CollectionArrayRep b arrB (Aethel.CollectionBytes.writeCell s a i value) := by
  have hcapB : arrB.len ≤ b.capacity := h.len_le_capacity
  have hbyte : ∀ j k, j < b.capacity → k < 8 →
      (Aethel.CollectionBytes.writeCell s a i value).byte ⟨b.owner, b.cellBase j + k⟩ =
        s.byte ⟨b.owner, b.cellBase j + k⟩ := by
    intro j k hjcap hk
    apply writeCellBytes_byte_other
    intro t ht hEq
    have hoff : a.cellBase i + t = b.cellBase j + k :=
      congrArg ByteLocation.offset hEq
    have hown : a.owner = b.owner := congrArg ByteLocation.allocation hEq
    have h1 := cellByteOffset_lt_regionEnd a hi ht
    have h2 := cellByteOffset_lt_regionEnd b hjcap hk
    have h3 : a.base ≤ a.cellBase i + t := by
      simp only [CollectionArrayAlloc.cellBase]; omega
    have h4 : b.base ≤ b.cellBase j + k := by
      simp only [CollectionArrayAlloc.cellBase]; omega
    rcases hdis with hne | hd
    · exact hne hown
    · rcases hd with hd | hd <;> omega
  refine ⟨?_, h.len_le_capacity, h.width_le, h.fits, ?_, ?_⟩
  · show (writeCellBytes a.owner (a.cellBase i) (encodeCollectionCell value) 8
      s).resources.extent b.owner = _
    rw [writeCellBytes_resources]
    exact h.owned
  · intro j hj k hk
    rw [hbyte j k (by omega) hk]
    exact h.cell j hj k hk
  · intro j hj hjcap k hk
    rw [hbyte j k hjcap hk]
    exact h.padding j hj hjcap k hk

/-- Bytes of the cell at `offset`, read from a state. -/
def cellBytesAt (s : Core.State) (owner offset : Nat) : Array UInt8 :=
  Array.ofFn fun k : Fin 8 => (s.byte ⟨owner, offset + k.val⟩).getD 0

/-- Decode the cell at index `i` from a state. -/
def decodeCellAt (s : Core.State) (a : CollectionArrayAlloc) (i : Nat) : Nat :=
  decodeCollectionCell (cellBytesAt s a.owner (a.cellBase i))

theorem collectionCellByte_cellBytesAt {s : Core.State} {owner offset k : Nat}
    (hk : k < 8) :
    collectionCellByte (cellBytesAt s owner offset) k =
      ((s.byte ⟨owner, offset + k⟩).getD 0).toNat := by
  simp [collectionCellByte, cellBytesAt, hk]

theorem decodeCollectionCell_congr {b₁ b₂ : Array UInt8}
    (h : ∀ k, k < 8 → collectionCellByte b₁ k = collectionCellByte b₂ k) :
    decodeCollectionCell b₁ = decodeCollectionCell b₂ := by
  simp only [decodeCollectionCell, h 0 (by decide), h 1 (by decide),
    h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]

theorem CollectionArrayRep.decodeCellAt_eq {s : Core.State}
    {a : CollectionArrayAlloc} {arr : ArrVal} (h : CollectionArrayRep a arr s)
    {i : Nat} (hi : i < arr.len) :
    decodeCellAt s a i = arr.data i := by
  have hfit32 : arr.data i < 2 ^ 64 := by
    have h1 : arr.data i < 2 ^ a.width := h.fits i hi
    have h2 : 2 ^ a.width ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) h.width_le
    have h3 : (2 : Nat) ^ 32 < 2 ^ 64 := by decide
    omega
  unfold decodeCellAt
  rw [decodeCollectionCell_congr (b₂ := encodeCollectionCell (arr.data i))]
  · exact decodeCollectionCell_encodeCollectionCell _ hfit32
  · intro k hk
    rw [collectionCellByte_cellBytesAt hk, h.cell i hi k hk]
    simp [collectionCellByte]

/-- Representation for an extensionally equal logical array. -/
theorem CollectionArrayRep.congr {a : CollectionArrayAlloc} {arr₁ arr₂ : ArrVal}
    {s : Core.State} (h : CollectionArrayRep a arr₁ s)
    (hlen : arr₂.len = arr₁.len)
    (hdata : ∀ i, i < arr₁.len → arr₂.data i = arr₁.data i) :
    CollectionArrayRep a arr₂ s := by
  have hcap : arr₁.len ≤ a.capacity := h.len_le_capacity
  refine ⟨h.owned, by omega, h.width_le, ?_, ?_, ?_⟩
  · intro i hi
    rw [hdata i (by omega)]
    exact h.fits i (by omega)
  · intro i hi k hk
    rw [hdata i (by omega)]
    exact h.cell i (by omega) k hk
  · intro i hge hi k hk
    exact h.padding i (by omega) hi k hk

theorem CollectionArrayRep.swapCells {s : Core.State} {a : CollectionArrayAlloc}
    {arr : ArrVal} (h : CollectionArrayRep a arr s) {i j : Nat}
    (hi : i < arr.len) (hj : j < arr.len) :
    CollectionArrayRep a (arr.swap i j)
      (Aethel.CollectionBytes.writeCell (Aethel.CollectionBytes.writeCell s a i (arr.data j)) a j (arr.data i)) := by
  have h1 := h.writeCell hi (h.fits j hj)
  have h2 := h1.writeCell (i := j) hj (h.fits i hi)
  apply h2.congr
  · rfl
  · intro k _
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp_all [ArrVal.swap, ArrVal.write]

/-- Logical array obtained by writing `vals` over `arr0` at positions
`start .. start + n - 1`. -/
def writtenArr (arr0 : ArrVal) (vals : Nat → Nat) (start : Nat) : Nat → ArrVal
  | 0 => arr0
  | n + 1 => writtenArr (arr0.write start (vals start)) vals (start + 1) n

/-- Write cells `start .. start + n - 1` of `a` from `vals`, in order. -/
def writeCellsFrom (a : CollectionArrayAlloc) (vals : Nat → Nat)
    (s : Core.State) (start : Nat) : Nat → Core.State
  | 0 => s
  | n + 1 => writeCellsFrom a vals (writeCell s a start (vals start)) (start + 1) n

theorem writtenArr_len (arr0 : ArrVal) (vals : Nat → Nat) (start : Nat) :
    ∀ n, (writtenArr arr0 vals start n).len = arr0.len := by
  intro n
  induction n generalizing start arr0 with
  | zero => rfl
  | succ n ih =>
    show (writtenArr (arr0.write start (vals start)) vals (start + 1) n).len =
      arr0.len
    exact ih _ _

theorem writtenArr_data (arr0 : ArrVal) (vals : Nat → Nat) (start : Nat) :
    ∀ (n k : Nat), (writtenArr arr0 vals start n).data k =
      if start ≤ k ∧ k < start + n then vals k else arr0.data k := by
  intro n
  induction n generalizing start arr0 with
  | zero =>
    intro k
    by_cases hk : start ≤ k ∧ k < start + 0
    · exfalso; omega
    · rw [ite_eq_right hk]
      rfl
  | succ n ih =>
    intro k
    show (writtenArr (arr0.write start (vals start)) vals (start + 1) n).data k = _
    rw [ih]
    by_cases hk1 : start + 1 ≤ k ∧ k < start + 1 + n
    · rw [ite_eq_left hk1, ite_eq_left (show start ≤ k ∧ k < start + (n + 1) by omega)]
    · rw [ite_eq_right hk1]
      by_cases hks : k = start
      · subst k
        rw [ite_eq_left (show start ≤ start ∧ start < start + (n + 1) by omega)]
        simp [ArrVal.write]
      · have hw : (arr0.write start (vals start)).data k = arr0.data k := by
          simp [ArrVal.write, hks]
        rw [hw, ite_eq_right (show ¬ (start ≤ k ∧ k < start + (n + 1)) by omega)]

theorem writeCellsFrom_rep {a : CollectionArrayAlloc} {vals : Nat → Nat} :
    ∀ {n start : Nat} {s : Core.State} {arr0 : ArrVal},
      CollectionArrayRep a arr0 s → start + n ≤ arr0.len →
      (∀ i, start ≤ i → i < start + n → fitsWidth a.width (vals i)) →
      CollectionArrayRep a (writtenArr arr0 vals start n)
        (writeCellsFrom a vals s start n) := by
  intro n
  induction n with
  | zero => intro start s arr0 h _ _; exact h
  | succ n ih =>
    intro start s arr0 h hlen hfit
    show CollectionArrayRep a
      (writtenArr (arr0.write start (vals start)) vals (start + 1) n) _
    apply ih _ _ _
    · exact h.writeCell (by omega) (hfit start (by omega) (by omega))
    · have hlen' : (arr0.write start (vals start)).len = arr0.len := rfl
      omega
    · intro i hi1 hi2
      exact hfit i (by omega) (by omega)

theorem writeCellsFrom_frame_other {dst src : CollectionArrayAlloc}
    {vals : Nat → Nat} (hdis : dst.NonOverlapping src) :
    ∀ {n start : Nat} {s : Core.State} {arrS : ArrVal},
      CollectionArrayRep src arrS s → start + n ≤ dst.capacity →
      CollectionArrayRep src arrS (writeCellsFrom dst vals s start n) := by
  intro n
  induction n with
  | zero => intro start s arrS h _; exact h
  | succ n ih =>
    intro start s arrS h hcap
    exact ih (h.writeCell_frame_other hdis (by omega) _) (by omega)

theorem copyCells_rep {s : Core.State} {da sa : CollectionArrayAlloc}
    {darr sarr : ArrVal}
    (hsrc : CollectionArrayRep sa sarr s) (hdst : CollectionArrayRep da darr s)
    (hlen : darr.len = sarr.len) (hdis : da.NonOverlapping sa)
    (hfit : ∀ i, i < sarr.len → fitsWidth da.width (sarr.data i))
    (hcap : sarr.len ≤ da.capacity) :
    CollectionArrayRep da sarr (writeCellsFrom da sarr.data s 0 sarr.len) ∧
      CollectionArrayRep sa sarr (writeCellsFrom da sarr.data s 0 sarr.len) := by
  refine ⟨?_, ?_⟩
  · have hw := writeCellsFrom_rep (a := da) (vals := sarr.data) (n := sarr.len)
      (start := 0) (arr0 := darr) hdst (by omega) (fun i _ hi => hfit i (by omega))
    have hwlen : (writtenArr darr sarr.data 0 sarr.len).len = darr.len :=
      writtenArr_len darr sarr.data 0 sarr.len
    apply hw.congr
    · rw [writtenArr_len]; exact hlen.symm
    · intro i hi
      rw [writtenArr_data, ite_eq_left (show 0 ≤ i ∧ i < 0 + sarr.len by omega)]
  · exact writeCellsFrom_frame_other hdis hsrc (by omega)

/-- Zero-extend a logical array to `capacity` cells. -/
def zeroExtend (arr : ArrVal) (capacity : Nat) : ArrVal :=
  { len := capacity, data := fun k => if k < arr.len then arr.data k else 0 }

theorem CollectionArrayRep.zeroExtend {s : Core.State} {a : CollectionArrayAlloc}
    {arr : ArrVal} (h : CollectionArrayRep a arr s) :
    CollectionArrayRep a (zeroExtend arr a.capacity) s := by
  refine ⟨h.owned, by simp [Aethel.CollectionBytes.zeroExtend], h.width_le, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hik : i < arr.len
    · simpa [Aethel.CollectionBytes.zeroExtend, hik] using h.fits i hik
    · simp only [Aethel.CollectionBytes.zeroExtend, ite_eq_right hik]
      exact Nat.pow_pos (by decide)
  · intro i hi k hk
    by_cases hik : i < arr.len
    · simpa [Aethel.CollectionBytes.zeroExtend, hik] using h.cell i hik k hk
    · have hpad := h.padding i (by omega) hi k hk
      rw [hpad]
      simp [Aethel.CollectionBytes.zeroExtend, hik, encodeCollectionCell_getD, hk]
  · intro i hge hlt k hk
    exfalso
    have hlenz : (Aethel.CollectionBytes.zeroExtend arr a.capacity).len = a.capacity := rfl
    omega

/-- Initialize a whole region: write `vals` below `n` and zeros elsewhere. -/
theorem CollectionArrayRep.initCells {s : Core.State} {a : CollectionArrayAlloc}
    {arr0 : ArrVal} {vals : Nat → Nat} {n : Nat}
    (h : CollectionArrayRep a arr0 s) (hn : n ≤ a.capacity)
    (hfit : ∀ i, i < n → fitsWidth a.width (vals i)) :
    CollectionArrayRep a
      { len := n, data := fun k => if k < n then vals k else 0 }
      (writeCellsFrom a (fun i => if i < n then vals i else 0) s 0 a.capacity) := by
  have hz := h.zeroExtend
  have hw := writeCellsFrom_rep (a := a) (n := a.capacity) (start := 0)
    (vals := fun i => if i < n then vals i else 0) (arr0 := Aethel.CollectionBytes.zeroExtend arr0 a.capacity)
    hz (by simp [Aethel.CollectionBytes.zeroExtend])
    (fun i _ _ => by
      by_cases hin : i < n
      · simp only [ite_eq_left hin]; exact hfit i hin
      · simp only [ite_eq_right hin]; exact Nat.pow_pos (by decide))
  have hdata : ∀ i, i < a.capacity →
      (writtenArr (Aethel.CollectionBytes.zeroExtend arr0 a.capacity)
        (fun i => if i < n then vals i else 0) 0 a.capacity).data i =
        if i < n then vals i else 0 := by
    intro i hi
    rw [writtenArr_data, ite_eq_left (show 0 ≤ i ∧ i < 0 + a.capacity by omega)]
  have hltarget : ({ len := n, data := fun k => if k < n then vals k else 0 } :
      ArrVal).len = n := rfl
  refine ⟨hw.owned, hn, hw.width_le, ?_, ?_, ?_⟩
  · intro i hi
    have hin : i < n := hi
    have hi' : i < a.capacity := by omega
    have hfi := hw.fits i (by rw [writtenArr_len]; exact hi')
    rw [hdata i hi', ite_eq_left hin] at hfi
    show fitsWidth a.width (if i < n then vals i else 0)
    rwa [ite_eq_left hin]
  · intro i hi k hk
    have hin : i < n := hi
    have hi' : i < a.capacity := by omega
    have hci := hw.cell i (by rw [writtenArr_len]; exact hi') k hk
    rw [hdata i hi', ite_eq_left hin] at hci
    show _ = some ((encodeCollectionCell (if i < n then vals i else 0))[k]?.getD 0)
    rwa [ite_eq_left hin]
  · intro i hge hi k hk
    have hci := hw.cell i (by rw [writtenArr_len]; exact hi) k hk
    rw [hdata i hi, ite_eq_right (by omega : ¬ i < n)] at hci
    rw [hci]
    simp [encodeCollectionCell_getD, hk]

theorem CollectionArrayRep.initCells_frame_other {s : Core.State}
    {dst src : CollectionArrayAlloc} {vals : Nat → Nat} {n : Nat}
    (hdis : dst.NonOverlapping src) {arrS : ArrVal}
    (h : CollectionArrayRep src arrS s) :
    CollectionArrayRep src arrS
      (writeCellsFrom dst (fun i => if i < n then vals i else 0) s 0 dst.capacity) :=
  writeCellsFrom_frame_other hdis h (by omega)

/-! ## Operation simulation tests -/

example {s : Core.State} {a : CollectionArrayAlloc} {arr : ArrVal}
    (h : CollectionArrayRep a arr s) {i : Nat} (hi : i < arr.len)
    {value : Nat} (hv : fitsWidth a.width value) :
    CollectionArrayRep a (arr.write i value) (Aethel.CollectionBytes.writeCell s a i value) :=
  h.writeCell hi hv

example {s : Core.State} {a : CollectionArrayAlloc} {arr : ArrVal}
    (h : CollectionArrayRep a arr s) {i : Nat} (hi : i < arr.len) :
    decodeCellAt s a i = arr.data i :=
  h.decodeCellAt_eq hi

example {s : Core.State} {a : CollectionArrayAlloc} {arr : ArrVal}
    (h : CollectionArrayRep a arr s) {i j : Nat}
    (hi : i < arr.len) (hj : j < arr.len) :
    CollectionArrayRep a (arr.swap i j)
      (Aethel.CollectionBytes.writeCell (Aethel.CollectionBytes.writeCell s a i (arr.data j)) a j (arr.data i)) :=
  h.swapCells hi hj

example {s : Core.State} {da sa : CollectionArrayAlloc} {darr sarr : ArrVal}
    (hsrc : CollectionArrayRep sa sarr s) (hdst : CollectionArrayRep da darr s)
    (hlen : darr.len = sarr.len) (hdis : da.NonOverlapping sa)
    (hfit : ∀ i, i < sarr.len → fitsWidth da.width (sarr.data i))
    (hcap : sarr.len ≤ da.capacity) :
    CollectionArrayRep da sarr (writeCellsFrom da sarr.data s 0 sarr.len) ∧
      CollectionArrayRep sa sarr (writeCellsFrom da sarr.data s 0 sarr.len) :=
  copyCells_rep hsrc hdst hlen hdis hfit hcap

/-! ## Byte-machine traces for cells -/

theorem handle_congr {s s' : Core.State} (hh : s'.handles = s.handles)
    (id : Core.HandleId) : s'.handle id = s.handle id := by
  simp [Core.State.handle, hh]

theorem available_congr {s s' : Core.State} (hv : s'.views = s.views)
    (loc : ByteLocation) (mode : Core.AccessMode) (through : Option Core.ViewId) :
    s'.Available loc mode through = s.Available loc mode through := by
  simp [Core.State.Available, hv]

theorem available_shared_of_exclusive {s : Core.State} {loc : ByteLocation}
    (h : s.Available loc .exclusive none) :
    s.Available loc .shared none := by
  intro v hv
  rcases h v hv with h1 | h2 | h3
  · cases h1
  · exact Or.inr (Or.inl h2)
  · exact absurd h3.1 (by decide)

theorem writeCellBytes_runs {owner base : Nat} {cell : Array UInt8}
    {hd : Nat → Core.HandleId} :
    ∀ {n : Nat} {s : Core.State}, n ≤ 8 →
      (∀ k, k < n → s.handle (hd k) =
        some ⟨⟨owner, base + k⟩, .exclusive⟩) →
      (∀ k, k < n → s.Available ⟨owner, base + k⟩ .exclusive none) →
      (∀ k, k < n → ∃ b, s.byte ⟨owner, base + k⟩ = some b) →
      ∃ s' trace, Core.Runs s trace s' ∧
        s' = writeCellBytes owner base cell n s := by
  intro n
  induction n with
  | zero => intro s _ _ _ _; exact ⟨s, [], .nil, rfl⟩
  | succ n ih =>
    intro s hn8 hhandle havail hlive
    have hk8 : n < 8 := by omega
    obtain ⟨old, hold⟩ := hlive n (by omega)
    have hstep : Core.Step s (.write (hd n) (cell[n]?.getD 0))
        (s.store ⟨owner, base + n⟩ (cell[n]?.getD 0)) :=
      .write (hhandle n (by omega)) hold (Or.inr rfl) (havail n (by omega))
    obtain ⟨s', trace, hruns, hs'⟩ := ih (s := s.store ⟨owner, base + n⟩
      (cell[n]?.getD 0)) (by omega)
      (fun k hk => hhandle k (by omega))
      (fun k hk => havail k (by omega))
      (fun k hk => by
        obtain ⟨b, hb⟩ := hlive k (by omega)
        refine ⟨b, ?_⟩
        rw [Core.State.store_byte_other s _ _ _
          (fun hEq => by
            have hoff : base + n = base + k :=
              congrArg ByteLocation.offset hEq
            omega)]
        exact hb)
    refine ⟨s', _ :: trace, .cons hstep hruns, ?_⟩
    rw [hs']
    rfl

theorem writeCell_handles (s : Core.State) (a : CollectionArrayAlloc)
    (i value : Nat) :
    (Aethel.CollectionBytes.writeCell s a i value).handles = s.handles :=
  writeCellBytes_handles

theorem writeCell_views (s : Core.State) (a : CollectionArrayAlloc)
    (i value : Nat) :
    (Aethel.CollectionBytes.writeCell s a i value).views = s.views :=
  writeCellBytes_views

theorem CollectionArrayRep.writeCell_runs {s : Core.State}
    {a : CollectionArrayAlloc} {arr : ArrVal} (h : CollectionArrayRep a arr s)
    {i : Nat} (hi : i < arr.len) {value : Nat} (hv : fitsWidth a.width value)
    {hd : Nat → Core.HandleId}
    (hhandle : ∀ k, k < 8 →
      s.handle (hd k) = some ⟨⟨a.owner, a.cellBase i + k⟩, .exclusive⟩)
    (havail : ∀ k, k < 8 →
      s.Available ⟨a.owner, a.cellBase i + k⟩ .exclusive none) :
    ∃ s' trace, Core.Runs s trace s' ∧
      s' = Aethel.CollectionBytes.writeCell s a i value ∧
      CollectionArrayRep a (arr.write i value) s' := by
  obtain ⟨s', trace, hruns, hs'⟩ := writeCellBytes_runs (owner := a.owner)
    (base := a.cellBase i) (cell := encodeCollectionCell value)
    (hd := hd) (n := 8) (s := s) (by omega) hhandle havail
    (fun k hk => ⟨_, h.cell i hi k hk⟩)
  exact ⟨s', trace, hruns, hs', hs' ▸ h.writeCell hi hv⟩

theorem readCellBytes_runs {owner base : Nat} {hd : Nat → Core.HandleId} :
    ∀ {n : Nat} {s : Core.State},
      (∀ k, k < n → s.handle (hd k) =
        some ⟨⟨owner, base + k⟩, .exclusive⟩) →
      (∀ k, k < n → s.Available ⟨owner, base + k⟩ .shared none) →
      (∀ k, k < n → ∃ b, s.byte ⟨owner, base + k⟩ = some b) →
      ∃ s' trace, Core.Runs s trace s' ∧ s'.byte = s.byte ∧
        s'.handles = s.handles ∧ s'.views = s.views ∧
        s'.resources = s.resources := by
  intro n
  induction n with
  | zero => intro s _ _ _; exact ⟨s, [], .nil, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro s hhandle havail hlive
    obtain ⟨smid, t1, hr1, hb, hh, hv, hres⟩ := ih
      (fun k hk => hhandle k (by omega))
      (fun k hk => havail k (by omega))
      (fun k hk => hlive k (by omega))
    obtain ⟨b, hb0⟩ := hlive n (by omega)
    have hbmid : smid.byte ⟨owner, base + n⟩ = some b := by
      rw [hb]; exact hb0
    have hfound : smid.handle (hd n) =
        some ⟨⟨owner, base + n⟩, .exclusive⟩ := by
      rw [handle_congr hh]
      exact hhandle n (by omega)
    have havmid : smid.Available ⟨owner, base + n⟩ .shared none := by
      rw [available_congr hv]
      exact havail n (by omega)
    have hstep : Core.Step smid (.read (hd n)) (smid.observe b) :=
      .read hfound hbmid havmid
    refine ⟨smid.observe b, t1 ++ [.read (hd n)],
      hr1.append (.cons hstep .nil), ?_, hh, hv, hres⟩
    funext loc
    exact congrFun hb loc

theorem CollectionArrayRep.of_byte_resources_eq {s s' : Core.State}
    {a : CollectionArrayAlloc} {arr : ArrVal} (h : CollectionArrayRep a arr s)
    (hbyte : ∀ loc, s'.byte loc = s.byte loc)
    (hres : s'.resources = s.resources) :
    CollectionArrayRep a arr s' := by
  refine ⟨?_, h.len_le_capacity, h.width_le, h.fits, ?_, ?_⟩
  · rw [hres]; exact h.owned
  · intro i hi k hk
    rw [hbyte]
    exact h.cell i hi k hk
  · intro i hge hi k hk
    rw [hbyte]
    exact h.padding i hge hi k hk

theorem CollectionArrayRep.readCell_runs {s : Core.State}
    {a : CollectionArrayAlloc} {arr : ArrVal} (h : CollectionArrayRep a arr s)
    {i : Nat} (hi : i < arr.len) {hd : Nat → Core.HandleId}
    (hhandle : ∀ k, k < 8 →
      s.handle (hd k) = some ⟨⟨a.owner, a.cellBase i + k⟩, .exclusive⟩)
    (havail : ∀ k, k < 8 →
      s.Available ⟨a.owner, a.cellBase i + k⟩ .exclusive none) :
    ∃ s' trace, Core.Runs s trace s' ∧ CollectionArrayRep a arr s' ∧
      s'.byte = s.byte ∧ s'.resources = s.resources ∧
      s'.handles = s.handles ∧ s'.views = s.views := by
  obtain ⟨s', trace, hruns, hb, hh, hv, hres⟩ := readCellBytes_runs
    (owner := a.owner) (base := a.cellBase i) (hd := hd) (n := 8) (s := s)
    hhandle
    (fun k hk => available_shared_of_exclusive (havail k hk))
    (fun k hk => ⟨_, h.cell i hi k hk⟩)
  exact ⟨s', trace, hruns,
    h.of_byte_resources_eq (fun loc => congrFun hb loc) hres, hb, hres, hh, hv⟩

theorem writeCellsFrom_handles (a : CollectionArrayAlloc) (vals : Nat → Nat) :
    ∀ {n start : Nat} {s : Core.State},
      (writeCellsFrom a vals s start n).handles = s.handles := by
  intro n
  induction n with
  | zero => intro start s; rfl
  | succ n ih =>
    intro start s
    show (writeCellsFrom a vals
      (Aethel.CollectionBytes.writeCell s a start (vals start)) (start + 1) n).handles =
      s.handles
    rw [ih]
    exact writeCell_handles s a start (vals start)

theorem writeCellsFrom_views (a : CollectionArrayAlloc) (vals : Nat → Nat) :
    ∀ {n start : Nat} {s : Core.State},
      (writeCellsFrom a vals s start n).views = s.views := by
  intro n
  induction n with
  | zero => intro start s; rfl
  | succ n ih =>
    intro start s
    show (writeCellsFrom a vals
      (Aethel.CollectionBytes.writeCell s a start (vals start)) (start + 1) n).views =
      s.views
    rw [ih]
    exact writeCell_views s a start (vals start)

/-- Every capacity cell byte of every mapped allocation has an exclusive
handle that is available for an exclusive access. -/
def CellHandlesReady (allocOf : Nat → Option CollectionArrayAlloc)
    (s : Core.State) : Prop :=
  ∀ id a, allocOf id = some a → ∀ i, i < a.capacity → ∀ k, k < 8 →
    ∃ hid, s.handle hid = some ⟨⟨a.owner, a.cellBase i + k⟩, .exclusive⟩ ∧
      s.Available ⟨a.owner, a.cellBase i + k⟩ .exclusive none

theorem CellHandlesReady.of_handles_views_eq
    {allocOf : Nat → Option CollectionArrayAlloc} {s s' : Core.State}
    (hh : s'.handles = s.handles) (hv : s'.views = s.views)
    (h : CellHandlesReady allocOf s) :
    CellHandlesReady allocOf s' := by
  intro id a ha i hi k hk
  obtain ⟨hid, h1, h2⟩ := h id a ha i hi k hk
  exact ⟨hid, by rwa [handle_congr hh], by rwa [available_congr hv]⟩

theorem writeCellsFrom_runs {a : CollectionArrayAlloc} {vals : Nat → Nat}
    {hd : Nat → Nat → Core.HandleId} :
    ∀ {n start : Nat} {s : Core.State} {arr0 : ArrVal},
      CollectionArrayRep a arr0 s → start + n ≤ arr0.len →
      (∀ i, start ≤ i → i < start + n → fitsWidth a.width (vals i)) →
      (∀ ci, ci < a.capacity → ∀ k, k < 8 →
        s.handle (hd ci k) = some ⟨⟨a.owner, a.cellBase ci + k⟩, .exclusive⟩) →
      (∀ ci, ci < a.capacity → ∀ k, k < 8 →
        s.Available ⟨a.owner, a.cellBase ci + k⟩ .exclusive none) →
      ∃ s' trace, Core.Runs s trace s' ∧
        s' = writeCellsFrom a vals s start n ∧
        CollectionArrayRep a (writtenArr arr0 vals start n) s' ∧
        (∀ ci, ci < a.capacity → ∀ k, k < 8 →
          s'.handle (hd ci k) =
            some ⟨⟨a.owner, a.cellBase ci + k⟩, .exclusive⟩) ∧
        (∀ ci, ci < a.capacity → ∀ k, k < 8 →
          s'.Available ⟨a.owner, a.cellBase ci + k⟩ .exclusive none) := by
  intro n
  induction n with
  | zero =>
    intro start s arr0 h _ _ hhandle havail
    exact ⟨s, [], .nil, rfl, h, hhandle, havail⟩
  | succ n ih =>
    intro start s arr0 h hlen hfit hhandle havail
    have hcap : arr0.len ≤ a.capacity := h.len_le_capacity
    have hstartcap : start < a.capacity := by omega
    obtain ⟨s1, t1, hr1, rfl, hrep1⟩ := h.writeCell_runs (i := start)
      (by omega) (hfit start (by omega) (by omega))
      (hd := fun k => hd start k)
      (fun k hk => hhandle start hstartcap k hk)
      (fun k hk => havail start hstartcap k hk)
    have hh1 : ∀ ci, ci < a.capacity → ∀ k, k < 8 →
        (Aethel.CollectionBytes.writeCell s a start (vals start)).handle
          (hd ci k) =
          some ⟨⟨a.owner, a.cellBase ci + k⟩, .exclusive⟩ := by
      intro ci hci k hk
      rw [handle_congr (writeCell_handles s a start (vals start))]
      exact hhandle ci hci k hk
    have ha1 : ∀ ci, ci < a.capacity → ∀ k, k < 8 →
        (Aethel.CollectionBytes.writeCell s a start (vals start)).Available
          ⟨a.owner, a.cellBase ci + k⟩ .exclusive none := by
      intro ci hci k hk
      rw [available_congr (writeCell_views s a start (vals start))]
      exact havail ci hci k hk
    have hlenw : (arr0.write start (vals start)).len = arr0.len := rfl
    obtain ⟨s', t2, hr2, hs', hrep2, hh2, ha2⟩ := ih (start := start + 1) hrep1 (by omega)
      (fun i hi1 hi2 => hfit i (by omega) (by omega)) hh1 ha1
    refine ⟨s', t1 ++ t2, hr1.append hr2, ?_, hrep2, hh2, ha2⟩
    rw [hs']
    rfl

/-! ## Allocation maps, realization, and composition -/

/-- Choose a handle family for one allocation from readiness evidence. -/
theorem exists_handle_family {s : Core.State} {a : CollectionArrayAlloc}
    (hready : ∀ ci, ci < a.capacity → ∀ k, k < 8 →
      ∃ hid, s.handle hid =
          some ⟨⟨a.owner, a.cellBase ci + k⟩, .exclusive⟩ ∧
        s.Available ⟨a.owner, a.cellBase ci + k⟩ .exclusive none) :
    ∃ hd : Nat → Nat → Core.HandleId, ∀ ci, ci < a.capacity → ∀ k, k < 8 →
      s.handle (hd ci k) =
          some ⟨⟨a.owner, a.cellBase ci + k⟩, .exclusive⟩ ∧
        s.Available ⟨a.owner, a.cellBase ci + k⟩ .exclusive none := by
  have hex : ∀ ci k, ∃ hid, ci < a.capacity → k < 8 →
      s.handle hid = some ⟨⟨a.owner, a.cellBase ci + k⟩, .exclusive⟩ ∧
        s.Available ⟨a.owner, a.cellBase ci + k⟩ .exclusive none := by
    intro ci k
    by_cases hci : ci < a.capacity
    · by_cases hk : k < 8
      · obtain ⟨hid, hh, ha⟩ := hready ci hci k hk
        exact ⟨hid, fun _ _ => ⟨hh, ha⟩⟩
      · exact ⟨0, fun _ h2 => absurd h2 hk⟩
    · exact ⟨0, fun h1 _ => absurd h1 hci⟩
  exact ⟨fun ci k => Classical.choose (hex ci k),
    fun ci hci k hk => Classical.choose_spec (hex ci k) hci hk⟩

/-- Transfer a full-capacity `writtenArr` representation to a logical array
whose cells below `n` agree with the written values and whose remaining
capacity cells were written as zero. -/
theorem CollectionArrayRep.of_writtenArr_full {s : Core.State}
    {a : CollectionArrayAlloc} {arr0 : ArrVal} {valsFull : Nat → Nat} {n : Nat}
    {arr : ArrVal}
    (h : CollectionArrayRep a (writtenArr arr0 valsFull 0 a.capacity) s)
    (hlen0 : arr0.len = a.capacity) (hlen : arr.len = n) (hcapn : n ≤ a.capacity)
    (hdata : ∀ j, j < n → arr.data j = valsFull j)
    (hzero : ∀ j, n ≤ j → j < a.capacity → valsFull j = 0)
    (hfits : ∀ j, j < n → fitsWidth a.width (arr.data j)) :
    CollectionArrayRep a arr s := by
  have hwdata : ∀ j, j < a.capacity →
      (writtenArr arr0 valsFull 0 a.capacity).data j = valsFull j := by
    intro j hj
    rw [writtenArr_data, ite_eq_left (show 0 ≤ j ∧ j < 0 + a.capacity by omega)]
  refine ⟨h.owned, by omega, h.width_le, ?_, ?_, ?_⟩
  · intro j hj
    exact hfits j (by omega)
  · intro j hj k hk
    have hjcap : j < a.capacity := by omega
    have h1 := h.cell j (by rw [writtenArr_len, hlen0]; exact hjcap) k hk
    rw [hwdata j hjcap] at h1
    rwa [hdata j (by omega)]
  · intro j hjge hjcap k hk
    have h1 := h.cell j (by rw [writtenArr_len, hlen0]; exact hjcap) k hk
    rw [hwdata j hjcap, hzero j (by omega) hjcap] at h1
    rw [h1]
    simp [encodeCollectionCell_getD, hk]

/-- A static allocation map assigns each logical array ID a descriptor whose
width matches the width context, whose width is supported, whose region fits
the address limit, whose base is eight-byte aligned, and whose regions do
not overlap other mapped regions. `bound` is the finite global capacity
plan bound: every mapped descriptor has capacity exactly `bound` (the
downstream construction pads each program allocation to this bound).
Together with `CollectionArrayRep.len_le_capacity`, any mapped source
array's length is at most the bound, hence at most every mapped
destination's capacity; unmapped sources are covered by the per-node
capacity evidence in `ByteContracts` below. -/
structure AllocMapValid (allocOf : Nat → Option CollectionArrayAlloc)
    (widths : ArrWidthCtx) (bound : Nat) : Prop where
  width_eq : ∀ {id a}, allocOf id = some a →
    widths.arrayBits id = some a.width
  width_le : ∀ {id a}, allocOf id = some a → a.width ≤ 32
  fitsLimit : ∀ {id a}, allocOf id = some a → a.regionEnd ≤ a.limit
  aligned : ∀ {id a}, allocOf id = some a → a.Aligned
  capacity_eq : ∀ {id a}, allocOf id = some a → a.capacity = bound
  nonoverlap : ∀ {id₁ a₁ id₂ a₂}, allocOf id₁ = some a₁ →
    allocOf id₂ = some a₂ → id₁ ≠ id₂ → a₁.NonOverlapping a₂

/-- Every mapped array is represented in the byte state. -/
def CollectionReps (allocOf : Nat → Option CollectionArrayAlloc)
    (st : ArrState) (s : Core.State) : Prop :=
  ∀ id a, allocOf id = some a → CollectionArrayRep a (st.2 id) s

/-! ## Byte-machine trace tests -/

example {s : Core.State} {a : CollectionArrayAlloc} {arr : ArrVal}
    (h : CollectionArrayRep a arr s) {i : Nat} (hi : i < arr.len)
    {value : Nat} (hv : fitsWidth a.width value) {hd : Nat → Core.HandleId}
    (hhandle : ∀ k, k < 8 →
      s.handle (hd k) = some ⟨⟨a.owner, a.cellBase i + k⟩, .exclusive⟩)
    (havail : ∀ k, k < 8 →
      s.Available ⟨a.owner, a.cellBase i + k⟩ .exclusive none) :
    ∃ s' trace, Core.Runs s trace s' ∧ s' = writeCell s a i value ∧
      CollectionArrayRep a (arr.write i value) s' :=
  h.writeCell_runs hi hv hhandle havail

example (a : CollectionArrayAlloc) {i j k l : Nat} (hk : k < 8) (hl : l < 8)
    (h : a.cellBase i + k = a.cellBase j + l) : i = j ∧ k = l :=
  cellByteOffset_inj a hk hl h

example (a : CollectionArrayAlloc) (i : Nat) :
    a.cellBase (i + 1) = a.cellBase i + 8 := by
  show a.base + (i + 1) * 8 = a.base + i * 8 + 8
  omega

example {s : Core.State} {a : CollectionArrayAlloc} {arr : ArrVal}
    (h : CollectionArrayRep a arr s) {offset : Nat} (hoff : offset < a.regionEnd) :
    (s.byte ⟨a.owner, offset⟩).isSome = true :=
  h.byte_isSome_of_lt_regionEnd hoff

/-- Named concrete byte-trace fixture: allocate `[3, 4]`, write `99` at index
`1` through the eight-byte store simulation, read both cells back, and check
that the one-past-region offset is rejected. -/
example :
    let a : CollectionArrayAlloc := ⟨1, 7, 8, 2, 0, 100⟩
    let arr : ArrVal := ArrVal.ofList [3, 4]
    let s0 : Core.State :=
      ({} : Core.State).addAllocation 7 (allocBytes a arr)
    let s1 : Core.State := writeCell s0 a 1 99
    decodeCellAt s1 a 1 = 99 ∧ decodeCellAt s1 a 0 = 3 ∧
      s1.byte ⟨a.owner, a.regionEnd⟩ = none := by
  intro a arr s0 s1
  have hfit : arr.Fits a.width := by
    intro i hi
    have hi' : i < 2 := hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · show (3 : Nat) < 2 ^ 8
      decide
    · show (4 : Nat) < 2 ^ 8
      decide
  have hrep : CollectionArrayRep a arr s0 :=
    collectionArrayRep_addAllocation a arr {} (by decide) (by decide) hfit
  have h99 : fitsWidth a.width 99 := by
    show (99 : Nat) < 2 ^ 8
    decide
  have hw := hrep.writeCell (i := 1) (by decide) h99
  refine ⟨?_, ?_, hw.byte_at_regionEnd_none⟩
  · show decodeCellAt (writeCell s0 a 1 99) a 1 = 99
    rw [hw.decodeCellAt_eq (i := 1) (by decide)]
    simp [ArrVal.write]
  · show decodeCellAt (writeCell s0 a 1 99) a 0 = 3
    rw [hw.decodeCellAt_eq (i := 0) (by decide)]
    decide

/-! ## RED tests: alignment and global capacity plan -/

example (a : CollectionArrayAlloc) (h : a.Aligned) (i : Nat) :
    a.cellBase i % 8 = 0 :=
  cellBase_mod_eight h i

example (a : CollectionArrayAlloc) (h : a.Aligned) {i k : Nat} (hk : k < 8) :
    (a.cellBase i + k) % 8 = k :=
  cellByte_mod_eight h hk

example : ¬ AllocMapValid (fun _ => some ⟨0, 0, 8, 1, 1, 100⟩)
    { scalarBits := fun _ => none, arrayBits := fun _ => some 8 } 1 := by
  intro h
  have h1 : (1 : Nat) % 8 = 0 := h.aligned (id := 0) rfl
  exact (by decide : ¬ ((1 : Nat) % 8 = 0)) h1

/-! ## Fact threading (local reproofs of private upstream lemmas)

The upstream `PointCollections` fact-threading lemmas used by
`ArrAccepted.safe_and_cont` are private, so the needed fragments are
reproved here from the public congruence lemmas. -/

theorem filterArrAvoidsVars_holds {vars : List Nat} {facts : List ArrProp}
    {env1 env2 : Env} {aenv : ArrEnv}
    (hValid : ∀ f ∈ facts, f.Holds (env1, aenv))
    (hEq : ∀ k, k ∉ vars → env1 k = env2 k) :
    ∀ f ∈ filterArrAvoidsVars vars facts, f.Holds (env2, aenv) := by
  intro f hf
  simp only [filterArrAvoidsVars, List.mem_filter, List.all_eq_true] at hf
  have h1 := hValid f hf.1
  have hVars := hf.2
  clear hValid hf
  induction vars generalizing env1 env2 with
  | nil =>
    have hE : env1 = env2 := funext fun k => hEq k (by simp)
    simpa [hE] using h1
  | cons v vs ih =>
    have hAvV : f.avoidsVar v = true := hVars v List.mem_cons_self
    let envMid : Env := fun k => if k = v then env2 k else env1 k
    have h1' : f.Holds (envMid, aenv) :=
      (ArrProp.holds_congr_var hAvV (fun k hk => by simp [envMid, hk])).mp h1
    exact ih (fun k hk => by
        by_cases hkv : k = v
        · subst hkv; simp [envMid]
        · simp [envMid, hkv, hEq k (by simp [List.mem_cons, hkv, hk])])
      h1' (fun x hx => hVars x (List.mem_cons_of_mem _ hx))

theorem filterArrAvoidsArrs_holds {arrs : List Nat} {facts : List ArrProp}
    {env : Env} {ae1 ae2 : ArrEnv}
    (hValid : ∀ f ∈ facts, f.Holds (env, ae1))
    (hEq : ∀ k, k ∉ arrs → ae1 k = ae2 k) :
    ∀ f ∈ filterArrAvoidsArrs arrs facts, f.Holds (env, ae2) := by
  intro f hf
  simp only [filterArrAvoidsArrs, List.mem_filter, List.all_eq_true] at hf
  have h1 := hValid f hf.1
  have hArrs := hf.2
  clear hValid hf
  induction arrs generalizing ae1 ae2 with
  | nil =>
    have hE : ae1 = ae2 := funext fun k => hEq k (by simp)
    simpa [hE] using h1
  | cons a as ih =>
    have hAvA : f.avoidsArr a = true := hArrs a List.mem_cons_self
    let aeMid : ArrEnv := fun k => if k = a then ae2 k else ae1 k
    have h1' : f.Holds (env, aeMid) :=
      (ArrProp.holds_congr_arr hAvA (fun k hk => by simp [aeMid, hk])).mp h1
    exact ih (fun k hk => by
        by_cases hka : k = a
        · subst hka; simp [aeMid]
        · simp [aeMid, hka, hEq k (by simp [List.mem_cons, hka, hk])])
      h1' (fun x hx => hArrs x (List.mem_cons_of_mem _ hx))

theorem arrTerm_eval_congr_var {v : Nat} {t : ArrTerm}
    (hAv : t.avoidsVar v = true)
    {env1 env2 : Env} {aenv : ArrEnv} (hEq : ∀ k, k ≠ v → env1 k = env2 k) :
    t.eval (env1, aenv) = t.eval (env2, aenv) := by
  cases t with
  | var _ => rfl
  | store base idx val =>
    simp only [ArrTerm.avoidsVar, Bool.and_eq_true] at hAv
    simp only [ArrTerm.eval]
    rw [arrTerm_eval_congr_var hAv.1.1 hEq, arrExpr_eval_congr_var hAv.1.2 hEq,
      arrExpr_eval_congr_var hAv.2 hEq]
  | swapTerm base i j =>
    simp only [ArrTerm.avoidsVar, Bool.and_eq_true] at hAv
    simp only [ArrTerm.eval]
    rw [arrTerm_eval_congr_var hAv.1.1 hEq, arrExpr_eval_congr_var hAv.1.2 hEq,
      arrExpr_eval_congr_var hAv.2 hEq]
where
  arrExpr_eval_congr_var {v : Nat} {e : ArrExpr} (hAv : e.avoidsVar v = true)
      {env1 env2 : Env} {aenv : ArrEnv} (hEq : ∀ k, k ≠ v → env1 k = env2 k) :
      e.eval (env1, aenv) = e.eval (env2, aenv) := by
    cases e with
    | var id =>
      simp only [ArrExpr.avoidsVar, bne_iff_ne] at hAv
      exact hEq id hAv
    | const _ | arrLen _ => rfl
    | select arr idx =>
      simp only [ArrExpr.avoidsVar, Bool.and_eq_true] at hAv
      simp only [ArrExpr.eval]
      rw [arrTerm_eval_congr_var hAv.1 hEq, arrExpr_eval_congr_var hAv.2 hEq]
    | add a b | sub a b | min a b | max a b =>
      simp only [ArrExpr.avoidsVar, Bool.and_eq_true] at hAv
      simp only [ArrExpr.eval]
      rw [arrExpr_eval_congr_var hAv.1 hEq, arrExpr_eval_congr_var hAv.2 hEq]
    | mulConst _ e' =>
      simp only [ArrExpr.avoidsVar] at hAv
      simp only [ArrExpr.eval]
      rw [arrExpr_eval_congr_var hAv hEq]

theorem arrTerm_eval_congr_arr {a : Nat} {t : ArrTerm}
    (hAv : t.avoidsArr a = true)
    {env : Env} {ae1 ae2 : ArrEnv} (hEq : ∀ k, k ≠ a → ae1 k = ae2 k) :
    t.eval (env, ae1) = t.eval (env, ae2) := by
  cases t with
  | var id =>
    simp only [ArrTerm.avoidsArr, bne_iff_ne] at hAv
    exact hEq id hAv
  | store base idx val =>
    simp only [ArrTerm.avoidsArr, Bool.and_eq_true] at hAv
    simp only [ArrTerm.eval]
    rw [arrTerm_eval_congr_arr hAv.1.1 hEq, arrExpr_eval_congr_arr hAv.1.2 hEq,
      arrExpr_eval_congr_arr hAv.2 hEq]
  | swapTerm base i j =>
    simp only [ArrTerm.avoidsArr, Bool.and_eq_true] at hAv
    simp only [ArrTerm.eval]
    rw [arrTerm_eval_congr_arr hAv.1.1 hEq, arrExpr_eval_congr_arr hAv.1.2 hEq,
      arrExpr_eval_congr_arr hAv.2 hEq]
where
  arrExpr_eval_congr_arr {a : Nat} {e : ArrExpr} (hAv : e.avoidsArr a = true)
      {env : Env} {ae1 ae2 : ArrEnv} (hEq : ∀ k, k ≠ a → ae1 k = ae2 k) :
      e.eval (env, ae1) = e.eval (env, ae2) := by
    cases e with
    | var _ | const _ => rfl
    | arrLen arr =>
      simp only [ArrExpr.avoidsArr, bne_iff_ne] at hAv
      simp only [ArrExpr.eval, hEq arr hAv]
    | select arr idx =>
      simp only [ArrExpr.avoidsArr, Bool.and_eq_true] at hAv
      simp only [ArrExpr.eval]
      rw [arrTerm_eval_congr_arr hAv.1 hEq, arrExpr_eval_congr_arr hAv.2 hEq]
    | add x y | sub x y | min x y | max x y =>
      simp only [ArrExpr.avoidsArr, Bool.and_eq_true] at hAv
      simp only [ArrExpr.eval]
      rw [arrExpr_eval_congr_arr hAv.1 hEq, arrExpr_eval_congr_arr hAv.2 hEq]
    | mulConst _ e' =>
      simp only [ArrExpr.avoidsArr] at hAv
      simp only [ArrExpr.eval]
      rw [arrExpr_eval_congr_arr hAv hEq]

theorem applyArrScalarUpdates_eq_of_not_mem (updates : List (Nat × ArrExpr))
    (st : ArrState) (v : Nat) (hv : v ∉ updates.map Prod.fst) :
    applyArrScalarUpdates updates st v = st.1 v := by
  unfold applyArrScalarUpdates
  split
  · next p hp =>
    have hMem := List.mem_of_find?_eq_some hp
    obtain ⟨⟨id, e⟩, hIn, hEq⟩ := List.mem_map.mp hMem
    have hId : id = v := by
      have hF := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat => q.1 == v) hp)
      cases hEq; exact hF
    exact False.elim (hv (hId ▸ List.mem_map_of_mem (f := Prod.fst) hIn))
  · rfl

theorem applyArrEnvUpdates_eq_of_not_mem (arrUpdates : List (Nat × Nat))
    (aenv : ArrEnv) (a : Nat) (ha : a ∉ arrUpdates.map Prod.fst) :
    applyArrEnvUpdates arrUpdates aenv a = aenv a := by
  unfold applyArrEnvUpdates
  split
  · next p hp =>
    have hEq := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat => q.1 == a) hp)
    have hMem := List.mem_of_find?_eq_some hp
    exact False.elim (ha (hEq ▸ List.mem_map_of_mem (f := Prod.fst) hMem))
  · rfl

theorem runArrWhile_preserves (g : ArrProp)
    (runBody : ArrState → Option (ArrState × Option Nat))
    (bVars bArrs : List Nat)
    (hBody : ∀ s s' r, runBody s = some (s', r) →
      (∀ v, v ∉ bVars → s.1 v = s'.1 v) ∧ (∀ a, a ∉ bArrs → s.2 a = s'.2 a))
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (fuel : Nat) (st st' : ArrState) (r : Option Nat)
    (hRun : runArrWhile g runBody updates arrUpdates fuel st = some (st', r)) :
    (∀ v, v ∉ bVars ++ updates.map Prod.fst → st.1 v = st'.1 v) ∧
    (∀ a, a ∉ bArrs ++ arrUpdates.map Prod.fst → st.2 a = st'.2 a) := by
  induction fuel generalizing st with
  | zero => simp [runArrWhile] at hRun; obtain ⟨rfl, _⟩ := hRun; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ f ihF =>
    simp only [runArrWhile] at hRun
    split at hRun
    · cases hB : runBody st with
      | none => simp [hB] at hRun
      | some q =>
        rcases q with ⟨stB, rB⟩
        obtain ⟨hBV, hBA⟩ := hBody st stB rB hB
        cases rB with
        | some vB =>
          simp [hB] at hRun; obtain ⟨rfl, _⟩ := hRun
          exact ⟨fun v hv => hBV v (fun h => hv (List.mem_append_left _ h)),
                 fun a ha => hBA a (fun h => ha (List.mem_append_left _ h))⟩
        | none =>
          simp [hB] at hRun
          obtain ⟨hFV, hFA⟩ := ihF _ hRun
          exact ⟨fun v hv =>
            (hBV v (fun h => hv (List.mem_append_left _ h))).trans
              ((applyArrScalarUpdates_eq_of_not_mem updates stB v
                (fun h => hv (List.mem_append_right _ h))).symm.trans (hFV v hv)),
            fun a ha =>
            (hBA a (fun h => ha (List.mem_append_left _ h))).trans
              ((applyArrEnvUpdates_eq_of_not_mem arrUpdates stB.2 a
                (fun h => ha (List.mem_append_right _ h))).symm.trans (hFA a ha))⟩
    · obtain ⟨rfl, _⟩ := hRun; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem runArrFor_preserves (idx : Nat)
    (runBody : ArrState → Option (ArrState × Option Nat))
    (bVars bArrs : List Nat)
    (hBody : ∀ s s' r, runBody s = some (s', r) →
      (∀ v, v ∉ bVars → s.1 v = s'.1 v) ∧ (∀ a, a ∉ bArrs → s.2 a = s'.2 a))
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (steps : Nat) (st st' : ArrState) (r : Option Nat)
    (hRun : runArrFor idx runBody updates arrUpdates steps st = some (st', r)) :
    (∀ v, v ∉ idx :: (bVars ++ updates.map Prod.fst) → st.1 v = st'.1 v) ∧
    (∀ a, a ∉ bArrs ++ arrUpdates.map Prod.fst → st.2 a = st'.2 a) := by
  induction steps generalizing st with
  | zero => simp [runArrFor] at hRun; obtain ⟨rfl, _⟩ := hRun; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ s ihS =>
    simp only [runArrFor] at hRun
    cases hB : runBody st with
    | none => simp [hB] at hRun
    | some q =>
      rcases q with ⟨stB, rB⟩
      obtain ⟨hBV, hBA⟩ := hBody st stB rB hB
      cases rB with
      | some vB =>
        simp [hB] at hRun; obtain ⟨rfl, _⟩ := hRun
        exact ⟨fun v hv => hBV v (fun h => hv (List.mem_cons_of_mem _ (List.mem_append_left _ h))),
               fun a ha => hBA a (fun h => ha (List.mem_append_left _ h))⟩
      | none =>
        simp [hB] at hRun
        obtain ⟨hFV, hFA⟩ := ihS _ hRun
        let upd := (idx, ArrExpr.add (.var idx) (.const 1)) :: updates
        exact ⟨fun v hv =>
          have hNe : v ≠ idx := fun h => hv (by simp [h])
          have hNotUpd : v ∉ upd.map Prod.fst := by
            simp only [upd, List.map_cons, List.mem_cons, not_or]
            exact ⟨hNe, fun h => hv (by simp [h])⟩
          (hBV v (fun h => hv (List.mem_cons_of_mem _ (List.mem_append_left _ h)))).trans
            ((applyArrScalarUpdates_eq_of_not_mem upd stB v hNotUpd).symm.trans (hFV v hv)),
          fun a ha =>
            (hBA a (fun h => ha (List.mem_append_left _ h))).trans
              ((applyArrEnvUpdates_eq_of_not_mem arrUpdates stB.2 a
                (fun h => ha (List.mem_append_right _ h))).symm.trans (hFA a ha))⟩

theorem ArrFlow.runAux_preserves_unassigned (fuel : Nat) (st st' : ArrState)
    (r : Option Nat) (flow : ArrFlow) (hRun : flow.runAux fuel st = some (st', r)) :
    (∀ v, v ∉ flow.assignedVars → st.1 v = st'.1 v) ∧
    (∀ a, a ∉ flow.assignedArrs → st.2 a = st'.2 a) := by
  induction flow generalizing fuel st st' r with
  | ret _ | cont => cases hRun; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | unreachable => simp [ArrFlow.runAux] at hRun
  | bind id value next ih =>
    obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
    exact ⟨fun v hv => by
      have hNe : v ≠ id := fun h => hv (by simp [ArrFlow.assignedVars, h])
      exact (by simp [updateEnv, hNe] : st.1 v = (updateEnv st.1 id (value.eval st)) v).trans
        (hV v (fun h => hv (by simp [ArrFlow.assignedVars, h]))),
      fun a ha => hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))⟩
  | branch g yes no ihY ihN =>
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · obtain ⟨hV, hA⟩ := ihY fuel st st' r hRun
      exact ⟨fun v hv => hV v (fun h => hv (by simp [ArrFlow.assignedVars, h])),
             fun a ha => hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))⟩
    · obtain ⟨hV, hA⟩ := ihN fuel st st' r hRun
      exact ⟨fun v hv => hV v (fun h => hv (by simp [ArrFlow.assignedVars, h])),
             fun a ha => hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))⟩
  | ifJoin g yes no next ihY ihN ihNext =>
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · cases hY : yes.runAux fuel st with
      | none => simp [hY] at hRun
      | some p =>
        rcases p with ⟨st1, r1⟩
        cases r1 with
        | some v1 =>
          simp [hY] at hRun; obtain ⟨rfl, _⟩ := hRun
          obtain ⟨hV, hA⟩ := ihY fuel st st1 (some v1) hY
          exact ⟨fun v hv => hV v (fun h => hv (by simp [ArrFlow.assignedVars, h])),
                 fun a ha => hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))⟩
        | none =>
          simp [hY] at hRun
          obtain ⟨hVY, hAY⟩ := ihY fuel st st1 none hY
          obtain ⟨hVN, hAN⟩ := ihNext fuel st1 st' r hRun
          exact ⟨fun v hv => (hVY v (fun h => hv (by simp [ArrFlow.assignedVars, h]))).trans
                             (hVN v (fun h => hv (by simp [ArrFlow.assignedVars, h]))),
                 fun a ha => (hAY a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))).trans
                             (hAN a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
    · cases hN : no.runAux fuel st with
      | none => simp [hN] at hRun
      | some p =>
        rcases p with ⟨st1, r1⟩
        cases r1 with
        | some v1 =>
          simp [hN] at hRun; obtain ⟨rfl, _⟩ := hRun
          obtain ⟨hV, hA⟩ := ihN fuel st st1 (some v1) hN
          exact ⟨fun v hv => hV v (fun h => hv (by simp [ArrFlow.assignedVars, h])),
                 fun a ha => hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))⟩
        | none =>
          simp [hN] at hRun
          obtain ⟨hVN, hAN⟩ := ihN fuel st st1 none hN
          obtain ⟨hVX, hAX⟩ := ihNext fuel st1 st' r hRun
          exact ⟨fun v hv => (hVN v (fun h => hv (by simp [ArrFlow.assignedVars, h]))).trans
                             (hVX v (fun h => hv (by simp [ArrFlow.assignedVars, h]))),
                 fun a ha => (hAN a (fun h => ha (by simp [ArrFlow.assignedArrs, h]))).trans
                             (hAX a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
  | obligations _ _ ih | assert _ _ ih => exact ih fuel st st' r hRun
  | arrayInit arrId elems next ih =>
    obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
    exact ⟨hV, fun a ha => by
      have hNe : a ≠ arrId := fun h => ha (by simp [ArrFlow.assignedArrs, h])
      exact (by simp [updateArrEnv, hNe] : st.2 a = (updateArrEnv st.2 arrId _) a).trans
        (hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
  | arrayRead dstId arrId idx next ih =>
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
      exact ⟨fun v hv => by
        have hNe : v ≠ dstId := fun h => hv (by simp [ArrFlow.assignedVars, h])
        exact (by simp [updateEnv, hNe] : st.1 v = (updateEnv st.1 dstId _) v).trans
          (hV v (fun h => hv (by simp [ArrFlow.assignedVars, h]))),
        hA⟩
    · simp at hRun
  | arrayWrite dstArrId srcArrId idx val next ih =>
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
      exact ⟨hV, fun a ha => by
        have hNe : a ≠ dstArrId := fun h => ha (by simp [ArrFlow.assignedArrs, h])
        exact (by simp [updateArrEnv, hNe] : st.2 a = (updateArrEnv st.2 dstArrId _) a).trans
          (hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
    · simp at hRun
  | arraySwap dstArrId srcArrId i j next ih =>
    simp only [ArrFlow.runAux] at hRun
    split at hRun
    · obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
      exact ⟨hV, fun a ha => by
        have hNe : a ≠ dstArrId := fun h => ha (by simp [ArrFlow.assignedArrs, h])
        exact (by simp [updateArrEnv, hNe] : st.2 a = (updateArrEnv st.2 dstArrId _) a).trans
          (hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
    · simp at hRun
  | arrayCopy dstArrId srcArrId next ih =>
    obtain ⟨hV, hA⟩ := ih fuel _ st' r hRun
    exact ⟨hV, fun a ha => by
      have hNe : a ≠ dstArrId := fun h => ha (by simp [ArrFlow.assignedArrs, h])
      exact (by simp [updateArrEnv, hNe] : st.2 a = (updateArrEnv st.2 dstArrId _) a).trans
        (hA a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
  | whileLoop g _ m body updates arrUpdates next ihB ihN =>
    simp only [ArrFlow.runAux] at hRun
    obtain ⟨⟨st1, r1⟩, hW, hCont⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨hWV, hWA⟩ := runArrWhile_preserves g (body.runAux fuel) body.assignedVars
      body.assignedArrs (ihB fuel) updates arrUpdates (m.eval st + 1) st st1 r1 hW
    cases r1 with
    | some v1 =>
      obtain ⟨rfl, _⟩ := hCont
      exact ⟨fun v hv => hWV v (fun h => hv (by
        simp only [ArrFlow.assignedVars, List.mem_append] at h ⊢; left; exact h)),
             fun a ha => hWA a (fun h => ha (by
        simp only [ArrFlow.assignedArrs, List.mem_append] at h ⊢; left; exact h))⟩
    | none =>
      obtain ⟨hNV, hNA⟩ := ihN fuel st1 st' r hCont
      exact ⟨fun v hv => (hWV v (fun h => hv (by
        simp only [ArrFlow.assignedVars, List.mem_append] at h ⊢; left; exact h))).trans
                         (hNV v (fun h => hv (by
        simp only [ArrFlow.assignedVars, List.mem_append] at h ⊢; right; exact h))),
             fun a ha => (hWA a (fun h => ha (by
        simp only [ArrFlow.assignedArrs, List.mem_append] at h ⊢; left; exact h))).trans
                         (hNA a (fun h => ha (by
        simp only [ArrFlow.assignedArrs, List.mem_append] at h ⊢; right; exact h)))⟩
  | forRange idx lo hi _ body updates arrUpdates next ihB ihN =>
    simp only [ArrFlow.runAux] at hRun
    obtain ⟨⟨st1, r1⟩, hF, hCont⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨hFV, hFA⟩ := runArrFor_preserves idx (body.runAux fuel) body.assignedVars
      body.assignedArrs (ihB fuel) updates arrUpdates (hi.eval st - lo.eval st)
      (updateEnv st.1 idx (lo.eval st), st.2) st1 r1 hF
    have h0V : ∀ v, v ∉ idx :: (body.assignedVars ++ updates.map Prod.fst) →
        st.1 v = st1.1 v := by
      intro v hv
      have hNe : v ≠ idx := fun h => hv (by simp [h])
      exact (by simp [updateEnv, hNe] : st.1 v = (updateEnv st.1 idx (lo.eval st)) v).trans
        (hFV v hv)
    cases r1 with
    | some v1 =>
      cases hCont
      exact ⟨fun v hv => h0V v (fun h => hv (by
        simp only [ArrFlow.assignedVars, List.mem_append, List.mem_cons] at h ⊢
        rcases h with rfl | h1 | h2
        · left; left; left; rfl
        · left; left; right; exact h1
        · left; right; exact h2)),
             fun a ha => hFA a (fun h => ha (by
        simp only [ArrFlow.assignedArrs, List.mem_append] at h ⊢; left; exact h))⟩
    | none =>
      obtain ⟨hNV, hNA⟩ := ihN fuel st1 st' r hCont
      exact ⟨fun v hv => (h0V v (fun h => hv (by
        simp only [ArrFlow.assignedVars, List.mem_append, List.mem_cons] at h ⊢
        rcases h with rfl | h1 | h2
        · left; left; left; rfl
        · left; left; right; exact h1
        · left; right; exact h2))).trans
                         (hNV v (fun h => hv (by simp [ArrFlow.assignedVars, h]))),
             fun a ha => (hFA a (fun h => ha (by
        simp only [ArrFlow.assignedArrs, List.mem_append] at h ⊢; left; exact h))).trans
                         (hNA a (fun h => ha (by simp [ArrFlow.assignedArrs, h])))⟩
  | call callee scalarArgs arrayArgs resultId outputs pres posts body next ihBody ihNext =>
    rw [ArrFlow.runAux_call fuel st callee scalarArgs arrayArgs resultId outputs pres posts
      body next] at hRun
    cases hCall : ArrFlow.runCallAux fuel st scalarArgs arrayArgs resultId outputs body with
    | none => simp [hCall, Option.bind] at hRun
    | some callSt =>
      have hNextRun : next.runAux fuel callSt = some (st', r) := by
        simpa [hCall, Option.bind] using hRun
      obtain ⟨hNV, hNA⟩ := ihNext fuel callSt st' r hNextRun
      have hCallerV : ∀ v, v ∉ resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars) →
          st.1 v = callSt.1 v := by
        intro v hv
        unfold ArrFlow.runCallAux at hCall
        cases hBodyRun : body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) with
        | none => simp [hBodyRun] at hCall
        | some res =>
          rcases res with ⟨calleeSt, retVal⟩
          cases retVal with
          | none =>
            simp [hBodyRun] at hCall
            cases hCall
            rfl
          | some value =>
            simp [hBodyRun] at hCall
            cases hCall
            have hvParts : v ≠ resultId ∧ v ∉ scalarArgs.map Prod.fst ∧
                v ∉ body.assignedVars := by
              simpa [List.mem_cons, List.mem_append] using hv
            have hInput := arrCallInputState_var scalarArgs arrayArgs st v hvParts.2.1
            have ⟨hBodyV, _⟩ := ihBody fuel (arrCallInputState scalarArgs arrayArgs st)
              calleeSt (some value) hBodyRun
            have hOutput := arrCallOutputState_var resultId outputs value st calleeSt v
              hvParts.1
            exact hInput.symm.trans ((hBodyV v hvParts.2.2).trans hOutput.symm)
      have hCallerA : ∀ a, a ∉
          (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst) →
          st.2 a = callSt.2 a := by
        intro a ha
        unfold ArrFlow.runCallAux at hCall
        cases hBodyRun : body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) with
        | none => simp [hBodyRun] at hCall
        | some res =>
          rcases res with ⟨calleeSt, retVal⟩
          cases retVal with
          | none =>
            simp [hBodyRun] at hCall
            cases hCall
            rfl
          | some value =>
            simp [hBodyRun] at hCall
            cases hCall
            have haParts : a ∉ arrayArgs.map Prod.fst ∧ a ∉ body.assignedArrs ∧
                a ∉ outputs.map Prod.fst := by
              simpa [List.mem_append] using ha
            have hInput := arrCallInputState_arr scalarArgs arrayArgs st a haParts.1
            have ⟨_, hBodyA⟩ := ihBody fuel (arrCallInputState scalarArgs arrayArgs st)
              calleeSt (some value) hBodyRun
            have hOutput := arrCallOutputState_arr resultId outputs value st calleeSt a
              haParts.2.2
            exact hInput.symm.trans ((hBodyA a haParts.2.1).trans hOutput.symm)
      exact ⟨fun v hv => by
        have hNotNext : v ∉ next.assignedVars := by
          intro h; exact hv (by simp [ArrFlow.assignedVars, h])
        have hNotCall : v ∉ resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars) := by
          have hv' : v ∉ resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars ++
              next.assignedVars) := by
            simpa [ArrFlow.assignedVars] using hv
          intro h
          have hIncl : v ∈ resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars ++
              next.assignedVars) := by
            rcases List.mem_cons.mp h with hEq | hRest
            · exact List.mem_cons.mpr (Or.inl hEq)
            · exact List.mem_cons.mpr (Or.inr (List.mem_append_left _ hRest))
          exact hv' hIncl
        exact (hCallerV v hNotCall).trans (hNV v hNotNext),
        fun a ha => by
          have hNotCall : a ∉ arrayArgs.map Prod.fst ++ body.assignedArrs ++
              outputs.map Prod.fst := by
            have ha' : a ∉ arrayArgs.map Prod.fst ++ body.assignedArrs ++
                outputs.map Prod.fst ++ next.assignedArrs := by
              simpa [ArrFlow.assignedArrs, List.append_assoc] using ha
            intro h
            exact ha' (List.mem_append_left _ h)
          have hNotNext : a ∉ next.assignedArrs := by
            intro h; exact ha (by simp [ArrFlow.assignedArrs, h])
          exact (hCallerA a hNotCall).trans (hNA a hNotNext)⟩

/-- Loop substitution evaluates through the loop updates, proved via the
public `substLoopProp_holds` characterization rather than unfolding the
private lookup helpers. -/
theorem substLoopExpr_eval (updates : List (Nat × ArrExpr))
    (arrUpdates : List (Nat × Nat)) (e : ArrExpr) (st : ArrState) :
    (substLoopExpr updates arrUpdates e).eval st =
      e.eval (applyArrScalarUpdates updates st,
        applyArrEnvUpdates arrUpdates st.2) := by
  have hle : e.eval (applyArrScalarUpdates updates st,
        applyArrEnvUpdates arrUpdates st.2) ≤
      (substLoopExpr updates arrUpdates e).eval st := by
    have hSafe : safeLoopSubst updates
        (.lt e (.const ((substLoopExpr updates arrUpdates e).eval st + 1))) = true := rfl
    have h1 := (substLoopProp_holds updates arrUpdates
      (.lt e (.const ((substLoopExpr updates arrUpdates e).eval st + 1)))
      st hSafe).mp (by
        simp only [substLoopProp, substLoopExpr, ArrProp.Holds, ArrExpr.eval]
        omega)
    have h1' : e.eval (applyArrScalarUpdates updates st,
        applyArrEnvUpdates arrUpdates st.2) <
        (substLoopExpr updates arrUpdates e).eval st + 1 := h1
    omega
  have hge : (substLoopExpr updates arrUpdates e).eval st ≤
      e.eval (applyArrScalarUpdates updates st,
        applyArrEnvUpdates arrUpdates st.2) := by
    have hSafe : safeLoopSubst updates
        (.le (.const ((substLoopExpr updates arrUpdates e).eval st)) e) = true := rfl
    have h1 := (substLoopProp_holds updates arrUpdates
      (.le (.const ((substLoopExpr updates arrUpdates e).eval st)) e)
      st hSafe).mp (by
        simp only [substLoopProp, substLoopExpr, ArrProp.Holds, ArrExpr.eval]
        omega)
    exact h1
  omega

theorem zipIdx_mem_cb {α : Type _} {l : List α} {e : α} {i : Nat}
    (h : (e, i) ∈ l.zipIdx) : e ∈ l ∧ l[i]? = some e := by
  have h1 : ∀ (l : List α) (n : Nat), (e, i) ∈ l.zipIdx n → e ∈ l ∧ l[i - n]? = some e := by
    intro l
    induction l with
    | nil => intro n h; simp at h
    | cons x xs ih =>
      intro n h
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | hT
      · simp
      · obtain ⟨hMem, hGet⟩ := ih (n + 1) hT
        refine ⟨List.mem_cons_of_mem _ hMem, ?_⟩
        have hGe : n + 1 ≤ i := by
          clear hGet ih hMem
          induction xs generalizing n with
          | nil => simp at hT
          | cons y ys ihy =>
            simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at hT
            rcases hT with ⟨_, rfl⟩ | hT2
            · omega
            · exact Nat.le_of_succ_le (ihy (n + 1) hT2)
        have hSub : i - n = (i - (n + 1)) + 1 := by omega
        rw [hSub]
        simpa using hGet
  simpa using h1 l 0 h

theorem bind_facts_holds {facts : List ArrProp} {id : Nat} {value : ArrExpr}
    {st : ArrState} (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ ((if value.avoidsVar id then [.eq (.var id) value] else []) ++
        filterArrAvoidsVars [id] facts),
      f.Holds (updateEnv st.1 id (value.eval st), st.2) := by
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · split at h1
    · next hAv =>
      simp only [List.mem_singleton] at h1
      subst h1
      simp only [ArrProp.Holds, ArrExpr.eval, updateEnv, ↓reduceIte]
      exact arrTerm_eval_congr_var.arrExpr_eval_congr_var hAv (fun k hk => by simp [updateEnv, hk])
    · cases h1
  · exact filterArrAvoidsVars_holds hValid (fun k hk => by
      have hNe : k ≠ id := by simpa using hk
      simp only [updateEnv]
      split <;> first | contradiction | rfl) f h2

theorem arrayRead_facts_holds {facts : List ArrProp} {dstId arrId : Nat}
    {idx : ArrExpr} {st : ArrState}
    (hValid : ∀ f ∈ facts, f.Holds st) (hlt : idx.eval st < (st.2 arrId).len) :
    ∀ f ∈ ((if idx.avoidsVar dstId then
          [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
        filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)),
      f.Holds (updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)), st.2) := by
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · split at h1
    · next hAv =>
      simp only [List.mem_singleton] at h1
      subst h1
      simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateEnv, ↓reduceIte]
      have hIdx := arrTerm_eval_congr_var.arrExpr_eval_congr_var (e := idx) hAv
        (env1 := updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)))
        (env2 := st.1) (aenv := st.2)
        (fun k hk => by simp only [updateEnv]; split <;> first | contradiction | rfl)
      rw [hIdx]
    · cases h1
  · exact filterArrAvoidsVars_holds (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hF
      · exact hlt
      · exact hValid g hF) (fun k hk => by
      have hNe : k ≠ dstId := fun h => hk (by simp [h])
      simp only [updateEnv]; split <;> first | contradiction | rfl) f h2

theorem arrayInit_facts_holds {facts : List ArrProp} {arrId : Nat}
    {elems : List ArrExpr} {st : ArrState}
    (hAv : ∀ e ∈ elems, e.avoidsArr arrId = true)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ (.eq (.arrLen arrId) (.const elems.length) ::
        (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
        filterArrAvoidsArrs [arrId] facts),
      f.Holds (st.1, updateArrEnv st.2 arrId
        { len := (elems.map (·.eval st)).length,
          data := fun k => (elems.map (·.eval st))[k]?.getD 0 }) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hT
  · simp [ArrProp.Holds, ArrExpr.eval, updateArrEnv]
  · rcases List.mem_append.mp hT with hEl | hFr
    · obtain ⟨⟨e, i⟩, hMem, rfl⟩ := List.mem_map.mp hEl
      obtain ⟨hMemE, hGetE⟩ := zipIdx_mem_cb hMem
      have hAvE := hAv e hMemE
      simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateArrEnv, ↓reduceIte]
      have hEq : (elems.map (·.eval st))[i]? = some (e.eval st) := by
        simp [List.getElem?_map, hGetE]
      rw [hEq]; simp only [Option.getD_some]
      exact (arrTerm_eval_congr_arr.arrExpr_eval_congr_arr hAvE
        (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)).symm
    · exact filterArrAvoidsArrs_holds hValid (fun k hk => by
        have hNe : k ≠ arrId := fun h => hk (by simp [h])
        simp [updateArrEnv, hNe]) f hFr

theorem arrayWrite_facts_holds {facts : List ArrProp} {dstArrId srcArrId : Nat}
    {idx val : ArrExpr} {st : ArrState} (hNe : dstArrId ≠ srcArrId)
    (hAvIdx : idx.avoidsArr dstArrId = true) (hAvVal : val.avoidsArr dstArrId = true)
    (hLt : idx.eval st < (st.2 srcArrId).len)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ (.eq (.arrLen dstArrId) (.arrLen srcArrId) ::
      .eq (.select (.var dstArrId) idx) val ::
      disjointWriteFacts dstArrId srcArrId idx facts ++
      writePreservesForall dstArrId srcArrId idx facts ++
      filterArrAvoidsArrs [dstArrId] (.lt idx (.arrLen srcArrId) :: facts)),
      f.Holds (st.1, updateArrEnv st.2 dstArrId
        ((st.2 srcArrId).write (idx.eval st) (val.eval st))) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hT
  · simp [ArrProp.Holds, ArrExpr.eval, updateArrEnv, ArrVal.write, hNe.symm]
  · rcases List.mem_cons.mp hT with rfl | hFr
    · have hI := arrTerm_eval_congr_arr.arrExpr_eval_congr_arr (env := st.1)
        (ae1 := updateArrEnv st.2 dstArrId
          ((st.2 srcArrId).write (idx.eval st) (val.eval st))) (ae2 := st.2)
        hAvIdx (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
      have hV := arrTerm_eval_congr_arr.arrExpr_eval_congr_arr (env := st.1)
        (ae1 := updateArrEnv st.2 dstArrId
          ((st.2 srcArrId).write (idx.eval st) (val.eval st))) (ae2 := st.2)
        hAvVal (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
      simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateArrEnv, ↓reduceIte]
      rw [hI, hV]
      simp [ArrVal.write]
    · rcases List.mem_append.mp hFr with hDisj | hFr'
      · rcases List.mem_append.mp hDisj with hDisj' | hForall
        · exact disjointWriteFacts_holds hNe hValid f hDisj'
        · exact writePreservesForall_holds hNe hValid f hForall
      · exact filterArrAvoidsArrs_holds (env := st.1)
          (ae1 := st.2)
          (ae2 := updateArrEnv st.2 dstArrId
            ((st.2 srcArrId).write (idx.eval st) (val.eval st)))
          (fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hF
            · exact hLt
            · exact hValid g hF) (fun k hk => by
            have hNe' : k ≠ dstArrId := fun h => hk (by simp [h])
            simp only [updateArrEnv]; split <;> first | contradiction | rfl) f hFr'

theorem arraySwap_facts_holds {facts : List ArrProp} {dstArrId srcArrId : Nat}
    {i j : ArrExpr} {st : ArrState} (hNe : dstArrId ≠ srcArrId)
    (hAvI : i.avoidsArr dstArrId = true) (hAvJ : j.avoidsArr dstArrId = true)
    (hLtI : i.eval st < (st.2 srcArrId).len) (hLtJ : j.eval st < (st.2 srcArrId).len)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ (.perm dstArrId srcArrId ::
      .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
      .eq (.select (.var dstArrId) i) (.select (.var srcArrId) j) ::
      .eq (.select (.var dstArrId) j) (.select (.var srcArrId) i) ::
      disjointSwapFacts dstArrId srcArrId i j facts ++
      filterArrAvoidsArrs [dstArrId]
        (.lt i (.arrLen srcArrId) :: .lt j (.arrLen srcArrId) :: facts)),
      f.Holds (st.1, updateArrEnv st.2 dstArrId
        ((st.2 srcArrId).swap (i.eval st) (j.eval st))) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hT1
  · simp only [ArrProp.Holds, updateArrEnv, ↓reduceIte, hNe.symm]
    exact ArrVal.swap_perm _ hLtI hLtJ
  · rcases List.mem_cons.mp hT1 with rfl | hT2
    · simp [ArrProp.Holds, ArrExpr.eval, updateArrEnv, ArrVal.swap, hNe.symm]
    · rcases List.mem_cons.mp hT2 with rfl | hT3
      · have hI := arrTerm_eval_congr_arr.arrExpr_eval_congr_arr (env := st.1)
          (ae1 := updateArrEnv st.2 dstArrId
            ((st.2 srcArrId).swap (i.eval st) (j.eval st))) (ae2 := st.2)
          hAvI (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
        have hJ := arrTerm_eval_congr_arr.arrExpr_eval_congr_arr (env := st.1)
            (ae1 := updateArrEnv st.2 dstArrId
            ((st.2 srcArrId).swap (i.eval st) (j.eval st))) (ae2 := st.2)
          hAvJ (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
        simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateArrEnv, ↓reduceIte, hNe.symm]
        rw [hI, hJ]
        simp [ArrVal.swap]
      · rcases List.mem_cons.mp hT3 with rfl | hT4
        · have hI := arrTerm_eval_congr_arr.arrExpr_eval_congr_arr (env := st.1)
            (ae1 := updateArrEnv st.2 dstArrId
              ((st.2 srcArrId).swap (i.eval st) (j.eval st))) (ae2 := st.2)
            hAvI (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
          have hJ := arrTerm_eval_congr_arr.arrExpr_eval_congr_arr (env := st.1)
            (ae1 := updateArrEnv st.2 dstArrId
              ((st.2 srcArrId).swap (i.eval st) (j.eval st))) (ae2 := st.2)
            hAvJ (fun k hk => by simp only [updateArrEnv]; split <;> first | contradiction | rfl)
          simp only [ArrProp.Holds, ArrExpr.eval, ArrTerm.eval, updateArrEnv, ↓reduceIte, hNe.symm]
          rw [hI, hJ]
          simp only [ArrVal.swap]
          by_cases hJI : j.eval st = i.eval st <;> simp [hJI]
        · rcases List.mem_append.mp hT4 with hDisj | hFr
          · exact disjointSwapFacts_holds hNe hValid f hDisj
          · exact filterArrAvoidsArrs_holds (fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hF1
              · exact hLtI
              · rcases List.mem_cons.mp hF1 with rfl | hF2
                · exact hLtJ
                · exact hValid g hF2) (fun k hk => by
              have hNe' : k ≠ dstArrId := fun h => hk (by simp [h])
              simp only [updateArrEnv]; split <;> first | contradiction | rfl) f hFr

theorem arrayCopy_facts_holds {facts : List ArrProp} {dstArrId srcArrId : Nat}
    {st : ArrState} (hNe : dstArrId ≠ srcArrId)
    (hValid : ∀ f ∈ facts, f.Holds st) :
    ∀ f ∈ (.perm dstArrId srcArrId ::
      .eq (.arrLen dstArrId) (.arrLen srcArrId) ::
      ((filterArrAvoidsArrs [dstArrId] facts).map (substArrId srcArrId dstArrId)) ++
      filterArrAvoidsArrs [dstArrId] facts),
      f.Holds (st.1, updateArrEnv st.2 dstArrId (st.2 srcArrId)) := by
  intro f hf
  have hEqDst : updateArrEnv st.2 dstArrId (st.2 srcArrId) dstArrId =
      updateArrEnv st.2 dstArrId (st.2 srcArrId) srcArrId := by
    simp [updateArrEnv, hNe.symm]
  have hOther : ∀ k, k ∉ [dstArrId] →
      st.2 k = updateArrEnv st.2 dstArrId (st.2 srcArrId) k := fun k hk => by
    have hNe' : k ≠ dstArrId := fun h => hk (by simp [h])
    simp [updateArrEnv, hNe']
  rcases List.mem_cons.mp hf with rfl | hT1
  · simp [ArrProp.Holds, hEqDst]
  · rcases List.mem_cons.mp hT1 with rfl | hT2
    · simp [ArrProp.Holds, ArrExpr.eval, hEqDst]
    · rcases List.mem_append.mp hT2 with hMap | hFr
      · obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hMap
        have hOrigH := filterArrAvoidsArrs_holds (arrs := [dstArrId])
          (env := st.1) (ae1 := st.2)
          (ae2 := updateArrEnv st.2 dstArrId (st.2 srcArrId)) hValid hOther orig hOrig
        exact (substArrId_holds srcArrId dstArrId orig
          (st.1, updateArrEnv st.2 dstArrId (st.2 srcArrId)) hEqDst).mpr hOrigH
      · exact filterArrAvoidsArrs_holds (arrs := [dstArrId])
          (env := st.1) (ae1 := st.2)
          (ae2 := updateArrEnv st.2 dstArrId (st.2 srcArrId)) hValid hOther f hFr

/-! ## RED tests: fact threading and unassigned preservation -/

example {vars : List Nat} {facts : List ArrProp} {env1 env2 : Env} {aenv : ArrEnv}
    (hValid : ∀ f ∈ facts, f.Holds (env1, aenv))
    (hEq : ∀ k, k ∉ vars → env1 k = env2 k) :
    ∀ f ∈ filterArrAvoidsVars vars facts, f.Holds (env2, aenv) :=
  filterArrAvoidsVars_holds hValid hEq

example (fuel : Nat) (st st' : ArrState) (r : Option Nat) (flow : ArrFlow)
    (hRun : flow.runAux fuel st = some (st', r)) :
    (∀ v, v ∉ flow.assignedVars → st.1 v = st'.1 v) ∧
      (∀ a, a ∉ flow.assignedArrs → st.2 a = st'.2 a) :=
  ArrFlow.runAux_preserves_unassigned fuel st st' r flow hRun

example (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (e : ArrExpr) (st : ArrState) :
    (substLoopExpr updates arrUpdates e).eval st =
      e.eval (applyArrScalarUpdates updates st,
        applyArrEnvUpdates arrUpdates st.2) :=
  substLoopExpr_eval updates arrUpdates e st

/-! ## Initial allocation and handle construction -/

theorem addHandle_handle_ne {s : Core.State} {hid' hid : Core.HandleId}
    {h' : Core.Handle} (hne : hid' ≠ hid) :
    (s.addHandle hid' h').handle hid = s.handle hid := by
  simp [Core.State.handle, Core.State.addHandle,
    beq_eq_false_iff_ne.mpr hne]

theorem addHandle_handle_self {s : Core.State} {hid : Core.HandleId}
    {h : Core.Handle} :
    (s.addHandle hid h).handle hid = some h := by
  simp [Core.State.handle, Core.State.addHandle]

theorem addAllocation_allocation_other {s : Core.State} {owner other : Nat}
    {bytes : List UInt8} (h : other ≠ owner) :
    (s.addAllocation owner bytes).allocation other = s.allocation other := by
  have hbeq : (owner == other) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
  simp [Core.State.allocation, Core.State.addAllocation, hbeq]

theorem addAllocation_byte_other_owner {s : Core.State} {owner : Nat}
    {bytes : List UInt8} {loc : ByteLocation} (h : loc.allocation ≠ owner) :
    (s.addAllocation owner bytes).byte loc = s.byte loc := by
  simp only [Core.State.byte, addAllocation_allocation_other h]

theorem CollectionArrayRep.addAllocation_other {s : Core.State}
    {a : CollectionArrayAlloc} {arr : ArrVal} (h : CollectionArrayRep a arr s)
    {owner : Nat} {bytes : List UInt8} (hne : a.owner ≠ owner) :
    CollectionArrayRep a arr (s.addAllocation owner bytes) := by
  refine ⟨?_, h.len_le_capacity, h.width_le, h.fits, ?_, ?_⟩
  · rw [Core.State.resources_extent,
      addAllocation_allocation_other hne, ← Core.State.resources_extent]
    exact h.owned
  · intro i hi k hk
    rw [addAllocation_byte_other_owner hne]
    exact h.cell i hi k hk
  · intro i hge hi k hk
    rw [addAllocation_byte_other_owner hne]
    exact h.padding i hge hi k hk

theorem CollectionArrayRep.of_allocations_eq {s s' : Core.State}
    {a : CollectionArrayAlloc} {arr : ArrVal} (h : CollectionArrayRep a arr s)
    (heq : s'.allocations = s.allocations) :
    CollectionArrayRep a arr s' := by
  have hbyte : ∀ loc, s'.byte loc = s.byte loc := by
    intro loc
    simp [Core.State.byte, Core.State.allocation, heq]
  refine ⟨?_, h.len_le_capacity, h.width_le, h.fits, ?_, ?_⟩
  · have h1 : s'.allocation a.owner = s.allocation a.owner := by
      simp [Core.State.allocation, heq]
    rw [Core.State.resources_extent, h1, ← Core.State.resources_extent]
    exact h.owned
  · intro i hi k hk
    rw [hbyte]
    exact h.cell i hi k hk
  · intro i hge hi k hk
    rw [hbyte]
    exact h.padding i hge hi k hk

theorem alias_range_ready {owner base : Nat} {hd : Nat → Core.HandleId} :
    ∀ {m : Nat} {s : Core.State},
      (∀ k, k < m → ∃ b, s.byte ⟨owner, base + k⟩ = some b) →
      (∀ k, k < m → s.handle (hd k) = none) →
      (∀ k₁ k₂, k₁ < m → k₂ < m → k₁ ≠ k₂ → hd k₁ ≠ hd k₂) →
      ∃ s' trace, Core.Runs s trace s' ∧
        (∀ k, k < m → s'.handle (hd k) =
          some ⟨⟨owner, base + k⟩, .exclusive⟩) ∧
        s'.allocations = s.allocations ∧ s'.issued = s.issued ∧
        s'.views = s.views ∧
        s'.handles.length = s.handles.length + m ∧
        (∀ hid h, s.handle hid = some h → (∀ k, k < m → hid ≠ hd k) →
          s'.handle hid = some h) ∧
        (∀ entry ∈ s'.handles, entry ∈ s.handles ∨
          ∃ k, k < m ∧ entry = (hd k, ⟨⟨owner, base + k⟩, .exclusive⟩)) := by
  intro m
  induction m with
  | zero =>
    intro s _ _ _
    exact ⟨s, [], .nil, fun k hk => absurd hk (Nat.not_lt_zero k),
      rfl, rfl, rfl, by simp,
      fun _ _ h _ => h,
      fun _ h => Or.inl h⟩
  | succ m ih =>
    intro s hlive hfresh hdist
    obtain ⟨b, hb⟩ := hlive m (by omega)
    have hstep : Core.Step s (.alias (hd m) owner (base + m) .exclusive)
        (s.addHandle (hd m) ⟨⟨owner, base + m⟩, .exclusive⟩) :=
      .alias (hfresh m (by omega)) hb
    obtain ⟨s', trace, hruns, hlook, hallocs, hissued, hviews, hlength,
      hpres, hchar⟩ := ih (s := s.addHandle (hd m)
        ⟨⟨owner, base + m⟩, .exclusive⟩)
      (fun k hk => hlive k (by omega))
      (fun k hk => by
        rw [addHandle_handle_ne (hdist m k (by omega) (by omega)
          (fun h => by omega))]
        exact hfresh k (by omega))
      (fun k₁ k₂ h1 h2 hne => hdist k₁ k₂ (by omega) (by omega) hne)
    refine ⟨s', _ :: trace, .cons hstep hruns, ?_, hallocs, hissued, hviews,
      ?_, ?_, ?_⟩
    · intro k hk
      by_cases hkm : k = m
      · rw [hkm]
        exact hpres (hd m) _ addHandle_handle_self
          (fun j hj => hdist m j (by omega) (by omega) (fun h => by omega))
      · exact hlook k (by omega)
    · have hlen1 : (s.addHandle (hd m)
          ⟨⟨owner, base + m⟩, .exclusive⟩).handles.length =
          s.handles.length + 1 := rfl
      omega
    · intro hid h hfound hneAll
      exact hpres hid h (by
        rw [addHandle_handle_ne (Ne.symm (hneAll m (by omega)))]
        exact hfound) (fun k hk => hneAll k (by omega))
    · intro entry hentry
      rcases hchar entry hentry with h1 | ⟨k, hk, hentry⟩
      · have h1' : entry ∈ (hd m, ⟨⟨owner, base + m⟩, .exclusive⟩) ::
            s.handles := h1
        rcases List.mem_cons.mp h1' with hEq | hmem
        · exact Or.inr ⟨m, by omega, hEq⟩
        · exact Or.inl hmem
      · exact Or.inr ⟨k, by omega, hentry⟩

/-- Build the initial machine state for a finite list of allocations:
allocate each region, then alias an exclusive handle for every capacity
byte, by resource-machine `alloc`/`alias` steps from the empty state. -/
theorem build_initial_state (st0 : ArrState)
    (hd : Nat → Nat → Nat → Core.HandleId)
    (hhd_inj : ∀ o₁ i₁ k₁ o₂ i₂ k₂, hd o₁ i₁ k₁ = hd o₂ i₂ k₂ →
      o₁ = o₂ ∧ i₁ = i₂ ∧ k₁ = k₂) :
    ∀ {l : List (Nat × CollectionArrayAlloc)},
      (l.map (fun q => q.2.owner)).Nodup →
      (∀ p ∈ l, p.2.arrId = p.1 ∧ p.2.width ≤ 32 ∧
        (st0.2 p.1).len ≤ p.2.capacity ∧ (st0.2 p.1).Fits p.2.width) →
      ∃ s trace, Core.Runs {} trace s ∧
        s.issued = l.map (fun q => q.2.owner) ∧
        s.allocations.map (fun a => a.owner) = l.map (fun q => q.2.owner) ∧
        s.views = [] ∧
        (∀ p ∈ l, CollectionArrayRep p.2 (st0.2 p.1) s) ∧
        (∀ p ∈ l, ∀ i, i < p.2.capacity → ∀ k, k < 8 →
          s.handle (hd p.2.owner i k) =
            some ⟨⟨p.2.owner, p.2.cellBase i + k⟩, .exclusive⟩) ∧
        (∀ entry ∈ s.handles, ∃ q ∈ l, ∃ i, i < q.2.capacity ∧
          ∃ k, k < 8 ∧ entry = (hd q.2.owner i k,
            ⟨⟨q.2.owner, q.2.cellBase i + k⟩, .exclusive⟩)) ∧
        s.OwnersValid ∧ s.ReferencesLive ∧ s.ViewsCompatible := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨{}, [], .nil, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; cases hp
    · intro p hp; cases hp
    · intro entry hentry; cases hentry
    · exact Core.State.empty_owners_valid
    · exact Core.State.empty_references_live
    · exact Core.State.empty_views_compatible
  | cons p l ih =>
    intro hnodup hgood
    have hnodupAll := hnodup
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hpnot, hnodupTail⟩ := hnodup
    obtain ⟨s1, t1, hr1, hiss1, halloc1, hviews1, hreps1, hhandles1, hchar1,
      -, -, -⟩ := ih hnodupTail (fun q hq => hgood q (List.mem_cons_of_mem p hq))
    have hpgood := hgood p (List.mem_cons_self)
    have howner_ne : ∀ q ∈ l, q.2.owner ≠ p.2.owner := by
      intro q hq hEq
      exact hpnot (hEq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hfresh : p.2.owner ∉ s1.issued := by
      rw [hiss1]
      exact hpnot
    have hstepAlloc : Core.Step s1
        (.alloc p.2.owner (allocBytes p.2 (st0.2 p.1)))
        (s1.addAllocation p.2.owner (allocBytes p.2 (st0.2 p.1))) :=
      .alloc hfresh
    have hrepP : CollectionArrayRep p.2 (st0.2 p.1)
        (s1.addAllocation p.2.owner (allocBytes p.2 (st0.2 p.1))) :=
      collectionArrayRep_addAllocation p.2 (st0.2 p.1) s1
        hpgood.2.2.1 hpgood.2.1 hpgood.2.2.2
    have hreps2 : ∀ q ∈ l, CollectionArrayRep q.2 (st0.2 q.1)
        (s1.addAllocation p.2.owner (allocBytes p.2 (st0.2 p.1))) :=
      fun q hq => (hreps1 q hq).addAllocation_other (howner_ne q hq)
    have hchar2 : ∀ entry ∈ (s1.addAllocation p.2.owner
        (allocBytes p.2 (st0.2 p.1))).handles,
        ∃ q ∈ l, ∃ i, i < q.2.capacity ∧ ∃ k, k < 8 ∧
          entry = (hd q.2.owner i k,
            ⟨⟨q.2.owner, q.2.cellBase i + k⟩, .exclusive⟩) := hchar1
    have hcell0 : ∀ i k, p.2.cellBase 0 + (i * 8 + k) = p.2.cellBase i + k := by
      intro i k
      simp only [CollectionArrayAlloc.cellBase]
      omega
    have hfreshH : ∀ t, t < p.2.capacity * 8 →
        (s1.addAllocation p.2.owner (allocBytes p.2 (st0.2 p.1))).handle
          (hd p.2.owner (t / 8) (t % 8)) = none := by
      intro t ht
      cases hfound : (s1.addAllocation p.2.owner
          (allocBytes p.2 (st0.2 p.1))).handle
          (hd p.2.owner (t / 8) (t % 8)) with
      | none => rfl
      | some h =>
        exfalso
        have hmem : ∃ entry ∈ (s1.addAllocation p.2.owner
            (allocBytes p.2 (st0.2 p.1))).handles,
            entry = (hd p.2.owner (t / 8) (t % 8), h) := by
          simp only [Core.State.handle, Option.map_eq_some_iff] at hfound
          obtain ⟨pair, hpair, hh⟩ := hfound
          refine ⟨pair, List.mem_of_find?_eq_some hpair, ?_⟩
          have hfound2 := List.find?_some hpair
          have hid : pair.1 = hd p.2.owner (t / 8) (t % 8) :=
            beq_iff_eq.mp hfound2
          exact Prod.ext hid hh
        obtain ⟨entry, hentry, hentryEq2⟩ := hmem
        obtain ⟨q, hq, iq, _, kq, _, hentryEq⟩ := hchar2 entry hentry
        have hEq : hd p.2.owner (t / 8) (t % 8) = hd q.2.owner iq kq :=
          congrArg Prod.fst (hentryEq2.symm.trans hentryEq)
        have hinj := hhd_inj p.2.owner (t / 8) (t % 8) q.2.owner iq kq hEq
        exact howner_ne q hq hinj.1.symm
    obtain ⟨s3, t3, hr3, hlook3, hallocs3, hissued3, hviews3, -, hpres3,
      hchar3⟩ := alias_range_ready (owner := p.2.owner) (base := p.2.cellBase 0)
      (hd := fun t => hd p.2.owner (t / 8) (t % 8))
      (m := p.2.capacity * 8)
      (s := s1.addAllocation p.2.owner (allocBytes p.2 (st0.2 p.1)))
      (fun t ht => by
        have hi : t / 8 < p.2.capacity := by omega
        have hk : t % 8 < 8 := Nat.mod_lt _ (by decide)
        have heq : p.2.cellBase 0 + t = p.2.cellBase (t / 8) + t % 8 := by
          have hdm := Nat.div_add_mod t 8
          simp only [CollectionArrayAlloc.cellBase]
          omega
        by_cases hlt : t / 8 < (st0.2 p.1).len
        · exact ⟨_, by rw [heq]; exact hrepP.cell _ hlt _ hk⟩
        · exact ⟨_, by rw [heq]; exact hrepP.padding _ (by omega) hi _ hk⟩)
      hfreshH
      (fun t₁ t₂ _ _ hne heq => by
        have hinj := hhd_inj p.2.owner (t₁ / 8) (t₁ % 8)
          p.2.owner (t₂ / 8) (t₂ % 8) heq
        have hdm1 := Nat.div_add_mod t₁ 8
        have hdm2 := Nat.div_add_mod t₂ 8
        exact hne (by omega))
    have hiss2 : (s1.addAllocation p.2.owner
        (allocBytes p.2 (st0.2 p.1))).issued =
        (p :: l).map (fun q => q.2.owner) := by
      simp [Core.State.addAllocation, hiss1]
    have hallocs2 : ((s1.addAllocation p.2.owner
        (allocBytes p.2 (st0.2 p.1))).allocations.map (fun a => a.owner)) =
        (p :: l).map (fun q => q.2.owner) := by
      simp [Core.State.addAllocation, halloc1]
    refine ⟨s3, t1 ++ (.alloc p.2.owner (allocBytes p.2 (st0.2 p.1))) :: t3,
      hr1.append (.cons hstepAlloc hr3), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hissued3]
      exact hiss2
    · have hmap : s3.allocations.map (fun a => a.owner) =
          ((s1.addAllocation p.2.owner
            (allocBytes p.2 (st0.2 p.1))).allocations.map (fun a => a.owner)) :=
        congrArg (List.map (fun a => a.owner)) hallocs3
      rw [hmap]
      exact hallocs2
    · rw [hviews3]
      exact hviews1
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hrepP.of_allocations_eq hallocs3
      · exact (hreps2 q hq).of_allocations_eq hallocs3
    · intro q hq i hi k hk
      rcases List.mem_cons.mp hq with rfl | hq
      · have hdiv : (i * 8 + k) / 8 = i := by omega
        have hmod : (i * 8 + k) % 8 = k := by omega
        have h := hlook3 (i * 8 + k) (by omega)
        rw [hdiv, hmod, hcell0 i k] at h
        exact h
      · exact hpres3 _ _ (hhandles1 q hq i hi k hk) (fun t _ heq => by
          have hinj := hhd_inj p.2.owner (t / 8) (t % 8)
            q.2.owner i k heq.symm
          exact howner_ne q hq hinj.1.symm)
    · intro entry hentry
      rcases hchar3 entry hentry with h1 | ⟨t, ht, hentry⟩
      · obtain ⟨q, hq, i, hi, k, hk, hentryEq⟩ := hchar2 entry h1
        exact ⟨q, List.mem_cons_of_mem p hq, i, hi, k, hk, hentryEq⟩
      · refine ⟨p, List.mem_cons_self, t / 8, by omega, t % 8,
          Nat.mod_lt _ (by decide), ?_⟩
        have heq : p.2.cellBase 0 + t = p.2.cellBase (t / 8) + t % 8 := by
          have hdm := Nat.div_add_mod t 8
          simp only [CollectionArrayAlloc.cellBase]
          omega
        rw [hentry, heq]
    · refine ⟨?_, ?_⟩
      · have hnodupAlloc : ((p :: l).map (fun q => q.2.owner)).Nodup :=
          hnodupAll
        have hallocsMap : s3.allocations.map (fun a => a.owner) =
            (p :: l).map (fun q => q.2.owner) := by
          have hmap : s3.allocations.map (fun a => a.owner) =
              ((s1.addAllocation p.2.owner
                (allocBytes p.2 (st0.2 p.1))).allocations.map
                (fun a => a.owner)) :=
            congrArg (List.map (fun a => a.owner)) hallocs3
          rw [hmap]
          exact hallocs2
        rw [hallocsMap]
        exact hnodupAlloc
      · intro o ho
        have hallocsMap : s3.allocations.map (fun a => a.owner) =
            (p :: l).map (fun q => q.2.owner) := by
          have hmap : s3.allocations.map (fun a => a.owner) =
              ((s1.addAllocation p.2.owner
                (allocBytes p.2 (st0.2 p.1))).allocations.map
                (fun a => a.owner)) :=
            congrArg (List.map (fun a => a.owner)) hallocs3
          rw [hmap]
          exact hallocs2
        rw [hallocsMap] at ho
        rw [hissued3, hiss2]
        exact ho
    · refine ⟨?_, ?_⟩
      · intro entry hentry
        have hex : ∃ q ∈ (p :: l), ∃ i, i < q.2.capacity ∧ ∃ k, k < 8 ∧
            entry = (hd q.2.owner i k,
              ⟨⟨q.2.owner, q.2.cellBase i + k⟩, .exclusive⟩) := by
          rcases hchar3 entry hentry with h1 | ⟨t, ht, hentry⟩
          · obtain ⟨q, hq, iq, hiq, kq, hkq, hentryEq⟩ := hchar2 entry h1
            exact ⟨q, List.mem_cons_of_mem p hq, iq, hiq, kq, hkq, hentryEq⟩
          · refine ⟨p, List.mem_cons_self, t / 8, by omega, t % 8,
              Nat.mod_lt _ (by decide), ?_⟩
            have heq : p.2.cellBase 0 + t = p.2.cellBase (t / 8) + t % 8 := by
              have hdm := Nat.div_add_mod t 8
              simp only [CollectionArrayAlloc.cellBase]
              omega
            rw [hentry, heq]
        obtain ⟨q, hq, i, hi, k, hk, rfl⟩ := hex
        have hrepq : CollectionArrayRep q.2 (st0.2 q.1) s3 := by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hrepP.of_allocations_eq hallocs3
          · exact (hreps2 q hq).of_allocations_eq hallocs3
        rw [Core.State.resources_live]
        by_cases hlt : i < (st0.2 q.1).len
        · simp [hrepq.cell i hlt k hk]
        · simp [hrepq.padding i (by omega) hi k hk]
      · intro view hview
        have hviews : s3.views = [] := by
          rw [hviews3]
          exact hviews1
        rw [hviews] at hview
        cases hview
    · have hv0 : s3.views = [] := by
        rw [hviews3]
        exact hviews1
      simp [Core.State.ViewsCompatible, hv0]

/-- Package the initial-state construction for a mapped allocation plan:
from the empty state, allocate and alias every mapped array, obtaining
representations, handle readiness, and resource safety. -/
theorem initial_ready {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat}
    (_halloc : AllocMapValid allocOf widths bound)
    (l : List (Nat × CollectionArrayAlloc))
    (hd : Nat → Nat → Nat → Core.HandleId)
    (hhd_inj : ∀ o₁ i₁ k₁ o₂ i₂ k₂, hd o₁ i₁ k₁ = hd o₂ i₂ k₂ →
      o₁ = o₂ ∧ i₁ = i₂ ∧ k₁ = k₂)
    (hnodup : (l.map (fun q => q.2.owner)).Nodup)
    (hcover : ∀ id a, allocOf id = some a → (id, a) ∈ l)
    (st0 : ArrState)
    (hgood : ∀ p ∈ l, p.2.arrId = p.1 ∧ p.2.width ≤ 32 ∧
      (st0.2 p.1).len ≤ p.2.capacity ∧ (st0.2 p.1).Fits p.2.width) :
    ∃ s trace, Core.Runs {} trace s ∧ CollectionReps allocOf st0 s ∧
      CellHandlesReady allocOf s ∧ s.OwnersValid ∧ s.ReferencesLive ∧
      s.ViewsCompatible := by
  obtain ⟨s, trace, hruns, -, -, hviews, hreps, hhandles, -, hown, hlive,
    hcompat⟩ := build_initial_state st0 hd hhd_inj hnodup hgood
  refine ⟨s, trace, hruns, ?_, ?_, hown, hlive, hcompat⟩
  · intro id a ha
    exact hreps (id, a) (hcover id a ha)
  · intro id a ha i hi k hk
    refine ⟨hd a.owner i k, hhandles (id, a) (hcover id a ha) i hi k hk, ?_⟩
    intro v hv
    rw [hviews] at hv
    cases hv

/-! ## RED tests: initial machine readiness construction -/

example (l : List (Nat × CollectionArrayAlloc)) (st0 : ArrState)
    (hd : Nat → Nat → Nat → Core.HandleId)
    (hhd_inj : ∀ o₁ i₁ k₁ o₂ i₂ k₂, hd o₁ i₁ k₁ = hd o₂ i₂ k₂ →
      o₁ = o₂ ∧ i₁ = i₂ ∧ k₁ = k₂)
    (hnodup : (l.map (fun q => q.2.owner)).Nodup)
    (hgood : ∀ p ∈ l, p.2.arrId = p.1 ∧ p.2.width ≤ 32 ∧
      (st0.2 p.1).len ≤ p.2.capacity ∧ (st0.2 p.1).Fits p.2.width) :
    ∃ s trace, Core.Runs {} trace s ∧
      (∀ p ∈ l, CollectionArrayRep p.2 (st0.2 p.1) s) ∧
      (∀ p ∈ l, ∀ i, i < p.2.capacity → ∀ k, k < 8 →
        s.handle (hd p.2.owner i k) =
          some ⟨⟨p.2.owner, p.2.cellBase i + k⟩, .exclusive⟩) ∧
      s.OwnersValid ∧ s.ReferencesLive ∧ s.ViewsCompatible := by
  obtain ⟨s, trace, hruns, -, -, -, hreps, hhandles, -, hown, hlive,
    hcompat⟩ := build_initial_state st0 hd hhd_inj hnodup hgood
  exact ⟨s, trace, hruns, hreps, hhandles, hown, hlive, hcompat⟩

/-! ## Loop/carried update folds and list evaluation congruence -/

theorem arrExpr_eval_congr_vars {vars : List Nat} {e : ArrExpr}
    (hAv : ∀ v ∈ vars, e.avoidsVar v = true)
    {env1 env2 : Env} {aenv : ArrEnv}
    (hEq : ∀ k, k ∉ vars → env1 k = env2 k) :
    e.eval (env1, aenv) = e.eval (env2, aenv) := by
  induction vars generalizing env1 env2 with
  | nil =>
    have hE : env1 = env2 := funext fun k => hEq k (by simp)
    rw [hE]
  | cons v vs ih =>
    have hAvV : e.avoidsVar v = true := hAv v List.mem_cons_self
    let envMid : Env := fun k => if k = v then env2 k else env1 k
    have h1 : e.eval (env1, aenv) = e.eval (envMid, aenv) :=
      arrTerm_eval_congr_var.arrExpr_eval_congr_var hAvV
        (fun k hk => by simp [envMid, hk])
    have h2 : e.eval (envMid, aenv) = e.eval (env2, aenv) :=
      ih (fun x hx => hAv x (List.mem_cons_of_mem v hx)) (fun k hk => by
        by_cases hkv : k = v
        · subst hkv; simp [envMid]
        · simp [envMid, hkv, hEq k (by simp [List.mem_cons, hkv, hk])])
    exact h1.trans h2

theorem arrExpr_eval_congr_arrs {arrs : List Nat} {e : ArrExpr}
    (hAv : ∀ a ∈ arrs, e.avoidsArr a = true)
    {env : Env} {ae1 ae2 : ArrEnv}
    (hEq : ∀ k, k ∉ arrs → ae1 k = ae2 k) :
    e.eval (env, ae1) = e.eval (env, ae2) := by
  induction arrs generalizing ae1 ae2 with
  | nil =>
    have hE : ae1 = ae2 := funext fun k => hEq k (by simp)
    rw [hE]
  | cons a as ih =>
    have hAvA : e.avoidsArr a = true := hAv a List.mem_cons_self
    let aeMid : ArrEnv := fun k => if k = a then ae2 k else ae1 k
    have h1 : e.eval (env, ae1) = e.eval (env, aeMid) :=
      arrTerm_eval_congr_arr.arrExpr_eval_congr_arr hAvA
        (fun k hk => by simp [aeMid, hk])
    have h2 : e.eval (env, aeMid) = e.eval (env, ae2) :=
      ih (fun x hx => hAv x (List.mem_cons_of_mem a hx)) (fun k hk => by
        by_cases hka : k = a
        · subst hka; simp [aeMid]
        · simp [aeMid, hka, hEq k (by simp [List.mem_cons, hka, hk])])
    exact h1.trans h2

theorem arrExpr_eval_congr_both (e : ArrExpr) (vars arrs : List Nat)
    (env1 env2 : Env) (ae1 ae2 : ArrEnv)
    (hAvV : ∀ v ∈ vars, e.avoidsVar v = true)
    (hAvA : ∀ a ∈ arrs, e.avoidsArr a = true)
    (hEqV : ∀ k, k ∉ vars → env1 k = env2 k)
    (hEqA : ∀ k, k ∉ arrs → ae1 k = ae2 k) :
    e.eval (env1, ae1) = e.eval (env2, ae2) :=
  (arrExpr_eval_congr_vars hAvV hEqV).trans (arrExpr_eval_congr_arrs hAvA hEqA)

/-- Logical array environment after applying array updates `R` (first match
wins) to original environment `orig`. -/
def arrUpdatesLogical (orig : ArrEnv) (R : List (Nat × Nat)) : ArrEnv :=
  fun id => match R.find? (fun p => p.1 == id) with
    | some (_, src) => orig src
    | none => orig id

theorem applyArrEnvUpdates_eq_logical (L : List (Nat × Nat)) (aenv : ArrEnv) :
    applyArrEnvUpdates L aenv = arrUpdatesLogical aenv L := by
  funext id
  rfl

theorem arrUpdatesLogical_append_single {orig : ArrEnv} {R : List (Nat × Nat)}
    {d src : Nat} (hdR : ∀ p ∈ R, p.1 ≠ d) :
    arrUpdatesLogical orig (R ++ [(d, src)]) =
      updateArrEnv (arrUpdatesLogical orig R) d (orig src) := by
  funext id
  by_cases hid : id = d
  · rw [hid]
    have hfindNone : R.find? (fun p => p.1 == d) = none := by
      cases hf : R.find? (fun p => p.1 == d) with
      | none => rfl
      | some p =>
        exfalso
        have h1 := List.find?_some hf
        have h2 : p.1 = d := beq_iff_eq.mp h1
        exact hdR p (List.mem_of_find?_eq_some hf) h2
    simp [arrUpdatesLogical, List.find?_append, hfindNone, updateArrEnv]
  · simp only [arrUpdatesLogical, updateArrEnv, ite_eq_right hid]
    cases hf : R.find? (fun p => p.1 == id) with
    | some p => simp [List.find?_append, hf]
    | none => simp [List.find?_append, hf, beq_eq_false_iff_ne.mpr (Ne.symm hid)]

theorem copyUpdates_trace {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat}
    (halloc : AllocMapValid allocOf widths bound)
    (envU : Env) (orig : ArrEnv) :
    ∀ {L R : List (Nat × Nat)} {s : Core.State},
      ((R ++ L).map Prod.fst).Nodup →
      (∀ p ∈ L, ∀ {a}, allocOf p.1 = some a → (orig p.2).len ≤ a.capacity) →
      (∀ p ∈ L, ∀ {a}, allocOf p.1 = some a →
        ∀ j, j < (orig p.2).len → fitsWidth a.width ((orig p.2).data j)) →
      CollectionReps allocOf (envU, arrUpdatesLogical orig R) s →
      CellHandlesReady allocOf s →
      ∃ s' trace, Core.Runs s trace s' ∧
        CollectionReps allocOf (envU, arrUpdatesLogical orig (R ++ L)) s' ∧
        CellHandlesReady allocOf s' := by
  intro L
  induction L with
  | nil =>
    intro R s _ _ _ hrep hready
    refine ⟨s, [], .nil, ?_, hready⟩
    rwa [List.append_nil]
  | cons p L ih =>
    intro R s hnodup hcap hfit hrep hready
    obtain ⟨d, src⟩ := p
    have hdR : ∀ q ∈ R, q.1 ≠ d := by
      have hdisj : ∀ a ∈ R.map Prod.fst, ∀ b ∈ ((d, src) :: L).map Prod.fst, a ≠ b := by
        have h := hnodup
        rw [List.map_append] at h
        exact (List.nodup_append.mp h).2.2
      intro q hq
      exact hdisj q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) d
        (List.mem_map.mpr ⟨(d, src), List.mem_cons_self, rfl⟩)
    have heqLog : arrUpdatesLogical orig (R ++ [(d, src)]) =
        updateArrEnv (arrUpdatesLogical orig R) d (orig src) :=
      arrUpdatesLogical_append_single hdR
    obtain ⟨s1, trace1, hr1, hrep1, hready1⟩ :
        ∃ s' trace, Core.Runs s trace s' ∧
          CollectionReps allocOf (envU, arrUpdatesLogical orig (R ++ [(d, src)])) s' ∧
          CellHandlesReady allocOf s' := by
      cases haD : allocOf d with
      | none =>
        refine ⟨s, [], .nil, ?_, hready⟩
        intro id b hid
        have hidne : id ≠ d := by
          rintro rfl
          rw [haD] at hid
          cases hid
        have heqId : arrUpdatesLogical orig (R ++ [(d, src)]) id =
            arrUpdatesLogical orig R id := by
          rw [heqLog]
          simp [updateArrEnv, hidne]
        show CollectionArrayRep b (arrUpdatesLogical orig (R ++ [(d, src)]) id) s
        rw [heqId]
        exact hrep id b hid
      | some a =>
        have hrepD := hrep d a haD
        obtain ⟨hd, hhd⟩ := exists_handle_family
          (fun ci hci k hk => hready d a haD ci hci k hk)
        obtain ⟨s1, trace1, hr1, rfl, hrepw, -, -⟩ := writeCellsFrom_runs
          (a := a)
          (vals := fun k => if k < (orig src).len then (orig src).data k else 0)
          (n := a.capacity) (start := 0)
          hrepD.zeroExtend (by show 0 + a.capacity ≤ a.capacity; omega)
          (fun i _ _ => by
            by_cases hin : i < (orig src).len
            · simp only [ite_eq_left hin]
              exact hfit (d, src) List.mem_cons_self haD i hin
            · simp only [ite_eq_right hin]
              exact Nat.pow_pos (by decide))
          (fun ci hci k hk => (hhd ci hci k hk).1)
          (fun ci hci k hk => (hhd ci hci k hk).2)
        have hdstRep : CollectionArrayRep a (orig src)
            (writeCellsFrom a
              (fun k => if k < (orig src).len then (orig src).data k else 0)
              s 0 a.capacity) :=
          hrepw.of_writtenArr_full rfl rfl (hcap (d, src) List.mem_cons_self haD)
            (fun j hj => by
              show (orig src).data j =
                (if j < (orig src).len then (orig src).data j else 0)
              rw [ite_eq_left hj])
            (fun j hjge _ => by
              show (if j < (orig src).len then (orig src).data j else 0) = 0
              rw [ite_eq_right (by omega)])
            (fun j hj => hfit (d, src) List.mem_cons_self haD j hj)
        refine ⟨_, trace1, hr1, ?_,
          CellHandlesReady.of_handles_views_eq
            (writeCellsFrom_handles a _) (writeCellsFrom_views a _) hready⟩
        intro id b hid
        by_cases hidd : id = d
        · rw [hidd]
          have hba : b = a := Option.some.inj (hid.symm.trans ((congrArg allocOf hidd).trans haD))
          rw [hba]
          have heqId : arrUpdatesLogical orig (R ++ [(d, src)]) d = orig src := by
            rw [heqLog]
            simp [updateArrEnv]
          show CollectionArrayRep a (arrUpdatesLogical orig (R ++ [(d, src)]) d) _
          rw [heqId]
          exact hdstRep
        · have hframe : CollectionArrayRep b (arrUpdatesLogical orig R id)
              (writeCellsFrom a
                (fun k => if k < (orig src).len then (orig src).data k else 0)
                s 0 a.capacity) :=
            writeCellsFrom_frame_other
              (halloc.nonoverlap haD hid (Ne.symm hidd)) (hrep id b hid)
              (by omega)
          have heqId : arrUpdatesLogical orig (R ++ [(d, src)]) id =
              arrUpdatesLogical orig R id := by
            rw [heqLog]
            simp [updateArrEnv, hidd]
          show CollectionArrayRep b (arrUpdatesLogical orig (R ++ [(d, src)]) id) _
          rw [heqId]
          exact hframe
    have hnodup' : (((R ++ [(d, src)]) ++ L).map Prod.fst).Nodup := by
      have heq : (R ++ [(d, src)]) ++ L = R ++ (d, src) :: L := by
        simp [List.append_assoc]
      rw [heq]
      exact hnodup
    obtain ⟨s', trace2, hr2, hrep2, hready2⟩ := ih (R := R ++ [(d, src)])
      (s := s1) hnodup'
      (fun p hp => hcap p (List.mem_cons_of_mem _ hp))
      (fun p hp => hfit p (List.mem_cons_of_mem _ hp)) hrep1 hready1
    refine ⟨s', trace1 ++ trace2, hr1.append hr2, ?_, hready2⟩
    have heq : (R ++ [(d, src)]) ++ L = R ++ (d, src) :: L := by
      simp [List.append_assoc]
    rwa [heq] at hrep2

theorem copyFold_trace {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat}
    (halloc : AllocMapValid allocOf widths bound)
    (st : ArrState) :
    ∀ (L : List (Nat × Nat)) (aenv0 : ArrEnv) (s : Core.State),
      (∀ p ∈ L, ∀ {a}, allocOf p.1 = some a → (st.2 p.2).len ≤ a.capacity) →
      (∀ p ∈ L, ∀ {a}, allocOf p.1 = some a →
        ∀ j, j < (st.2 p.2).len → fitsWidth a.width ((st.2 p.2).data j)) →
      CollectionReps allocOf (st.1, aenv0) s →
      CellHandlesReady allocOf s →
      ∃ s' trace, Core.Runs s trace s' ∧
        CollectionReps allocOf
          (st.1, L.foldl (fun ae (id, src) => updateArrEnv ae id (st.2 src)) aenv0) s' ∧
        CellHandlesReady allocOf s' := by
  intro L
  induction L with
  | nil =>
    intro aenv0 s _ _ hrep hready
    exact ⟨s, [], .nil, hrep, hready⟩
  | cons p L ih =>
    intro aenv0 s hcap hfit hrep hready
    obtain ⟨d, src⟩ := p
    obtain ⟨s1, trace1, hr1, hrep1, hready1⟩ :
        ∃ s' trace, Core.Runs s trace s' ∧
          CollectionReps allocOf (st.1, updateArrEnv aenv0 d (st.2 src)) s' ∧
          CellHandlesReady allocOf s' := by
      cases haD : allocOf d with
      | none =>
        refine ⟨s, [], .nil, ?_, hready⟩
        intro id b hid
        have hidne : id ≠ d := by
          rintro rfl
          rw [haD] at hid
          cases hid
        show CollectionArrayRep b (updateArrEnv aenv0 d (st.2 src) id) s
        simp only [updateArrEnv, ite_eq_right hidne]
        exact hrep id b hid
      | some a =>
        have hrepD := hrep d a haD
        obtain ⟨hd, hhd⟩ := exists_handle_family
          (fun ci hci k hk => hready d a haD ci hci k hk)
        obtain ⟨s1, trace1, hr1, rfl, hrepw, -, -⟩ := writeCellsFrom_runs
          (a := a)
          (vals := fun k => if k < (st.2 src).len then (st.2 src).data k else 0)
          (n := a.capacity) (start := 0)
          hrepD.zeroExtend (by show 0 + a.capacity ≤ a.capacity; omega)
          (fun i _ _ => by
            by_cases hin : i < (st.2 src).len
            · simp only [ite_eq_left hin]
              exact hfit (d, src) List.mem_cons_self haD i hin
            · simp only [ite_eq_right hin]
              exact Nat.pow_pos (by decide))
          (fun ci hci k hk => (hhd ci hci k hk).1)
          (fun ci hci k hk => (hhd ci hci k hk).2)
        have hdstRep : CollectionArrayRep a (st.2 src)
            (writeCellsFrom a
              (fun k => if k < (st.2 src).len then (st.2 src).data k else 0)
              s 0 a.capacity) :=
          hrepw.of_writtenArr_full rfl rfl (hcap (d, src) List.mem_cons_self haD)
            (fun j hj => by
              show (st.2 src).data j =
                (if j < (st.2 src).len then (st.2 src).data j else 0)
              rw [ite_eq_left hj])
            (fun j hjge _ => by
              show (if j < (st.2 src).len then (st.2 src).data j else 0) = 0
              rw [ite_eq_right (by omega)])
            (fun j hj => hfit (d, src) List.mem_cons_self haD j hj)
        refine ⟨_, trace1, hr1, ?_,
          CellHandlesReady.of_handles_views_eq
            (writeCellsFrom_handles a _) (writeCellsFrom_views a _) hready⟩
        intro id b hid
        by_cases hidd : id = d
        · rw [hidd]
          have hba : b = a := Option.some.inj (hid.symm.trans ((congrArg allocOf hidd).trans haD))
          rw [hba]
          show CollectionArrayRep a (updateArrEnv aenv0 d (st.2 src) d) _
          simp only [updateArrEnv, ↓reduceIte]
          exact hdstRep
        · have hframe : CollectionArrayRep b (aenv0 id)
              (writeCellsFrom a
                (fun k => if k < (st.2 src).len then (st.2 src).data k else 0)
                s 0 a.capacity) :=
            writeCellsFrom_frame_other
              (halloc.nonoverlap haD hid (Ne.symm hidd)) (hrep id b hid)
              (by omega)
          show CollectionArrayRep b (updateArrEnv aenv0 d (st.2 src) id) _
          simp only [updateArrEnv, ite_eq_right hidd]
          exact hframe
    obtain ⟨s', trace2, hr2, hrep2, hready2⟩ := ih
      (updateArrEnv aenv0 d (st.2 src)) s1
      (fun p hp => hcap p (List.mem_cons_of_mem _ hp))
      (fun p hp => hfit p (List.mem_cons_of_mem _ hp)) hrep1 hready1
    exact ⟨s', trace1 ++ trace2, hr1.append hr2, hrep2, hready2⟩

theorem restoreFold_trace {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat}
    (halloc : AllocMapValid allocOf widths bound)
    (st : ArrState) :
    ∀ (R : List Nat) (aenv0 : ArrEnv) (s : Core.State),
      (∀ id ∈ R, ∀ {a}, allocOf id = some a → (st.2 id).len ≤ a.capacity) →
      (∀ id ∈ R, ∀ {a}, allocOf id = some a →
        ∀ j, j < (st.2 id).len → fitsWidth a.width ((st.2 id).data j)) →
      CollectionReps allocOf (st.1, aenv0) s →
      CellHandlesReady allocOf s →
      ∃ s' trace, Core.Runs s trace s' ∧
        CollectionReps allocOf
          (st.1, fun id => if id ∈ R then st.2 id else aenv0 id) s' ∧
        CellHandlesReady allocOf s' := by
  intro R
  induction R with
  | nil =>
    intro aenv0 s _ _ hrep hready
    refine ⟨s, [], .nil, ?_, hready⟩
    intro id b hid
    simpa using hrep id b hid
  | cons d R ih =>
    intro aenv0 s hcap hfit hrep hready
    obtain ⟨s1, trace1, hr1, hrep1, hready1⟩ :
        ∃ s' trace, Core.Runs s trace s' ∧
          CollectionReps allocOf (st.1, updateArrEnv aenv0 d (st.2 d)) s' ∧
          CellHandlesReady allocOf s' := by
      cases haD : allocOf d with
      | none =>
        refine ⟨s, [], .nil, ?_, hready⟩
        intro id b hid
        have hidne : id ≠ d := by
          rintro rfl
          rw [haD] at hid
          cases hid
        show CollectionArrayRep b (updateArrEnv aenv0 d (st.2 d) id) s
        simp only [updateArrEnv, ite_eq_right hidne]
        exact hrep id b hid
      | some a =>
        have hrepD := hrep d a haD
        obtain ⟨hd, hhd⟩ := exists_handle_family
          (fun ci hci k hk => hready d a haD ci hci k hk)
        obtain ⟨s1, trace1, hr1, rfl, hrepw, -, -⟩ := writeCellsFrom_runs
          (a := a)
          (vals := fun k => if k < (st.2 d).len then (st.2 d).data k else 0)
          (n := a.capacity) (start := 0)
          hrepD.zeroExtend (by show 0 + a.capacity ≤ a.capacity; omega)
          (fun i _ _ => by
            by_cases hin : i < (st.2 d).len
            · simp only [ite_eq_left hin]
              exact hfit d List.mem_cons_self haD i hin
            · simp only [ite_eq_right hin]
              exact Nat.pow_pos (by decide))
          (fun ci hci k hk => (hhd ci hci k hk).1)
          (fun ci hci k hk => (hhd ci hci k hk).2)
        have hdstRep : CollectionArrayRep a (st.2 d)
            (writeCellsFrom a
              (fun k => if k < (st.2 d).len then (st.2 d).data k else 0)
              s 0 a.capacity) :=
          hrepw.of_writtenArr_full rfl rfl (hcap d List.mem_cons_self haD)
            (fun j hj => by
              show (st.2 d).data j =
                (if j < (st.2 d).len then (st.2 d).data j else 0)
              rw [ite_eq_left hj])
            (fun j hjge _ => by
              show (if j < (st.2 d).len then (st.2 d).data j else 0) = 0
              rw [ite_eq_right (by omega)])
            (fun j hj => hfit d List.mem_cons_self haD j hj)
        refine ⟨_, trace1, hr1, ?_,
          CellHandlesReady.of_handles_views_eq
            (writeCellsFrom_handles a _) (writeCellsFrom_views a _) hready⟩
        intro id b hid
        by_cases hidd : id = d
        · rw [hidd]
          have hba : b = a := Option.some.inj (hid.symm.trans ((congrArg allocOf hidd).trans haD))
          rw [hba]
          show CollectionArrayRep a (updateArrEnv aenv0 d (st.2 d) d) _
          simp only [updateArrEnv, ↓reduceIte]
          exact hdstRep
        · have hframe : CollectionArrayRep b (aenv0 id)
              (writeCellsFrom a
                (fun k => if k < (st.2 d).len then (st.2 d).data k else 0)
                s 0 a.capacity) :=
            writeCellsFrom_frame_other
              (halloc.nonoverlap haD hid (Ne.symm hidd)) (hrep id b hid)
              (by omega)
          show CollectionArrayRep b (updateArrEnv aenv0 d (st.2 d) id) _
          simp only [updateArrEnv, ite_eq_right hidd]
          exact hframe
    obtain ⟨s', trace2, hr2, hrep2, hready2⟩ := ih
      (updateArrEnv aenv0 d (st.2 d)) s1
      (fun id hid => hcap id (List.mem_cons_of_mem _ hid))
      (fun id hid => hfit id (List.mem_cons_of_mem _ hid)) hrep1 hready1
    refine ⟨s', trace1 ++ trace2, hr1.append hr2, ?_, hready2⟩
    intro id b hid
    have heqId : (fun x => if x ∈ d :: R then st.2 x else aenv0 x) =
        (fun x => if x ∈ R then st.2 x else updateArrEnv aenv0 d (st.2 d) x) := by
      funext x
      by_cases hxR : x ∈ R
      · simp [hxR]
      · by_cases hxd : x = d
        · subst hxd
          simp [hxR, updateArrEnv]
        · simp [hxR, hxd, updateArrEnv]
    have h := hrep2 id b hid
    have hIdEq := congrFun heqId id
    show CollectionArrayRep b
      ((fun x => if x ∈ d :: R then st.2 x else aenv0 x) id) s'
    simp only [hIdEq]
    exact h

/-! ## Loop composition keys -/

theorem whileLoop_byte_trace {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat}
    (halloc : AllocMapValid allocOf widths bound)
    {facts : List ArrProp} {guard : ArrProp} {invs : List ArrProp}
    {measure : ArrExpr} {body : ArrFlow} {updates : List (Nat × ArrExpr)}
    {arrUpdates : List (Nat × Nat)} {outBody : Option (List ArrProp)}
    (hDec : guard.isDecidable = true)
    (hMeasV : ∀ v ∈ body.assignedVars, measure.avoidsVar v = true)
    (hMeasA : ∀ a ∈ body.assignedArrs, measure.avoidsArr a = true)
    (hSafe : ∀ inv ∈ invs, safeLoopSubst updates inv = true)
    (_hInit : ∀ inv ∈ invs, proveArrPoint facts inv = true)
    (hPres : ∀ outB, outBody = some outB →
      (∀ inv ∈ invs, proveArrPoint outB (substLoopProp updates arrUpdates inv) = true) ∧
      proveArrPoint outB (.lt (substLoopExpr updates arrUpdates measure) measure) = true)
    (hScalarFit : ∀ st, WellTypedArrState widths st →
      (∀ outB, outBody = some outB → ∀ f ∈ outB, f.Holds st) →
      (∃ outB, outBody = some outB) →
      ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ updates → ∀ bits,
        widths.scalarBits id = some bits → e.fitsOn widths st bits)
    (hArrEq : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates → ∀ bits,
      widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
    (hCapUpdates : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates →
      ∀ st : ArrState, WellTypedArrState widths st →
      ∀ {a}, allocOf dst = some a → (st.2 src).len ≤ a.capacity)
    (hArrNodup : (arrUpdates.map Prod.fst).Nodup)
    (fuel : Nat)
    (hBodyRealizes : ∀ (st : ArrState) (s : Core.State) (st' : ArrState)
      (result : Option Nat),
      (∀ f ∈ (guard :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)),
        f.Holds st) →
      WellTypedArrState widths st → CollectionReps allocOf st s →
      CellHandlesReady allocOf s →
      body.runAux fuel st = some (st', result) →
      ∃ s' trace, Core.Runs s trace s' ∧ CollectionReps allocOf st' s' ∧
        CellHandlesReady allocOf s' ∧ WellTypedArrState widths st')
    (hBodySafe : ∀ (st : ArrState),
      (∀ f ∈ (guard :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)),
        f.Holds st) →
      body.runAux fuel st ≠ none ∧
      (∀ st', body.runAux fuel st = some (st', none) →
        ∃ outB, outBody = some outB ∧ ∀ f ∈ outB, f.Holds st')) :
    ∀ (steps : Nat) (stCur : ArrState) (sCur : Core.State) (st' : ArrState)
      (result : Option Nat),
      (∀ inv ∈ invs, inv.Holds stCur) →
      (∀ f ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
        (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts),
        f.Holds stCur) →
      WellTypedArrState widths stCur → CollectionReps allocOf stCur sCur →
      CellHandlesReady allocOf sCur → measure.eval stCur < steps →
      runArrWhile guard (body.runAux fuel) updates arrUpdates steps stCur =
        some (st', result) →
      ∃ s' trace, Core.Runs sCur trace s' ∧ CollectionReps allocOf st' s' ∧
        CellHandlesReady allocOf s' ∧ WellTypedArrState widths st' ∧
        (result = none →
          (∀ inv ∈ invs, inv.Holds st') ∧
          (∀ f ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts),
            f.Holds st') ∧ ¬ guard.Holds st') := by
  intro steps
  induction steps with
  | zero =>
    intro stCur sCur st' result _ _ _ _ _ hMeas _
    exact absurd hMeas (Nat.not_lt_zero _)
  | succ steps ih =>
    intro stCur sCur st' result hInvs hFr hTyped hRep hReady hMeas hRun
    by_cases hG : guard.evalBool stCur = true
    · have hGuard : guard.Holds stCur :=
        (ArrProp.evalBool_eq_true_iff guard stCur hDec).mp hG
      have hBodyValid : ∀ f ∈ (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)),
          f.Holds stCur := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf1
        · exact hGuard
        · rcases List.mem_append.mp hf1 with hI | hF
          · exact hInvs f hI
          · exact hFr f hF
      cases hRunB : body.runAux fuel stCur with
      | none => exact False.elim ((hBodySafe stCur hBodyValid).1 hRunB)
      | some p =>
        rcases p with ⟨stBody, rB⟩
        obtain ⟨sBody, traceB, hrunsB, hrepB, hreadyB, htypedB⟩ :=
          hBodyRealizes stCur sCur stBody rB hBodyValid hTyped hRep hReady
            hRunB
        cases rB with
        | some v =>
          have hEq : (stBody, some v) = (st', result) := by
            simpa [runArrWhile, hG, hRunB] using hRun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨sBody, traceB, hrunsB, hrepB, hreadyB, htypedB,
            fun h => by cases h⟩
        | none =>
          obtain ⟨outB, hOB, hOutB⟩ :=
            (hBodySafe stCur hBodyValid).2 stBody hRunB
          obtain ⟨hVB, hAB⟩ := ArrFlow.runAux_preserves_unassigned fuel stCur
            stBody none body hRunB
          have htypedNext : WellTypedArrState widths
              (applyArrScalarUpdates updates stBody,
                applyArrEnvUpdates arrUpdates stBody.2) := by
            have h1 := applyArrScalarUpdates_preserves_wellTyped widths updates
              stBody htypedB
              (hScalarFit stBody htypedB (fun oB hEq => by
                have : oB = outB := Option.some.inj (hEq.symm.trans hOB)
                subst this
                exact hOutB) ⟨outB, hOB⟩)
            have h2 := applyArrEnvUpdates_preserves_wellTyped widths arrUpdates
              stBody htypedB hArrEq
            exact ⟨h1.1, h2.2⟩
          have hInvsNext : ∀ inv ∈ invs, inv.Holds
              (applyArrScalarUpdates updates stBody,
                applyArrEnvUpdates arrUpdates stBody.2) := by
            intro inv hInv
            have hPrv := proveArrPoint_sound outB _ stBody
              ((hPres outB hOB).1 inv hInv) hOutB
            exact (substLoopProp_holds updates arrUpdates inv stBody
              (hSafe inv hInv)).mp hPrv
          have hFrNext : ∀ f ∈ filterArrAvoidsArrs
              (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts),
              f.Holds (applyArrScalarUpdates updates stBody,
                applyArrEnvUpdates arrUpdates stBody.2) := by
            intro f hf
            have hAvA : ((body.assignedArrs ++ arrUpdates.map Prod.fst).all
                (fun a => f.avoidsArr a)) = true :=
              (List.mem_filter.mp hf).2
            have hAvV : ((body.assignedVars ++ updates.map Prod.fst).all
                (fun v => f.avoidsVar v)) = true :=
              (List.mem_filter.mp (List.mem_filter.mp hf).1).2
            have hEqV : ∀ v, v ∉ (body.assignedVars ++ updates.map Prod.fst) →
                stCur.1 v =
                  (applyArrScalarUpdates updates stBody,
                    applyArrEnvUpdates arrUpdates stBody.2).1 v := by
              intro v hv
              have hvB : v ∉ body.assignedVars :=
                fun h => hv (List.mem_append_left _ h)
              have hvU : v ∉ updates.map Prod.fst :=
                fun h => hv (List.mem_append_right _ h)
              exact (hVB v hvB).trans
                (applyArrScalarUpdates_eq_of_not_mem updates stBody v hvU).symm
            have hEqA : ∀ a, a ∉ (body.assignedArrs ++ arrUpdates.map Prod.fst) →
                stCur.2 a =
                  (applyArrScalarUpdates updates stBody,
                    applyArrEnvUpdates arrUpdates stBody.2).2 a := by
              intro a ha
              have haB : a ∉ body.assignedArrs :=
                fun h => ha (List.mem_append_left _ h)
              have haU : a ∉ arrUpdates.map Prod.fst :=
                fun h => ha (List.mem_append_right _ h)
              exact (hAB a haB).trans
                (applyArrEnvUpdates_eq_of_not_mem arrUpdates stBody.2 a haU).symm
            have h1 : f.Holds (stCur.1,
                (applyArrScalarUpdates updates stBody,
                  applyArrEnvUpdates arrUpdates stBody.2).2) :=
              filterArrAvoidsArrs_holds (facts := [f])
                (arrs := body.assignedArrs ++ arrUpdates.map Prod.fst)
                (env := stCur.1) (ae1 := stCur.2)
                (ae2 := (applyArrScalarUpdates updates stBody,
                  applyArrEnvUpdates arrUpdates stBody.2).2)
                (fun g hg => by
                  simp only [List.mem_singleton] at hg
                  subst hg
                  exact hFr _ hf)
                hEqA f (List.mem_filter.mpr ⟨List.mem_singleton_self f, hAvA⟩)
            exact filterArrAvoidsVars_holds (facts := [f])
              (vars := body.assignedVars ++ updates.map Prod.fst)
              (env1 := stCur.1)
              (env2 := (applyArrScalarUpdates updates stBody,
                applyArrEnvUpdates arrUpdates stBody.2).1)
              (aenv := (applyArrScalarUpdates updates stBody,
                applyArrEnvUpdates arrUpdates stBody.2).2)
              (fun g hg => by
                simp only [List.mem_singleton] at hg
                subst hg
                exact h1)
              hEqV f (List.mem_filter.mpr ⟨List.mem_singleton_self f, hAvV⟩)
          have hMeasBody : measure.eval stBody = measure.eval stCur :=
            (arrExpr_eval_congr_both measure body.assignedVars body.assignedArrs
              stCur.1 stBody.1 stCur.2 stBody.2 hMeasV hMeasA
              (fun v hv => hVB v hv) (fun a ha => hAB a ha)).symm
          have hMeasNext : measure.eval
              (applyArrScalarUpdates updates stBody,
                applyArrEnvUpdates arrUpdates stBody.2) < steps := by
            have hlt : (substLoopExpr updates arrUpdates measure).eval stBody <
                measure.eval stBody :=
              proveArrPoint_sound outB _ stBody (hPres outB hOB).2 hOutB
            rw [substLoopExpr_eval] at hlt
            omega
          obtain ⟨sNext, traceU, hrunsU, hrepNext, hreadyNext⟩ :=
            copyUpdates_trace halloc (applyArrScalarUpdates updates stBody)
              stBody.2 (R := []) (L := arrUpdates) (s := sBody)
              (by simpa using hArrNodup)
              (fun p hp a ha => by
                cases hp' : allocOf p.2 with
                | none => exact hCapUpdates p.1 p.2 hp stBody htypedB ha
                | some aSrc =>
                  have h1 : (stBody.2 p.2).len ≤ aSrc.capacity :=
                    (hrepB p.2 aSrc hp').len_le_capacity
                  have e1 := halloc.capacity_eq hp'
                  have e2 := halloc.capacity_eq ha
                  omega)
              (fun p hp a ha j hj =>
                htypedB.2 p.2 a.width j
                  (hArrEq p.1 p.2 hp a.width (halloc.width_eq ha)) hj)
              (fun id a ha => hrepB id a ha)
              hreadyB
          have hrepNext' : CollectionReps allocOf
              (applyArrScalarUpdates updates stBody,
                applyArrEnvUpdates arrUpdates stBody.2) sNext := by
            rw [applyArrEnvUpdates_eq_logical]
            exact hrepNext
          have hRunNext : runArrWhile guard (body.runAux fuel) updates arrUpdates
              steps (applyArrScalarUpdates updates stBody,
                applyArrEnvUpdates arrUpdates stBody.2) = some (st', result) := by
            simpa [runArrWhile, hG, hRunB] using hRun
          obtain ⟨s', traceR, hrunsR, hrep', hready', htyped', hExit⟩ :=
            ih _ _ _ _ hInvsNext hFrNext htypedNext hrepNext' hreadyNext
              hMeasNext hRunNext
          exact ⟨s', (traceB ++ traceU) ++ traceR,
            (hrunsB.append hrunsU).append hrunsR, hrep', hready', htyped',
            hExit⟩
    · simp only [runArrWhile, hG, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hRun
      obtain ⟨rfl, rfl⟩ := hRun
      exact ⟨sCur, [], .nil, hRep, hReady, hTyped,
        fun _ => ⟨hInvs, hFr,
          fun hg => hG ((ArrProp.evalBool_eq_true_iff guard stCur hDec).mpr hg)⟩⟩

theorem forRange_byte_trace {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat}
    (halloc : AllocMapValid allocOf widths bound)
    {facts : List ArrProp} {idx : Nat} {lo hi : ArrExpr} {invs : List ArrProp}
    {body : ArrFlow} {updates : List (Nat × ArrExpr)}
    {arrUpdates : List (Nat × Nat)} {outBody : Option (List ArrProp)}
    (hIdxNotInBody : idx ∉ body.assignedVars)
    (hLoAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst),
      lo.avoidsVar v = true)
    (hHiAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst),
      hi.avoidsVar v = true)
    (hLoAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst,
      lo.avoidsArr a = true)
    (hHiAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst,
      hi.avoidsArr a = true)
    (hSafeInvs : ∀ inv ∈ invs,
      safeLoopSubst ((idx, .add (.var idx) (.const 1)) :: updates) inv = true)
    (hPres : ∀ outB, outBody = some outB →
      ∀ inv ∈ invs, proveArrPoint outB
        (substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates
          inv) = true)
    (hScalarFit : ∀ st, WellTypedArrState widths st →
      (∀ outB, outBody = some outB → ∀ f ∈ outB, f.Holds st) →
      (∃ outB, outBody = some outB) →
      ∀ (id : Nat) (e : ArrExpr),
        (id, e) ∈ ((idx, .add (.var idx) (.const 1)) :: updates) → ∀ bits,
        widths.scalarBits id = some bits → e.fitsOn widths st bits)
    (hArrEq : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates → ∀ bits,
      widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
    (hCapUpdates : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates →
      ∀ st : ArrState, WellTypedArrState widths st →
      ∀ {a}, allocOf dst = some a → (st.2 src).len ≤ a.capacity)
    (hArrNodup : (arrUpdates.map Prod.fst).Nodup)
    (fuel : Nat)
    (hBodyRealizes : ∀ (st : ArrState) (s : Core.State) (st' : ArrState)
      (result : Option Nat),
      (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst))
            facts)), f.Holds st) →
      WellTypedArrState widths st → CollectionReps allocOf st s →
      CellHandlesReady allocOf s →
      body.runAux fuel st = some (st', result) →
      ∃ s' trace, Core.Runs s trace s' ∧ CollectionReps allocOf st' s' ∧
        CellHandlesReady allocOf s' ∧ WellTypedArrState widths st')
    (hBodySafe : ∀ (st : ArrState),
      (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst))
            facts)), f.Holds st) →
      body.runAux fuel st ≠ none ∧
      (∀ st', body.runAux fuel st = some (st', none) →
        ∃ outB, outBody = some outB ∧ ∀ f ∈ outB, f.Holds st')) :
    ∀ (steps loVal hiVal : Nat) (stCur : ArrState) (sCur : Core.State)
      (st' : ArrState) (result : Option Nat),
      stCur.1 idx + steps = hiVal →
      lo.eval stCur = loVal → hi.eval stCur = hiVal → loVal ≤ stCur.1 idx →
      (∀ inv ∈ invs, inv.Holds stCur) →
      (∀ f ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
        (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst))
          facts), f.Holds stCur) →
      WellTypedArrState widths stCur → CollectionReps allocOf stCur sCur →
      CellHandlesReady allocOf sCur →
      runArrFor idx (body.runAux fuel) updates arrUpdates steps stCur =
        some (st', result) →
      ∃ s' trace, Core.Runs sCur trace s' ∧ CollectionReps allocOf st' s' ∧
        CellHandlesReady allocOf s' ∧ WellTypedArrState widths st' ∧
        (result = none →
          (∀ inv ∈ invs, inv.Holds st') ∧
          (∀ f ∈ filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst))
              facts), f.Holds st') ∧ st'.1 idx = hiVal) := by
  intro steps
  induction steps with
  | zero =>
    intro loVal hiVal stCur sCur st' result hIdxEq _ _ _ hInvs hFr hTyped hRep
      hReady hRun
    simp only [runArrFor, Option.some.injEq, Prod.mk.injEq] at hRun
    obtain ⟨rfl, rfl⟩ := hRun
    exact ⟨sCur, [], .nil, hRep, hReady, hTyped,
      fun _ => ⟨hInvs, hFr, by omega⟩⟩
  | succ steps ih =>
    intro loVal hiVal stCur sCur st' result hIdxEq hLoEq hHiEq hLoLe hInvs hFr
      hTyped hRep hReady hRun
    have hBodyValid : ∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
        filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst))
            facts)), f.Holds stCur := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf1
      · simp only [ArrProp.Holds, ArrExpr.eval]
        rw [hLoEq]
        exact hLoLe
      · rcases List.mem_cons.mp hf1 with rfl | hf2
        · simp only [ArrProp.Holds, ArrExpr.eval]
          rw [hHiEq]
          omega
        · rcases List.mem_append.mp hf2 with hI | hF
          · exact hInvs f hI
          · exact hFr f hF
    cases hRunB : body.runAux fuel stCur with
    | none => exact False.elim ((hBodySafe stCur hBodyValid).1 hRunB)
    | some p =>
      rcases p with ⟨stBody, rB⟩
      obtain ⟨sBody, traceB, hrunsB, hrepB, hreadyB, htypedB⟩ :=
        hBodyRealizes stCur sCur stBody rB hBodyValid hTyped hRep hReady hRunB
      cases rB with
      | some v =>
        have hEq : (stBody, some v) = (st', result) := by
          simpa [runArrFor, hRunB] using hRun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨sBody, traceB, hrunsB, hrepB, hreadyB, htypedB,
          fun h => by cases h⟩
      | none =>
        obtain ⟨outB, hOB, hOutB⟩ :=
          (hBodySafe stCur hBodyValid).2 stBody hRunB
        obtain ⟨hVB, hAB⟩ := ArrFlow.runAux_preserves_unassigned fuel stCur
          stBody none body hRunB
        have htypedNext : WellTypedArrState widths
            (applyArrScalarUpdates
              ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2) := by
          have h1 := applyArrScalarUpdates_preserves_wellTyped widths
            ((idx, .add (.var idx) (.const 1)) :: updates) stBody htypedB
            (hScalarFit stBody htypedB (fun oB hEq => by
              have : oB = outB := Option.some.inj (hEq.symm.trans hOB)
              subst this
              exact hOutB) ⟨outB, hOB⟩)
          have h2 := applyArrEnvUpdates_preserves_wellTyped widths arrUpdates
            stBody htypedB hArrEq
          exact ⟨h1.1, h2.2⟩
        have hInvsNext : ∀ inv ∈ invs, inv.Holds
            (applyArrScalarUpdates
              ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2) := by
          intro inv hInv
          have hPrv := proveArrPoint_sound outB _ stBody
            (hPres outB hOB inv hInv) hOutB
          exact (substLoopProp_holds
            ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv stBody
            (hSafeInvs inv hInv)).mp hPrv
        have hFrNext : ∀ f ∈ filterArrAvoidsArrs
            (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst))
              facts),
            f.Holds (applyArrScalarUpdates
              ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2) := by
          intro f hf
          have hAvA : ((body.assignedArrs ++ arrUpdates.map Prod.fst).all
              (fun a => f.avoidsArr a)) = true :=
            (List.mem_filter.mp hf).2
          have hAvV : ((idx :: (body.assignedVars ++ updates.map Prod.fst)).all
              (fun v => f.avoidsVar v)) = true :=
            (List.mem_filter.mp (List.mem_filter.mp hf).1).2
          have hEqV : ∀ v, v ∉ (idx :: (body.assignedVars ++ updates.map Prod.fst)) →
              stCur.1 v =
                (applyArrScalarUpdates
                  ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
                  applyArrEnvUpdates arrUpdates stBody.2).1 v := by
            intro v hv
            have hvB : v ∉ body.assignedVars :=
              fun h => hv (List.mem_cons_of_mem _ (List.mem_append_left _ h))
            have hvU : v ∉ ((idx, .add (.var idx) (.const 1)) :: updates).map Prod.fst := by
              simp only [List.map_cons, List.mem_cons, not_or]
              exact ⟨fun h => hv (by simp [h]),
                fun h => hv (List.mem_cons_of_mem _
                  (List.mem_append_right _ h))⟩
            exact (hVB v hvB).trans
              (applyArrScalarUpdates_eq_of_not_mem _ stBody v hvU).symm
          have hEqA : ∀ a, a ∉ (body.assignedArrs ++ arrUpdates.map Prod.fst) →
              stCur.2 a =
                (applyArrScalarUpdates
                  ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
                  applyArrEnvUpdates arrUpdates stBody.2).2 a := by
            intro a ha
            have haB : a ∉ body.assignedArrs :=
              fun h => ha (List.mem_append_left _ h)
            have haU : a ∉ arrUpdates.map Prod.fst :=
              fun h => ha (List.mem_append_right _ h)
            exact (hAB a haB).trans
              (applyArrEnvUpdates_eq_of_not_mem arrUpdates stBody.2 a haU).symm
          have h1 : f.Holds (stCur.1,
              (applyArrScalarUpdates
                ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
                applyArrEnvUpdates arrUpdates stBody.2).2) :=
            filterArrAvoidsArrs_holds (facts := [f])
              (arrs := body.assignedArrs ++ arrUpdates.map Prod.fst)
              (env := stCur.1) (ae1 := stCur.2)
              (ae2 := (applyArrScalarUpdates
                ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
                applyArrEnvUpdates arrUpdates stBody.2).2)
              (fun g hg => by
                simp only [List.mem_singleton] at hg
                subst hg
                exact hFr _ hf)
              hEqA f (List.mem_filter.mpr ⟨List.mem_singleton_self f, hAvA⟩)
          exact filterArrAvoidsVars_holds (facts := [f])
            (vars := idx :: (body.assignedVars ++ updates.map Prod.fst))
            (env1 := stCur.1)
            (env2 := (applyArrScalarUpdates
              ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2).1)
            (aenv := (applyArrScalarUpdates
              ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2).2)
            (fun g hg => by
              simp only [List.mem_singleton] at hg
              subst hg
              exact h1)
            hEqV f (List.mem_filter.mpr ⟨List.mem_singleton_self f, hAvV⟩)
        have hIdxBody : stBody.1 idx = stCur.1 idx := (hVB idx hIdxNotInBody).symm
        have hIdxNext : (applyArrScalarUpdates
            ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
            applyArrEnvUpdates arrUpdates stBody.2).1 idx =
            stCur.1 idx + 1 := by
          show applyArrScalarUpdates
              ((idx, .add (.var idx) (.const 1)) :: updates) stBody idx =
            stCur.1 idx + 1
          simp only [applyArrScalarUpdates, List.map_cons, List.find?_cons,
            beq_self_eq_true, ArrExpr.eval]
          rw [hIdxBody]
        have hLoBody : lo.eval stBody = loVal := by
          have h1 : lo.eval stBody = lo.eval stCur :=
            arrExpr_eval_congr_both lo body.assignedVars body.assignedArrs
              stBody.1 stCur.1 stBody.2 stCur.2
              (fun v hv => hLoAvVars v (List.mem_cons_of_mem _
                (List.mem_append_left _ hv)))
              (fun a ha => hLoAvArrs a (List.mem_append_left _ ha))
              (fun v hv => (hVB v hv).symm) (fun a ha => (hAB a ha).symm)
          exact h1.trans hLoEq
        have hHiBody : hi.eval stBody = hiVal := by
          have h1 : hi.eval stBody = hi.eval stCur :=
            arrExpr_eval_congr_both hi body.assignedVars body.assignedArrs
              stBody.1 stCur.1 stBody.2 stCur.2
              (fun v hv => hHiAvVars v (List.mem_cons_of_mem _
                (List.mem_append_left _ hv)))
              (fun a ha => hHiAvArrs a (List.mem_append_left _ ha))
              (fun v hv => (hVB v hv).symm) (fun a ha => (hAB a ha).symm)
          exact h1.trans hHiEq
        have hLoNext : lo.eval
            (applyArrScalarUpdates
              ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2) = loVal := by
          have h1 : lo.eval
              (applyArrScalarUpdates
                ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
                applyArrEnvUpdates arrUpdates stBody.2) = lo.eval stBody :=
            arrExpr_eval_congr_both lo
              (((idx, .add (.var idx) (.const 1)) :: updates).map Prod.fst)
              (arrUpdates.map Prod.fst)
              (applyArrScalarUpdates ((idx, .add (.var idx) (.const 1)) :: updates) stBody)
              stBody.1
              (applyArrEnvUpdates arrUpdates stBody.2)
              stBody.2
              (fun v hv => hLoAvVars v (by
                simp only [List.map_cons, List.mem_cons] at hv
                rcases hv with rfl | hv
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
              (fun a ha => hLoAvArrs a (List.mem_append_right _ ha))
              (fun v hv => applyArrScalarUpdates_eq_of_not_mem _ stBody v hv)
              (fun a ha => applyArrEnvUpdates_eq_of_not_mem _ stBody.2 a ha)
          exact h1.trans hLoBody
        have hHiNext : hi.eval
            (applyArrScalarUpdates
              ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2) = hiVal := by
          have h1 : hi.eval
              (applyArrScalarUpdates
                ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
                applyArrEnvUpdates arrUpdates stBody.2) = hi.eval stBody :=
            arrExpr_eval_congr_both hi
              (((idx, .add (.var idx) (.const 1)) :: updates).map Prod.fst)
              (arrUpdates.map Prod.fst)
              (applyArrScalarUpdates ((idx, .add (.var idx) (.const 1)) :: updates) stBody)
              stBody.1
              (applyArrEnvUpdates arrUpdates stBody.2)
              stBody.2
              (fun v hv => hHiAvVars v (by
                simp only [List.map_cons, List.mem_cons] at hv
                rcases hv with rfl | hv
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
              (fun a ha => hHiAvArrs a (List.mem_append_right _ ha))
              (fun v hv => applyArrScalarUpdates_eq_of_not_mem _ stBody v hv)
              (fun a ha => applyArrEnvUpdates_eq_of_not_mem _ stBody.2 a ha)
          exact h1.trans hHiBody
        obtain ⟨sNext, traceU, hrunsU, hrepNext, hreadyNext⟩ :=
          copyUpdates_trace halloc
            (applyArrScalarUpdates
              ((idx, .add (.var idx) (.const 1)) :: updates) stBody)
            stBody.2 (R := []) (L := arrUpdates) (s := sBody)
            (by simpa using hArrNodup)
            (fun p hp a ha => by
              cases hp' : allocOf p.2 with
              | none => exact hCapUpdates p.1 p.2 hp stBody htypedB ha
              | some aSrc =>
                have h1 : (stBody.2 p.2).len ≤ aSrc.capacity :=
                  (hrepB p.2 aSrc hp').len_le_capacity
                have e1 := halloc.capacity_eq hp'
                have e2 := halloc.capacity_eq ha
                omega)
            (fun p hp a ha j hj =>
              htypedB.2 p.2 a.width j
                (hArrEq p.1 p.2 hp a.width (halloc.width_eq ha)) hj)
            (fun id a ha => hrepB id a ha)
            hreadyB
        have hrepNext' : CollectionReps allocOf
            (applyArrScalarUpdates
              ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2) sNext := by
          rw [applyArrEnvUpdates_eq_logical]
          exact hrepNext
        have hRunNext : runArrFor idx (body.runAux fuel) updates arrUpdates
            steps (applyArrScalarUpdates
              ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2) = some (st', result) := by
          simpa [runArrFor, hRunB] using hRun
        obtain ⟨s', traceR, hrunsR, hrep', hready', htyped', hExit⟩ :=
          ih loVal hiVal _ _ _ _ (by omega) hLoNext hHiNext (by omega)
            hInvsNext hFrNext htypedNext hrepNext' hreadyNext hRunNext
        exact ⟨s', (traceB ++ traceU) ++ traceR,
          (hrunsB.append hrunsU).append hrunsR, hrep', hready', htyped',
          hExit⟩

/-! ## Structural byte-flow contracts

`ByteContracts` is indexed by an `ArrAccepted` derivation, mirroring
Task 3's `ArrAccepted.WidthContracts`. Its constructors carry only
byte-specific evidence that is not already supplied by the width
contracts: value fits for init/write, capacity evidence tied to the
global capacity plan, join-fact validity for `ifJoin` (exact statements
of the private upstream `joinArrFacts_holds_yes/no`, to be exported by
their owner), non-overlapping loop array updates, and for calls the
callee body's accepted derivation, its byte contracts, entry-fact
transfer, and capacity evidence for copy-in/copy-out. -/
inductive ByteContracts (allocOf : Nat → Option CollectionArrayAlloc)
    (widths : ArrWidthCtx) :
    {retEnsures : ArrExpr → List ArrProp} → {facts : List ArrProp} →
    {flow : ArrFlow} → {out : Option (List ArrProp)} →
    ArrAccepted retEnsures facts flow out → Prop where
  | ret {retEnsures facts value}
      (hRet : ∀ g ∈ retEnsures value, proveArrPoint facts g = true) :
      ByteContracts allocOf widths (@ArrAccepted.ret retEnsures facts value hRet)
  | cont {retEnsures facts} :
      ByteContracts allocOf widths (@ArrAccepted.cont retEnsures facts)
  | unreachable {retEnsures facts} (hRef : refuteArrFacts facts = true) :
      ByteContracts allocOf widths (@ArrAccepted.unreachable retEnsures facts hRef)
  | bind {retEnsures facts id value next out}
      {hAccepted : ArrAccepted retEnsures
        ((if value.avoidsVar id then [.eq (.var id) value] else []) ++
          filterArrAvoidsVars [id] facts) next out}
      (hFit : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∃ bits, widths.scalarBits id = some bits ∧ value.fitsOn widths st bits)
      (hNext : ByteContracts allocOf widths hAccepted) :
      ByteContracts allocOf widths
        (@ArrAccepted.bind retEnsures facts id value next out hAccepted)
  | branch {retEnsures facts guard yes no}
      {hDec : guard.isDecidable = true}
      {hYes : ArrAccepted retEnsures (guard :: facts) yes none}
      {hNo : ArrAccepted retEnsures (.not guard :: facts) no none}
      (hYesByte : ByteContracts allocOf widths hYes)
      (hNoByte : ByteContracts allocOf widths hNo) :
      ByteContracts allocOf widths
        (@ArrAccepted.branch retEnsures facts guard yes no hDec hYes hNo)
  | ifJoin {retEnsures facts guard yes no next outY outN out}
      {hDec : guard.isDecidable = true}
      {hYes : ArrAccepted retEnsures (guard :: facts) yes outY}
      {hNo : ArrAccepted retEnsures (.not guard :: facts) no outN}
      {hNext : ArrAccepted retEnsures (joinArrFacts facts yes no outY outN) next out}
      (hJoinYes : ∀ {fy : List ArrProp} {st st1 : ArrState},
        outY = some fy → (∀ f ∈ facts, f.Holds st) →
        (∀ f ∈ fy, f.Holds st1) →
        (∀ v, v ∉ yes.assignedVars → st.1 v = st1.1 v) →
        (∀ a, a ∉ yes.assignedArrs → st.2 a = st1.2 a) →
        ∀ f ∈ joinArrFacts facts yes no outY outN, f.Holds st1)
      (hJoinNo : ∀ {fn : List ArrProp} {st st1 : ArrState},
        outN = some fn → (∀ f ∈ facts, f.Holds st) →
        (∀ f ∈ fn, f.Holds st1) →
        (∀ v, v ∉ no.assignedVars → st.1 v = st1.1 v) →
        (∀ a, a ∉ no.assignedArrs → st.2 a = st1.2 a) →
        ∀ f ∈ joinArrFacts facts yes no outY outN, f.Holds st1)
      (hYesByte : ByteContracts allocOf widths hYes)
      (hNoByte : ByteContracts allocOf widths hNo)
      (hNextByte : ByteContracts allocOf widths hNext) :
      ByteContracts allocOf widths
        (@ArrAccepted.ifJoin retEnsures facts guard yes no next outY outN out
          hDec hYes hNo hNext)
  | obligations {retEnsures facts goals next out}
      {hGoals : ∀ g ∈ goals, proveArrPoint facts g = true}
      {hNext : ArrAccepted retEnsures (goals ++ facts) next out}
      (hNextByte : ByteContracts allocOf widths hNext) :
      ByteContracts allocOf widths
        (@ArrAccepted.obligations retEnsures facts goals next out hGoals hNext)
  | assert {retEnsures facts goals next out}
      {hGoals : ∀ g ∈ goals, proveArrPoint facts g = true}
      {hNext : ArrAccepted retEnsures (goals ++ facts) next out}
      (hNextByte : ByteContracts allocOf widths hNext) :
      ByteContracts allocOf widths
        (@ArrAccepted.assert retEnsures facts goals next out hGoals hNext)
  | arrayInit {retEnsures facts arrId elems next out}
      {hAv : ∀ e ∈ elems, e.avoidsArr arrId = true}
      {hNext : ArrAccepted retEnsures
        (.eq (.arrLen arrId) (.const elems.length) ::
          (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
          filterArrAvoidsArrs [arrId] facts) next out}
      (hFits : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∃ bits, widths.arrayBits arrId = some bits ∧
          ∀ e ∈ elems, e.fitsOn widths st bits)
      (hCapInit : ∀ {a}, allocOf arrId = some a → elems.length ≤ a.capacity)
      (hNextByte : ByteContracts allocOf widths hNext) :
      ByteContracts allocOf widths
        (@ArrAccepted.arrayInit retEnsures facts arrId elems next out hAv hNext)
  | arrayRead {retEnsures facts dstId arrId idx next out}
      {hBound : proveArrPoint facts (.lt idx (.arrLen arrId)) = true}
      {hNext : ArrAccepted retEnsures
        ((if idx.avoidsVar dstId then [.eq (.var dstId) (.select (.var arrId) idx)] else []) ++
          filterArrAvoidsVars [dstId] (.lt idx (.arrLen arrId) :: facts)) next out}
      (hWidths : ∃ bits, widths.scalarBits dstId = some bits ∧
        widths.arrayBits arrId = some bits)
      (hNextByte : ByteContracts allocOf widths hNext) :
      ByteContracts allocOf widths
        (@ArrAccepted.arrayRead retEnsures facts dstId arrId idx next out hBound hNext)
  | arrayWrite {retEnsures facts dst src idx value next out}
      {hNe : dst ≠ src} {hAvIdx : idx.avoidsArr dst = true}
      {hAvVal : value.avoidsArr dst = true}
      {hBound : proveArrPoint facts (.lt idx (.arrLen src)) = true}
      {hNext : ArrAccepted retEnsures
        (.eq (.arrLen dst) (.arrLen src) ::
          .eq (.select (.var dst) idx) value ::
          disjointWriteFacts dst src idx facts ++
          writePreservesForall dst src idx facts ++
          filterArrAvoidsArrs [dst] (.lt idx (.arrLen src) :: facts)) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hFit : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∃ bits, widths.arrayBits dst = some bits ∧ value.fitsOn widths st bits)
      (hCap : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∀ {aDst}, allocOf dst = some aDst → (st.2 src).len ≤ aDst.capacity)
      (hNextByte : ByteContracts allocOf widths hNext) :
      ByteContracts allocOf widths
        (@ArrAccepted.arrayWrite retEnsures facts dst src idx value next out
          hNe hAvIdx hAvVal hBound hNext)
  | arraySwap {retEnsures facts dst src i j next out}
      {hNe : dst ≠ src} {hAvI : i.avoidsArr dst = true} {hAvJ : j.avoidsArr dst = true}
      {hBoundI : proveArrPoint facts (.lt i (.arrLen src)) = true}
      {hBoundJ : proveArrPoint facts (.lt j (.arrLen src)) = true}
      {hNext : ArrAccepted retEnsures
        (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
          .eq (.select (.var dst) i) (.select (.var src) j) ::
          .eq (.select (.var dst) j) (.select (.var src) i) ::
          disjointSwapFacts dst src i j facts ++
          filterArrAvoidsArrs [dst] (.lt i (.arrLen src) :: .lt j (.arrLen src) :: facts)) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hCap : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∀ {aDst}, allocOf dst = some aDst → (st.2 src).len ≤ aDst.capacity)
      (hNextByte : ByteContracts allocOf widths hNext) :
      ByteContracts allocOf widths
        (@ArrAccepted.arraySwap retEnsures facts dst src i j next out
          hNe hAvI hAvJ hBoundI hBoundJ hNext)
  | arrayCopy {retEnsures facts dst src next out}
      {hNe : dst ≠ src}
      {hNext : ArrAccepted retEnsures
        (.perm dst src :: .eq (.arrLen dst) (.arrLen src) ::
          ((filterArrAvoidsArrs [dst] facts).map (substArrId src dst)) ++
          filterArrAvoidsArrs [dst] facts) next out}
      (hWidths : ∃ bits, widths.arrayBits dst = some bits ∧ widths.arrayBits src = some bits)
      (hCap : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∀ {aDst}, allocOf dst = some aDst → (st.2 src).len ≤ aDst.capacity)
      (hNextByte : ByteContracts allocOf widths hNext) :
      ByteContracts allocOf widths
        (@ArrAccepted.arrayCopy retEnsures facts dst src next out hNe hNext)
  | whileLoop {retEnsures facts guard invs measure body updates arrUpdates next outBody out}
      {hDec : guard.isDecidable = true}
      {hMeasV : ∀ v ∈ body.assignedVars, measure.avoidsVar v = true}
      {hMeasA : ∀ a ∈ body.assignedArrs, measure.avoidsArr a = true}
      {hSafe : ∀ inv ∈ invs, safeLoopSubst updates inv = true}
      {hInit : ∀ inv ∈ invs, proveArrPoint facts inv = true}
      {hBody : ArrAccepted retEnsures
        (guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) body outBody}
      {hPres : ∀ outB, outBody = some outB →
        (∀ inv ∈ invs, proveArrPoint outB (substLoopProp updates arrUpdates inv) = true) ∧
        proveArrPoint outB (.lt (substLoopExpr updates arrUpdates measure) measure) = true}
      {hNext : ArrAccepted retEnsures
        (.not guard :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)) next out}
      (hScalarFit : ∀ st, WellTypedArrState widths st →
        (∀ outB, outBody = some outB → ∀ f ∈ outB, f.Holds st) →
        (∃ outB, outBody = some outB) →
        ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ updates → ∀ bits,
          widths.scalarBits id = some bits → e.fitsOn widths st bits)
      (hArrEq : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates → ∀ bits,
        widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
      (hCapUpdates : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates →
        ∀ st : ArrState, WellTypedArrState widths st →
        ∀ {a}, allocOf dst = some a → (st.2 src).len ≤ a.capacity)
      (hArrNodup : (arrUpdates.map Prod.fst).Nodup)
      (hBodyByte : ByteContracts allocOf widths hBody)
      (hNextByte : ByteContracts allocOf widths hNext) :
      ByteContracts allocOf widths
        (@ArrAccepted.whileLoop retEnsures facts guard invs measure body updates arrUpdates
          next outBody out hDec hMeasV hMeasA hSafe hInit hBody hPres hNext)
  | forRange {retEnsures facts idx lo hi invs body updates arrUpdates next outBody out}
      {hIdxNotInBody : idx ∉ body.assignedVars}
      {hIdxNotInUpd : idx ∉ updates.map Prod.fst}
      {hLoAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), lo.avoidsVar v = true}
      {hHiAvVars : ∀ v ∈ idx :: (body.assignedVars ++ updates.map Prod.fst), hi.avoidsVar v = true}
      {hLoAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, lo.avoidsArr a = true}
      {hHiAvArrs : ∀ a ∈ body.assignedArrs ++ arrUpdates.map Prod.fst, hi.avoidsArr a = true}
      {hSafeInvs : ∀ inv ∈ invs,
        safeLoopSubst ((idx, .add (.var idx) (.const 1)) :: updates) inv = true}
      {hEntry : proveArrPoint facts (.le lo hi) = true}
      {hInit : ∀ inv ∈ invs,
        proveArrPoint (.eq (.var idx) lo :: filterArrAvoidsVars [idx] facts) inv = true}
      {hBody : ArrAccepted retEnsures
        (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        body outBody}
      {hPres : ∀ outB, outBody = some outB →
        ∀ inv ∈ invs, proveArrPoint outB
          (substLoopProp ((idx, .add (.var idx) (.const 1)) :: updates) arrUpdates inv) = true}
      {hNext : ArrAccepted retEnsures
        (.eq (.var idx) hi :: invs ++
          filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
            (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst)) facts))
        next out}
      (hIdxFit : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∀ bits, widths.scalarBits idx = some bits → lo.fitsOn widths st bits)
      (hScalarFit : ∀ st, WellTypedArrState widths st →
        (∀ outB, outBody = some outB → ∀ f ∈ outB, f.Holds st) →
        (∃ outB, outBody = some outB) →
        ∀ (id : Nat) (e : ArrExpr),
          (id, e) ∈ ((idx, .add (.var idx) (.const 1)) :: updates) → ∀ bits,
          widths.scalarBits id = some bits → e.fitsOn widths st bits)
      (hArrEq : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates → ∀ bits,
        widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
      (hCapUpdates : ∀ (dst src : Nat), (dst, src) ∈ arrUpdates →
        ∀ st : ArrState, WellTypedArrState widths st →
        ∀ {a}, allocOf dst = some a → (st.2 src).len ≤ a.capacity)
      (hArrNodup : (arrUpdates.map Prod.fst).Nodup)
      (hBodyByte : ByteContracts allocOf widths hBody)
      (hNextByte : ByteContracts allocOf widths hNext) :
      ByteContracts allocOf widths
        (@ArrAccepted.forRange retEnsures facts idx lo hi invs body updates arrUpdates
          next outBody out hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs
          hHiAvArrs hSafeInvs hEntry hInit hBody hPres hNext)
  | call {retEnsures facts callee scalarArgs arrayArgs resultId outputs pres posts body next out}
      {hCall : ∀ fuel st, (∀ f ∈ facts, f.Holds st) →
        ∃ callSt, ArrFlow.runCallAux fuel st scalarArgs arrayArgs resultId outputs body = some callSt ∧
          (∀ p ∈ posts, p.Holds callSt) ∧
          (∀ f ∈ filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
            (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts),
            f.Holds callSt)}
      {hNext : ArrAccepted retEnsures
        (posts ++ filterArrAvoidsArrs (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
          (filterArrAvoidsVars (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts))
        next out}
      {retEnsuresBody : ArrExpr → List ArrProp} {factsBody : List ArrProp}
      {outBody : Option (List ArrProp)}
      (hBodyAcc : ArrAccepted retEnsuresBody factsBody body outBody)
      (hBodyWidth : ArrAccepted.WidthContracts widths hBodyAcc)
      (hBodyFacts : ∀ st, (∀ f ∈ facts, f.Holds st) →
        ∀ f ∈ factsBody, f.Holds (arrCallInputState scalarArgs arrayArgs st))
      (hBodyByte : ByteContracts allocOf widths hBodyAcc)
      (hScalarFit : ∀ st, (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        ∀ (id : Nat) (e : ArrExpr), (id, e) ∈ scalarArgs → ∀ bits,
          widths.scalarBits id = some bits → e.fitsOn widths st bits)
      (hArrayEq : ∀ (id src : Nat), (id, src) ∈ arrayArgs → ∀ bits,
        widths.arrayBits id = some bits → widths.arrayBits src = some bits)
      (hOutputsEq : ∀ (dst src : Nat), (dst, src) ∈ outputs → ∀ bits,
        widths.arrayBits dst = some bits → widths.arrayBits src = some bits)
      (hResultFit : ∀ (fuel : Nat) (st st' : ArrState) (result : Nat),
        (∀ f ∈ facts, f.Holds st) →
        body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) = some (st', some result) →
        ∀ bits, widths.scalarBits resultId = some bits → fitsWidth bits result)
      (hCapIn : ∀ (id src : Nat), (id, src) ∈ arrayArgs →
        ∀ st : ArrState, WellTypedArrState widths st →
        ∀ {a}, allocOf id = some a → (st.2 src).len ≤ a.capacity)
      (hCapOut : ∀ (dst src : Nat), (dst, src) ∈ outputs →
        ∀ st : ArrState, WellTypedArrState widths st →
        ∀ {a}, allocOf dst = some a → (st.2 src).len ≤ a.capacity)
      (hNextByte : ByteContracts allocOf widths hNext) :
      ByteContracts allocOf widths
        (@ArrAccepted.call retEnsures facts callee scalarArgs arrayArgs resultId outputs
          pres posts body next out hCall hNext)

/-! ## Width-contract inversion helpers (single-derivation cases) -/

/-- Compositional byte refinement: traces from primitive simulations
compose through sequencing, branches/joins, loops, and calls. The
induction is on the `ByteContracts` derivation; width-contract evidence
(from Task 3) is inverted per case for well-typedness of intermediate
states. -/
theorem byteContracts_preserves {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat}
    (halloc : AllocMapValid allocOf widths bound) :
    ∀ {retEnsures : ArrExpr → List ArrProp} {facts : List ArrProp}
      {flow : ArrFlow} {out : Option (List ArrProp)}
      {accepted : ArrAccepted retEnsures facts flow out}
      (_hB : ByteContracts allocOf widths accepted),
      ∀ (fuel : Nat) (st : ArrState) (s : Core.State) (st' : ArrState)
        (result : Option Nat),
        (∀ f ∈ facts, f.Holds st) → WellTypedArrState widths st →
        CollectionReps allocOf st s → CellHandlesReady allocOf s →
        flow.runAux fuel st = some (st', result) →
        ∃ s' trace, Core.Runs s trace s' ∧ CollectionReps allocOf st' s' ∧
          CellHandlesReady allocOf s' ∧ WellTypedArrState widths st' := by
  intro _ _ _ _ _ hB
  induction hB with
  | @ret retEnsures facts value hRet =>
    intro fuel st s st' result _ htyped hrep hready hrun
    simp only [ArrFlow.runAux, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨s, [], .nil, hrep, hready, htyped⟩
  | @cont retEnsures facts =>
    intro fuel st s st' result _ htyped hrep hready hrun
    simp only [ArrFlow.runAux, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨s, [], .nil, hrep, hready, htyped⟩
  | @unreachable retEnsures facts hRef =>
    intro fuel st s st' result _ _ _ _ hrun
    simp [ArrFlow.runAux] at hrun
  | @bind retEnsures facts id value next out hAccepted hFit hNextByte ih =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      obtain ⟨bits, hw, hfit⟩ := hFit st hvalid htyped
      have htyped1 : WellTypedArrState widths
          (updateEnv st.1 id (value.eval st), st.2) :=
        updateEnv_preserves_wellTyped widths st id _ htyped
          (fun b' hb' => by
            rw [hw] at hb'
            cases hb'
            exact hfit)
      have hrun1 : next.runAux fuel (updateEnv st.1 id (value.eval st), st.2) =
          some (st', result) := by
        simpa [ArrFlow.runAux] using hrun
      exact ih fuel _ s st' result (bind_facts_holds hvalid) htyped1
        hrep hready hrun1
  | @branch retEnsures facts guard yes no hDec hYes hNo hYesByte hNoByte ihY ihN =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      by_cases hG : guard.evalBool st = true
      · have hGuard : guard.Holds st :=
          (ArrProp.evalBool_eq_true_iff guard st hDec).mp hG
        have hrunY : yes.runAux fuel st = some (st', result) := by
          simpa [ArrFlow.runAux, hG] using hrun
        exact ihY fuel st s st' result (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hGuard
          · exact hvalid f hf) htyped hrep hready hrunY
      · have hGuard : (ArrProp.not guard).Holds st := by
          intro hH
          exact hG ((ArrProp.evalBool_eq_true_iff guard st hDec).mpr hH)
        have hrunN : no.runAux fuel st = some (st', result) := by
          simp only [ArrFlow.runAux, hG, Bool.false_eq_true, ↓reduceIte] at hrun
          exact hrun
        exact ihN fuel st s st' result (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hGuard
          · exact hvalid f hf) htyped hrep hready hrunN
  | @ifJoin retEnsures facts guard yes no next outY outN out hDec hYes hNo hNext
      hJoinYes hJoinNo hYesByte hNoByte hNextByte ihY ihN ihNext =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      by_cases hG : guard.evalBool st = true
      · have hGuard : guard.Holds st :=
          (ArrProp.evalBool_eq_true_iff guard st hDec).mp hG
        have hvalidY : ∀ f ∈ (guard :: facts), f.Holds st := fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hGuard
          · exact hvalid f hf
        cases hRunY : yes.runAux fuel st with
        | none => exact False.elim ((hYes.safe_and_cont fuel st hvalidY).1 hRunY)
        | some p =>
          rcases p with ⟨st1, r1⟩
          cases r1 with
          | some v =>
            have hrunY : yes.runAux fuel st = some (st1, some v) := hRunY
            obtain ⟨s1, trace1, hruns1, hrep1, hready1, htyped1⟩ :=
              ihY fuel st s st1 (some v) hvalidY htyped hrep hready hrunY
            have hfin : (st1, some v) = (st', result) := by
              simpa [ArrFlow.runAux, hG, hRunY] using hrun
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfin
            exact ⟨s1, trace1, hruns1, hrep1, hready1, htyped1⟩
          | none =>
            have hrunY : yes.runAux fuel st = some (st1, none) := hRunY
            obtain ⟨s1, trace1, hruns1, hrep1, hready1, htyped1⟩ :=
              ihY fuel st s st1 none hvalidY htyped hrep hready hrunY
            obtain ⟨fy, hOY, hFy⟩ :=
              (hYes.safe_and_cont fuel st hvalidY).2 st1 hrunY
            obtain ⟨hVY, hAY⟩ := ArrFlow.runAux_preserves_unassigned fuel st st1
              none yes hrunY
            have hrunNext : next.runAux fuel st1 = some (st', result) := by
              simpa [ArrFlow.runAux, hG, hRunY] using hrun
            obtain ⟨s', trace2, hruns2, hrep', hready', htyped'⟩ :=
              ihNext fuel st1 s1 st' result
                (hJoinYes hOY hvalid hFy hVY hAY) htyped1 hrep1 hready1 hrunNext
            exact ⟨s', trace1 ++ trace2, hruns1.append hruns2, hrep', hready',
              htyped'⟩
      · have hGuard : (ArrProp.not guard).Holds st := by
          intro hH
          exact hG ((ArrProp.evalBool_eq_true_iff guard st hDec).mpr hH)
        have hvalidN : ∀ f ∈ ((ArrProp.not guard) :: facts), f.Holds st :=
          fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hf
            · exact hGuard
            · exact hvalid f hf
        cases hRunN : no.runAux fuel st with
        | none => exact False.elim ((hNo.safe_and_cont fuel st hvalidN).1 hRunN)
        | some p =>
          rcases p with ⟨st1, r1⟩
          cases r1 with
          | some v =>
            have hrunN2 : no.runAux fuel st = some (st1, some v) := hRunN
            obtain ⟨s1, trace1, hruns1, hrep1, hready1, htyped1⟩ :=
              ihN fuel st s st1 (some v) hvalidN htyped hrep hready hrunN2
            have hfin : (st1, some v) = (st', result) := by
              simp only [ArrFlow.runAux, hG, Bool.false_eq_true, ↓reduceIte] at hrun
              rw [hRunN] at hrun
              exact Option.some.inj hrun
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfin
            exact ⟨s1, trace1, hruns1, hrep1, hready1, htyped1⟩
          | none =>
            have hrunN2 : no.runAux fuel st = some (st1, none) := hRunN
            obtain ⟨s1, trace1, hruns1, hrep1, hready1, htyped1⟩ :=
              ihN fuel st s st1 none hvalidN htyped hrep hready hrunN2
            obtain ⟨fn, hON, hFn⟩ :=
              (hNo.safe_and_cont fuel st hvalidN).2 st1 hrunN2
            obtain ⟨hVN, hAN⟩ := ArrFlow.runAux_preserves_unassigned fuel st st1
              none no hrunN2
            have hrunNext : next.runAux fuel st1 = some (st', result) := by
              simp only [ArrFlow.runAux, hG, Bool.false_eq_true, ↓reduceIte] at hrun
              rw [hRunN] at hrun
              exact hrun
            obtain ⟨s', trace2, hruns2, hrep', hready', htyped'⟩ :=
              ihNext fuel st1 s1 st' result
                (hJoinNo hON hvalid hFn hVN hAN) htyped1 hrep1 hready1 hrunNext
            exact ⟨s', trace1 ++ trace2, hruns1.append hruns2, hrep', hready',
              htyped'⟩
  | @obligations retEnsures facts goals next out hGoals hNext hNextByte ih =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      have hrun1 : next.runAux fuel st = some (st', result) := by
        simpa [ArrFlow.runAux] using hrun
      exact ih fuel st s st' result (fun f hf => by
        rcases List.mem_append.mp hf with h1 | h2
        · exact proveArrPoint_sound facts f st (hGoals f h1) hvalid
        · exact hvalid f h2) htyped hrep hready hrun1
  | @assert retEnsures facts goals next out hGoals hNext hNextByte ih =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      have hrun1 : next.runAux fuel st = some (st', result) := by
        simpa [ArrFlow.runAux] using hrun
      exact ih fuel st s st' result (fun f hf => by
        rcases List.mem_append.mp hf with h1 | h2
        · exact proveArrPoint_sound facts f st (hGoals f h1) hvalid
        · exact hvalid f h2) htyped hrep hready hrun1
  | @arrayInit retEnsures facts arrId elems next out hAv hNext hFits hCapInit hNextByte ih =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      obtain ⟨bits, hwidthEq, hfitsOn⟩ := hFits st hvalid htyped
      have htyped1 : WellTypedArrState widths
          (st.1, updateArrEnv st.2 arrId (ArrVal.ofList (elems.map (·.eval st)))) :=
        arrayInit_runAux_preserves_wellTyped widths st arrId bits elems htyped
          hwidthEq (fun v hv => by
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
            exact hfitsOn e he)
      have hrun1 : next.runAux fuel
          (st.1, updateArrEnv st.2 arrId (ArrVal.ofList (elems.map (·.eval st)))) =
          some (st', result) := by
        simpa [ArrFlow.runAux, ArrVal.ofList] using hrun
      have hvalid1 : ∀ f ∈ (.eq (.arrLen arrId) (.const elems.length) ::
          (elems.zipIdx.map fun (e, i) => .eq (.select (.var arrId) (.const i)) e) ++
          filterArrAvoidsArrs [arrId] facts),
          f.Holds (st.1, updateArrEnv st.2 arrId
            (ArrVal.ofList (elems.map (·.eval st)))) :=
        arrayInit_facts_holds hAv hvalid
      cases ha : allocOf arrId with
      | none =>
        refine ih fuel _ s st' result hvalid1 htyped1 ?_ hready hrun1
        intro id b hid
        have hne : id ≠ arrId := by
          rintro rfl
          rw [ha] at hid
          cases hid
        simpa [updateArrEnv, hne] using hrep id b hid
      | some a =>
        have hwidth : widths.arrayBits arrId = some a.width :=
          halloc.width_eq ha
        have hbits : bits = a.width :=
          Option.some.inj (hwidthEq.symm.trans hwidth)
        subst hbits
        have hrepId := hrep arrId a ha
        have hfitvals : ∀ i, i < elems.length →
            fitsWidth a.width ((elems.map (·.eval st))[i]?.getD 0) := by
          intro i hi
          have hlen : i < (elems.map (·.eval st)).length := by
            simp only [List.length_map]
            exact hi
          have hmem : (elems.map (·.eval st))[i]?.getD 0 ∈
              elems.map (·.eval st) := by
            rw [List.getElem?_eq_getElem hlen]
            simp only [Option.getD_some]
            exact List.getElem_mem _
          obtain ⟨e, he, hve⟩ := List.mem_map.mp hmem
          have hve' : e.eval st = (elems.map (·.eval st))[i]?.getD 0 := hve
          have hfit : fitsWidth a.width (e.eval st) := hfitsOn e he
          rwa [hve'] at hfit
        obtain ⟨hd, hhd⟩ := exists_handle_family
          (fun ci hci k hk => hready arrId a ha ci hci k hk)
        obtain ⟨s1, trace1, hruns1, rfl, -, -, -⟩ := writeCellsFrom_runs
          (a := a)
          (vals := fun i => if i < elems.length then
            (elems.map (·.eval st))[i]?.getD 0 else 0)
          (n := a.capacity) (start := 0)
          hrepId.zeroExtend (by show 0 + a.capacity ≤ a.capacity; omega)
          (fun i _ hi => by
            by_cases hin : i < elems.length
            · simp only [ite_eq_left hin]
              exact hfitvals i hin
            · simp only [ite_eq_right hin]
              exact Nat.pow_pos (by decide))
          (fun ci hci k hk => (hhd ci hci k hk).1)
          (fun ci hci k hk => (hhd ci hci k hk).2)
        have hdstStore := hrepId.initCells (hCapInit ha) hfitvals
        have hrep1 : CollectionReps allocOf
            (st.1, updateArrEnv st.2 arrId (ArrVal.ofList (elems.map (·.eval st))))
            (writeCellsFrom a
              (fun i => if i < elems.length then
                (elems.map (·.eval st))[i]?.getD 0 else 0)
              s 0 a.capacity) := by
          intro id b hid
          by_cases hidd : id = arrId
          · subst hidd
            have hba : b = a := Option.some.inj (hid.symm.trans ha)
            subst hba
            apply hdstStore.congr
            · simp [updateArrEnv, ArrVal.ofList]
            · intro i hi
              have hin : i < elems.length := hi
              simp [updateArrEnv, ArrVal.ofList, hin]
          · have hframe : CollectionArrayRep b (st.2 id)
                (writeCellsFrom a
                  (fun i => if i < elems.length then
                    (elems.map (·.eval st))[i]?.getD 0 else 0)
                  s 0 a.capacity) :=
              CollectionArrayRep.initCells_frame_other
                (halloc.nonoverlap ha hid (Ne.symm hidd)) (hrep id b hid)
            simpa [updateArrEnv, hidd] using hframe
        have hready1 : CellHandlesReady allocOf
            (writeCellsFrom a
              (fun i => if i < elems.length then
                (elems.map (·.eval st))[i]?.getD 0 else 0)
              s 0 a.capacity) :=
          CellHandlesReady.of_handles_views_eq
            (writeCellsFrom_handles a _) (writeCellsFrom_views a _) hready
        obtain ⟨s', trace2, hruns2, hrep', hready', htyped'⟩ :=
          ih fuel _ _ st' result hvalid1 htyped1 hrep1 hready1 hrun1
        exact ⟨s', trace1 ++ trace2, hruns1.append hruns2, hrep', hready',
          htyped'⟩
  | @arrayRead retEnsures facts dstId arrId idx next out hBound hNext hWidths hNextByte ih =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      obtain ⟨bits, hDstW, hSrcW⟩ := hWidths
      have hlt : idx.eval st < (st.2 arrId).len :=
        proveArrPoint_sound facts _ st hBound hvalid
      have htyped1 : WellTypedArrState widths
          (updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)), st.2) :=
        arrayRead_preserves_wellTyped widths st dstId arrId _ bits htyped
          hDstW hSrcW hlt
      have hrun1 : next.runAux fuel
          (updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)), st.2) =
          some (st', result) := by
        simp only [ArrFlow.runAux, hlt, ↓reduceIte] at hrun
        exact hrun
      have hvalid1 := arrayRead_facts_holds (dstId := dstId) hvalid hlt
      cases ha : allocOf arrId with
      | none =>
        exact ih fuel _ s st' result hvalid1 htyped1 hrep hready hrun1
      | some a =>
        have hrepId := hrep arrId a ha
        have hidxcap : idx.eval st < a.capacity := by
          have hcap := hrepId.len_le_capacity
          omega
        obtain ⟨hd, hhd⟩ := exists_handle_family
          (fun ci hci k hk => hready arrId a ha ci hci k hk)
        obtain ⟨s1, trace1, hruns1, hrepI, hb, hres, hh, hv⟩ :=
          hrepId.readCell_runs hlt (hd := hd (idx.eval st))
            (fun k hk => (hhd (idx.eval st) hidxcap k hk).1)
            (fun k hk => (hhd (idx.eval st) hidxcap k hk).2)
        have hrep1 : CollectionReps allocOf
            (updateEnv st.1 dstId ((st.2 arrId).data (idx.eval st)), st.2) s1 := by
          intro id b hid
          by_cases hidd : id = arrId
          · subst hidd
            have hba : b = a := Option.some.inj (hid.symm.trans ha)
            subst hba
            exact hrepI
          · exact (hrep id b hid).of_byte_resources_eq
              (fun loc => congrFun hb loc) hres
        have hready1 : CellHandlesReady allocOf s1 :=
          CellHandlesReady.of_handles_views_eq hh hv hready
        obtain ⟨s', trace2, hruns2, hrep', hready', htyped'⟩ :=
          ih fuel _ s1 st' result hvalid1 htyped1 hrep1 hready1 hrun1
        exact ⟨s', trace1 ++ trace2, hruns1.append hruns2, hrep', hready',
          htyped'⟩
  | @arrayWrite retEnsures facts dst src idx value next out hNe hAvIdx hAvVal hBound hNext
      hWidths hFit hCap hNextByte ih =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      obtain ⟨bits, hDstW, hSrcW⟩ := hWidths
      obtain ⟨bits2, hbw2, hfitv⟩ := hFit st hvalid htyped
      have hbeq : bits2 = bits :=
        Option.some.inj (hbw2.symm.trans hDstW)
      subst hbeq
      have hvfit : fitsWidth bits2 (value.eval st) := hfitv
      have hlt : idx.eval st < (st.2 src).len :=
        proveArrPoint_sound facts _ st hBound hvalid
      have htyped1 : WellTypedArrState widths
          (st.1, updateArrEnv st.2 dst ((st.2 src).write (idx.eval st) (value.eval st))) :=
        arrayWrite_preserves_wellTyped widths st dst src _ _ bits2 htyped
          hDstW hSrcW hlt hvfit
      have hrun1 : next.runAux fuel
          (st.1, updateArrEnv st.2 dst ((st.2 src).write (idx.eval st) (value.eval st))) =
          some (st', result) := by
        simp only [ArrFlow.runAux, hlt, ↓reduceIte] at hrun
        exact hrun
      have hvalid1 := arrayWrite_facts_holds hNe hAvIdx hAvVal hlt hvalid
      cases haDst : allocOf dst with
      | none =>
        refine ih fuel _ s st' result hvalid1 htyped1 ?_ hready hrun1
        intro id b hid
        have hne : id ≠ dst := by
          rintro rfl
          rw [haDst] at hid
          cases hid
        simpa [updateArrEnv, hne] using hrep id b hid
      | some aDst =>
        have hbitse : bits2 = aDst.width :=
          Option.some.inj (hDstW.symm.trans (halloc.width_eq haDst))
        have hvfit' : fitsWidth aDst.width (value.eval st) := by
          rw [← hbitse]
          exact hvfit
        have hsrcfits : ∀ j, j < (st.2 src).len →
            fitsWidth aDst.width ((st.2 src).data j) := by
          intro j hj
          have h1 := htyped.2 src bits2 j hSrcW hj
          rwa [hbitse] at h1
        have hcapDer : (st.2 src).len ≤ aDst.capacity := by
          cases haSrc : allocOf src with
          | none => exact hCap st hvalid htyped haDst
          | some aSrc =>
            have h1 : (st.2 src).len ≤ aSrc.capacity :=
              (hrep src aSrc haSrc).len_le_capacity
            have e1 := halloc.capacity_eq haSrc
            have e2 := halloc.capacity_eq haDst
            omega
        have hrepDst := hrep dst aDst haDst
        obtain ⟨hd, hhd⟩ := exists_handle_family
          (fun ci hci k hk => hready dst aDst haDst ci hci k hk)
        obtain ⟨s1, trace1, hruns1, rfl, hrepw, -, -⟩ := writeCellsFrom_runs
          (a := aDst)
          (vals := fun k => if k < (st.2 src).len then
            (if k = idx.eval st then value.eval st else (st.2 src).data k) else 0)
          (n := aDst.capacity) (start := 0)
          hrepDst.zeroExtend (by show 0 + aDst.capacity ≤ aDst.capacity; omega)
          (fun i _ _ => by
            by_cases hin : i < (st.2 src).len
            · by_cases hii : i = idx.eval st
              · simp only [ite_eq_left hin, ite_eq_left hii]
                exact hvfit'
              · simp only [ite_eq_left hin, ite_eq_right hii]
                exact hsrcfits i hin
            · simp only [ite_eq_right hin]
              exact Nat.pow_pos (by decide))
          (fun ci hci k hk => (hhd ci hci k hk).1)
          (fun ci hci k hk => (hhd ci hci k hk).2)
        have hlenw : ((st.2 src).write (idx.eval st) (value.eval st)).len =
            (st.2 src).len := rfl
        have hdstRep : CollectionArrayRep aDst
            ((st.2 src).write (idx.eval st) (value.eval st))
            (writeCellsFrom aDst
              (fun k => if k < (st.2 src).len then
                (if k = idx.eval st then value.eval st else (st.2 src).data k) else 0)
              s 0 aDst.capacity) :=
          hrepw.of_writtenArr_full rfl rfl hcapDer
            (fun j hj => by
              have hj' : j < (st.2 src).len := hj
              show (if j = idx.eval st then value.eval st else (st.2 src).data j) =
                (if j < (st.2 src).len then
                  (if j = idx.eval st then value.eval st else (st.2 src).data j) else 0)
              rw [ite_eq_left hj'])
            (fun j hjge _ => by
              show (if j < (st.2 src).len then
                  (if j = idx.eval st then value.eval st else (st.2 src).data j) else 0) = 0
              rw [ite_eq_right (by omega)])
            (fun j hj => by
              have h1 : ((st.2 src).write (idx.eval st) (value.eval st)).data j =
                  if j = idx.eval st then value.eval st else (st.2 src).data j := by
                simp [ArrVal.write]
              rw [h1]
              by_cases hii : j = idx.eval st
              · rw [ite_eq_left hii]
                exact hvfit'
              · rw [ite_eq_right hii]
                exact hsrcfits j hj)
        have hrep1 : CollectionReps allocOf
            (st.1, updateArrEnv st.2 dst
              ((st.2 src).write (idx.eval st) (value.eval st)))
            (writeCellsFrom aDst
              (fun k => if k < (st.2 src).len then
                (if k = idx.eval st then value.eval st else (st.2 src).data k) else 0)
              s 0 aDst.capacity) := by
          intro id b hid
          by_cases hidd : id = dst
          · subst hidd
            have hba : b = aDst := Option.some.inj (hid.symm.trans haDst)
            subst hba
            simpa [updateArrEnv] using hdstRep
          · have hframe : CollectionArrayRep b (st.2 id)
                (writeCellsFrom aDst
                  (fun k => if k < (st.2 src).len then
                    (if k = idx.eval st then value.eval st else (st.2 src).data k) else 0)
                  s 0 aDst.capacity) :=
              writeCellsFrom_frame_other
                (halloc.nonoverlap haDst hid (Ne.symm hidd)) (hrep id b hid)
                (by omega)
            simpa [updateArrEnv, hidd] using hframe
        have hready1 : CellHandlesReady allocOf
            (writeCellsFrom aDst
              (fun k => if k < (st.2 src).len then
                (if k = idx.eval st then value.eval st else (st.2 src).data k) else 0)
              s 0 aDst.capacity) :=
          CellHandlesReady.of_handles_views_eq
            (writeCellsFrom_handles aDst _) (writeCellsFrom_views aDst _) hready
        obtain ⟨s', trace2, hruns2, hrep', hready', htyped'⟩ :=
          ih fuel _ _ st' result hvalid1 htyped1 hrep1 hready1 hrun1
        exact ⟨s', trace1 ++ trace2, hruns1.append hruns2, hrep', hready',
          htyped'⟩
  | @arraySwap retEnsures facts dst src i j next out hNe hAvI hAvJ hBoundI hBoundJ hNext
      hWidths hCap hNextByte ih =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      obtain ⟨bits, hDstW, hSrcW⟩ := hWidths
      have hltI : i.eval st < (st.2 src).len :=
        proveArrPoint_sound facts _ st hBoundI hvalid
      have hltJ : j.eval st < (st.2 src).len :=
        proveArrPoint_sound facts _ st hBoundJ hvalid
      have htyped1 : WellTypedArrState widths
          (st.1, updateArrEnv st.2 dst ((st.2 src).swap (i.eval st) (j.eval st))) :=
        arraySwap_preserves_wellTyped widths st dst src _ _ bits htyped
          hDstW hSrcW hltI hltJ
      have hrun1 : next.runAux fuel
          (st.1, updateArrEnv st.2 dst ((st.2 src).swap (i.eval st) (j.eval st))) =
          some (st', result) := by
        simp [ArrFlow.runAux, hltI, hltJ] at hrun
        exact hrun
      have hvalid1 := arraySwap_facts_holds hNe hAvI hAvJ hltI hltJ hvalid
      cases haDst : allocOf dst with
      | none =>
        refine ih fuel _ s st' result hvalid1 htyped1 ?_ hready hrun1
        intro id b hid
        have hne : id ≠ dst := by
          rintro rfl
          rw [haDst] at hid
          cases hid
        simpa [updateArrEnv, hne] using hrep id b hid
      | some aDst =>
        have hbitse : bits = aDst.width :=
          Option.some.inj (hDstW.symm.trans (halloc.width_eq haDst))
        have hsrcFits : (st.2 src).Fits bits :=
          fun k hk => htyped.2 src bits k hSrcW hk
        have hswapFits := ArrVal.swap_fits (st.2 src) bits (i.eval st)
          (j.eval st) hsrcFits hltI hltJ
        have hcapDer : (st.2 src).len ≤ aDst.capacity := by
          cases haSrc : allocOf src with
          | none => exact hCap st hvalid htyped haDst
          | some aSrc =>
            have h1 : (st.2 src).len ≤ aSrc.capacity :=
              (hrep src aSrc haSrc).len_le_capacity
            have e1 := halloc.capacity_eq haSrc
            have e2 := halloc.capacity_eq haDst
            omega
        have hrepDst := hrep dst aDst haDst
        obtain ⟨hd, hhd⟩ := exists_handle_family
          (fun ci hci k hk => hready dst aDst haDst ci hci k hk)
        obtain ⟨s1, trace1, hruns1, rfl, hrepw, -, -⟩ := writeCellsFrom_runs
          (a := aDst)
          (vals := fun k => if k < (st.2 src).len then
            ((st.2 src).swap (i.eval st) (j.eval st)).data k else 0)
          (n := aDst.capacity) (start := 0)
          hrepDst.zeroExtend (by show 0 + aDst.capacity ≤ aDst.capacity; omega)
          (fun i _ _ => by
            by_cases hin : i < (st.2 src).len
            · simp only [ite_eq_left hin]
              have h1 := hswapFits i hin
              rwa [hbitse] at h1
            · simp only [ite_eq_right hin]
              exact Nat.pow_pos (by decide))
          (fun ci hci k hk => (hhd ci hci k hk).1)
          (fun ci hci k hk => (hhd ci hci k hk).2)
        have hlenw : ((st.2 src).swap (i.eval st) (j.eval st)).len =
            (st.2 src).len := rfl
        have hdstRep : CollectionArrayRep aDst
            ((st.2 src).swap (i.eval st) (j.eval st))
            (writeCellsFrom aDst
              (fun k => if k < (st.2 src).len then
                ((st.2 src).swap (i.eval st) (j.eval st)).data k else 0)
              s 0 aDst.capacity) :=
          hrepw.of_writtenArr_full rfl rfl hcapDer
            (fun m hm => by
              have hm' : m < (st.2 src).len := hm
              show ((st.2 src).swap (i.eval st) (j.eval st)).data m =
                (if m < (st.2 src).len then
                  ((st.2 src).swap (i.eval st) (j.eval st)).data m else 0)
              rw [ite_eq_left hm'])
            (fun m hmge _ => by
              have hmge' : (st.2 src).len ≤ m := hmge
              show (if m < (st.2 src).len then
                  ((st.2 src).swap (i.eval st) (j.eval st)).data m else 0) = 0
              rw [ite_eq_right (by omega)])
            (fun m hm => by
              have h1 := hswapFits m hm
              rwa [hbitse] at h1)
        have hrep1 : CollectionReps allocOf
            (st.1, updateArrEnv st.2 dst
              ((st.2 src).swap (i.eval st) (j.eval st)))
            (writeCellsFrom aDst
              (fun k => if k < (st.2 src).len then
                ((st.2 src).swap (i.eval st) (j.eval st)).data k else 0)
              s 0 aDst.capacity) := by
          intro id b hid
          by_cases hidd : id = dst
          · subst hidd
            have hba : b = aDst := Option.some.inj (hid.symm.trans haDst)
            subst hba
            simpa [updateArrEnv] using hdstRep
          · have hframe : CollectionArrayRep b (st.2 id)
                (writeCellsFrom aDst
                  (fun k => if k < (st.2 src).len then
                    ((st.2 src).swap (i.eval st) (j.eval st)).data k else 0)
                  s 0 aDst.capacity) :=
              writeCellsFrom_frame_other
                (halloc.nonoverlap haDst hid (Ne.symm hidd)) (hrep id b hid)
                (by omega)
            simpa [updateArrEnv, hidd] using hframe
        have hready1 : CellHandlesReady allocOf
            (writeCellsFrom aDst
              (fun k => if k < (st.2 src).len then
                ((st.2 src).swap (i.eval st) (j.eval st)).data k else 0)
              s 0 aDst.capacity) :=
          CellHandlesReady.of_handles_views_eq
            (writeCellsFrom_handles aDst _) (writeCellsFrom_views aDst _) hready
        obtain ⟨s', trace2, hruns2, hrep', hready', htyped'⟩ :=
          ih fuel _ _ st' result hvalid1 htyped1 hrep1 hready1 hrun1
        exact ⟨s', trace1 ++ trace2, hruns1.append hruns2, hrep', hready',
          htyped'⟩
  | @arrayCopy retEnsures facts dst src next out hNe hNext hWidths hCap hNextByte ih =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      obtain ⟨bits, hDstW, hSrcW⟩ := hWidths
      have htyped1 : WellTypedArrState widths
          (st.1, updateArrEnv st.2 dst (st.2 src)) :=
        arrayCopy_preserves_wellTyped widths st dst src bits htyped hDstW hSrcW
      have hrun1 : next.runAux fuel
          (st.1, updateArrEnv st.2 dst (st.2 src)) = some (st', result) := by
        simpa [ArrFlow.runAux] using hrun
      have hvalid1 := arrayCopy_facts_holds hNe hvalid
      cases haDst : allocOf dst with
      | none =>
        refine ih fuel _ s st' result hvalid1 htyped1 ?_ hready hrun1
        intro id b hid
        have hne : id ≠ dst := by
          rintro rfl
          rw [haDst] at hid
          cases hid
        simpa [updateArrEnv, hne] using hrep id b hid
      | some aDst =>
        have hbitse : bits = aDst.width :=
          Option.some.inj (hDstW.symm.trans (halloc.width_eq haDst))
        have hsrcfits : ∀ j, j < (st.2 src).len →
            fitsWidth aDst.width ((st.2 src).data j) := by
          intro j hj
          have h1 := htyped.2 src bits j hSrcW hj
          rwa [hbitse] at h1
        have hcapDer : (st.2 src).len ≤ aDst.capacity := by
          cases haSrc : allocOf src with
          | none => exact hCap st hvalid htyped haDst
          | some aSrc =>
            have h1 : (st.2 src).len ≤ aSrc.capacity :=
              (hrep src aSrc haSrc).len_le_capacity
            have e1 := halloc.capacity_eq haSrc
            have e2 := halloc.capacity_eq haDst
            omega
        have hrepDst := hrep dst aDst haDst
        obtain ⟨hd, hhd⟩ := exists_handle_family
          (fun ci hci k hk => hready dst aDst haDst ci hci k hk)
        obtain ⟨s1, trace1, hruns1, rfl, hrepw, -, -⟩ := writeCellsFrom_runs
          (a := aDst)
          (vals := fun k => if k < (st.2 src).len then (st.2 src).data k else 0)
          (n := aDst.capacity) (start := 0)
          hrepDst.zeroExtend (by show 0 + aDst.capacity ≤ aDst.capacity; omega)
          (fun i _ _ => by
            by_cases hin : i < (st.2 src).len
            · simp only [ite_eq_left hin]
              exact hsrcfits i hin
            · simp only [ite_eq_right hin]
              exact Nat.pow_pos (by decide))
          (fun ci hci k hk => (hhd ci hci k hk).1)
          (fun ci hci k hk => (hhd ci hci k hk).2)
        have hdstRep : CollectionArrayRep aDst (st.2 src)
            (writeCellsFrom aDst
              (fun k => if k < (st.2 src).len then (st.2 src).data k else 0)
              s 0 aDst.capacity) :=
          hrepw.of_writtenArr_full rfl rfl hcapDer
            (fun j hj => by
              show (st.2 src).data j =
                (if j < (st.2 src).len then (st.2 src).data j else 0)
              rw [ite_eq_left hj])
            (fun j hjge _ => by
              show (if j < (st.2 src).len then (st.2 src).data j else 0) = 0
              rw [ite_eq_right (by omega)])
            (fun j hj => hsrcfits j hj)
        have hrep1 : CollectionReps allocOf
            (st.1, updateArrEnv st.2 dst (st.2 src))
            (writeCellsFrom aDst
              (fun k => if k < (st.2 src).len then (st.2 src).data k else 0)
              s 0 aDst.capacity) := by
          intro id b hid
          by_cases hidd : id = dst
          · subst hidd
            have hba : b = aDst := Option.some.inj (hid.symm.trans haDst)
            subst hba
            simpa [updateArrEnv] using hdstRep
          · have hframe : CollectionArrayRep b (st.2 id)
                (writeCellsFrom aDst
                  (fun k => if k < (st.2 src).len then (st.2 src).data k else 0)
                  s 0 aDst.capacity) :=
              writeCellsFrom_frame_other
                (halloc.nonoverlap haDst hid (Ne.symm hidd)) (hrep id b hid)
                (by omega)
            simpa [updateArrEnv, hidd] using hframe
        have hready1 : CellHandlesReady allocOf
            (writeCellsFrom aDst
              (fun k => if k < (st.2 src).len then (st.2 src).data k else 0)
              s 0 aDst.capacity) :=
          CellHandlesReady.of_handles_views_eq
            (writeCellsFrom_handles aDst _) (writeCellsFrom_views aDst _) hready
        obtain ⟨s', trace2, hruns2, hrep', hready', htyped'⟩ :=
          ih fuel _ _ st' result hvalid1 htyped1 hrep1 hready1 hrun1
        exact ⟨s', trace1 ++ trace2, hruns1.append hruns2, hrep', hready',
          htyped'⟩
  | @whileLoop retEnsures facts guard invs measure body updates arrUpdates next outBody out
      hDec hMeasV hMeasA hSafe hInit hBody hPres hNext
      hScalarFit hArrEq hCapUpdates hArrNodup hBodyByte hNextByte ihBody ihNext =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      have hBodyRealizes : ∀ (stC : ArrState) (sC : Core.State)
          (st' : ArrState) (result : Option Nat),
          (∀ f ∈ (guard :: invs ++
            filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)),
            f.Holds stC) →
          WellTypedArrState widths stC → CollectionReps allocOf stC sC →
          CellHandlesReady allocOf sC →
          body.runAux fuel stC = some (st', result) →
          ∃ s' trace, Core.Runs sC trace s' ∧ CollectionReps allocOf st' s' ∧
            CellHandlesReady allocOf s' ∧ WellTypedArrState widths st' :=
        fun stC sC st' result hv ht hr hreadyC hrunB =>
          ihBody fuel stC sC st' result hv ht hr hreadyC hrunB
      have hBodySafe : ∀ (stC : ArrState),
          (∀ f ∈ (guard :: invs ++
            filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)),
            f.Holds stC) →
          body.runAux fuel stC ≠ none ∧
          (∀ st', body.runAux fuel stC = some (st', none) →
            ∃ outB, outBody = some outB ∧ ∀ f ∈ outB, f.Holds st') :=
        fun stC hv => hBody.safe_and_cont fuel stC hv
      simp only [ArrFlow.runAux] at hrun
      obtain ⟨⟨st1, r1⟩, hW2, hCont⟩ := Option.bind_eq_some_iff.mp hrun
      have hInvs0 : ∀ inv ∈ invs, inv.Holds st :=
        fun inv hinv => proveArrPoint_sound facts inv st (hInit inv hinv) hvalid
      have hFr0 : ∀ f ∈ filterArrAvoidsArrs
          (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts),
          f.Holds st :=
        filterArrAvoidsArrs_holds
          (filterArrAvoidsVars_holds hvalid (fun k _ => rfl))
          (fun k _ => rfl)
      obtain ⟨s1, trace1, hruns1, hrep1, hready1, htyped1, hExit⟩ :=
        whileLoop_byte_trace halloc hDec hMeasV hMeasA hSafe hInit hPres
          (fun stC ht hout hex id e hmem bits hb =>
            hScalarFit stC ht hout hex id e hmem bits hb)
          hArrEq hCapUpdates hArrNodup fuel hBodyRealizes hBodySafe
          (measure.eval st + 1) st s st1 r1 hInvs0 hFr0 htyped hrep hready
          (Nat.lt_succ_self _) hW2
      cases r1 with
      | some v =>
        obtain ⟨rfl, rfl⟩ := hCont
        exact ⟨s1, trace1, hruns1, hrep1, hready1, htyped1⟩
      | none =>
        obtain ⟨hInvs1, hFr1, hNg⟩ := hExit rfl
        have hnextValid : ∀ f ∈ (.not guard :: invs ++
            filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (body.assignedVars ++ updates.map Prod.fst) facts)),
            f.Holds st1 := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact hNg
          · rcases List.mem_append.mp hf1 with hI | hF
            · exact hInvs1 f hI
            · exact hFr1 f hF
        obtain ⟨s', trace2, hruns2, hrep', hready', htyped'⟩ :=
          ihNext fuel st1 s1 st' result hnextValid htyped1 hrep1
            hready1 hCont
        exact ⟨s', trace1 ++ trace2, hruns1.append hruns2, hrep', hready',
          htyped'⟩
  | @forRange retEnsures facts idx lo hi invs body updates arrUpdates next outBody out
      hIdxNotInBody hIdxNotInUpd hLoAvVars hHiAvVars hLoAvArrs hHiAvArrs
      hSafeInvs hEntry hInit hBody hPres hNext
      hIdxFit hScalarFit hArrEq hCapUpdates hArrNodup hBodyByte hNextByte ihBody ihNext =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      have hBodyRealizes : ∀ (stC : ArrState) (sC : Core.State)
          (st' : ArrState) (result : Option Nat),
          (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
            filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst))
                facts)), f.Holds stC) →
          WellTypedArrState widths stC → CollectionReps allocOf stC sC →
          CellHandlesReady allocOf sC →
          body.runAux fuel stC = some (st', result) →
          ∃ s' trace, Core.Runs sC trace s' ∧ CollectionReps allocOf st' s' ∧
            CellHandlesReady allocOf s' ∧ WellTypedArrState widths st' :=
        fun stC sC st' result hv ht hr hreadyC hrunB =>
          ihBody fuel stC sC st' result hv ht hr hreadyC hrunB
      have hBodySafe : ∀ (stC : ArrState),
          (∀ f ∈ (.le lo (.var idx) :: .lt (.var idx) hi :: invs ++
            filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst))
                facts)), f.Holds stC) →
          body.runAux fuel stC ≠ none ∧
          (∀ st', body.runAux fuel stC = some (st', none) →
            ∃ outB, outBody = some outB ∧ ∀ f ∈ outB, f.Holds st') :=
        fun stC hv => hBody.safe_and_cont fuel stC hv
      have hEntryLe : lo.eval st ≤ hi.eval st :=
        proveArrPoint_sound facts _ st hEntry hvalid
      have htyped0 : WellTypedArrState widths
          (updateEnv st.1 idx (lo.eval st), st.2) :=
        updateEnv_preserves_wellTyped widths st idx _ htyped
          (fun bits hb => hIdxFit st hvalid htyped bits hb)
      have hLoEq0 : lo.eval (updateEnv st.1 idx (lo.eval st), st.2) =
          lo.eval st :=
        arrTerm_eval_congr_var.arrExpr_eval_congr_var
          (hLoAvVars idx List.mem_cons_self)
          (fun k hk => by simp [updateEnv, hk])
      have hHiEq0 : hi.eval (updateEnv st.1 idx (lo.eval st), st.2) =
          hi.eval st :=
        arrTerm_eval_congr_var.arrExpr_eval_congr_var
          (hHiAvVars idx List.mem_cons_self)
          (fun k hk => by simp [updateEnv, hk])
      have hvalid0 : ∀ f ∈ (.eq (.var idx) lo ::
          filterArrAvoidsVars [idx] facts),
          f.Holds (updateEnv st.1 idx (lo.eval st), st.2) := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · simp only [ArrProp.Holds, ArrExpr.eval]
          rw [hLoEq0]
          simp [updateEnv]
        · exact filterArrAvoidsVars_holds hvalid (fun k hk => by
            have hNe : k ≠ idx := by
              intro h
              apply hk
              rw [h]
              exact List.mem_cons_self
            simp [updateEnv, hNe]) f hf
      have hInvs0 : ∀ inv ∈ invs,
          inv.Holds (updateEnv st.1 idx (lo.eval st), st.2) :=
        fun inv hinv => proveArrPoint_sound _ inv _
          (hInit inv hinv) hvalid0
      have hFr0 : ∀ f ∈ filterArrAvoidsArrs
          (body.assignedArrs ++ arrUpdates.map Prod.fst)
          (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst))
            facts),
          f.Holds (updateEnv st.1 idx (lo.eval st), st.2) :=
        filterArrAvoidsArrs_holds
          (filterArrAvoidsVars_holds hvalid (fun k hk => by
            have hNe : k ≠ idx := fun h => hk (List.mem_cons.mpr (Or.inl h))
            simp [updateEnv, hNe]))
          (fun k _ => rfl)
      simp only [ArrFlow.runAux] at hrun
      obtain ⟨⟨st1, r1⟩, hF, hCont⟩ := Option.bind_eq_some_iff.mp hrun
      obtain ⟨s1, trace1, hruns1, hrep1, hready1, htyped1, hExit⟩ :=
        forRange_byte_trace halloc hIdxNotInBody hLoAvVars hHiAvVars
          hLoAvArrs hHiAvArrs hSafeInvs hPres
          (fun stC ht hout hex id e hmem bits hb =>
            hScalarFit stC ht hout hex id e hmem bits hb)
          hArrEq hCapUpdates hArrNodup fuel hBodyRealizes hBodySafe
          (hi.eval st - lo.eval st) (lo.eval st) (hi.eval st)
          (updateEnv st.1 idx (lo.eval st), st.2) s st1 r1
          (by simp [updateEnv]; omega)
          hLoEq0 hHiEq0 (by simp [updateEnv])
          hInvs0 hFr0 htyped0 hrep hready hF
      cases r1 with
      | some v =>
        obtain ⟨rfl, rfl⟩ := hCont
        exact ⟨s1, trace1, hruns1, hrep1, hready1, htyped1⟩
      | none =>
        obtain ⟨hInvs1, hFr1, hIdxEq1⟩ := hExit rfl
        have hHi1 : hi.eval st1 = hi.eval st := by
          have hpres := runArrFor_preserves idx (body.runAux fuel)
            body.assignedVars body.assignedArrs
            (fun sC s' rC hrunC => ArrFlow.runAux_preserves_unassigned fuel sC s'
              rC body hrunC)
            updates arrUpdates (hi.eval st - lo.eval st)
            (updateEnv st.1 idx (lo.eval st), st.2) st1 none hF
          have h1 : hi.eval st1 =
              hi.eval (updateEnv st.1 idx (lo.eval st), st.2) :=
            arrExpr_eval_congr_both hi
              (idx :: (body.assignedVars ++ updates.map Prod.fst))
              (body.assignedArrs ++ arrUpdates.map Prod.fst)
              st1.1 (updateEnv st.1 idx (lo.eval st)) st1.2 st.2
              hHiAvVars hHiAvArrs
              (fun v hv => (hpres.1 v hv).symm)
              (fun a ha => (hpres.2 a ha).symm)
          exact h1.trans hHiEq0
        have hnextValid : ∀ f ∈ (.eq (.var idx) hi :: invs ++
            filterArrAvoidsArrs (body.assignedArrs ++ arrUpdates.map Prod.fst)
              (filterArrAvoidsVars (idx :: (body.assignedVars ++ updates.map Prod.fst))
                facts)), f.Holds st1 := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf1
          · simp only [ArrProp.Holds, ArrExpr.eval]
            rw [hIdxEq1, hHi1]
          · rcases List.mem_append.mp hf1 with hI | hF2
            · exact hInvs1 f hI
            · exact hFr1 f hF2
        obtain ⟨s', trace2, hruns2, hrep', hready', htyped'⟩ :=
          ihNext fuel st1 s1 st' result hnextValid htyped1 hrep1
            hready1 hCont
        exact ⟨s', trace1 ++ trace2, hruns1.append hruns2, hrep', hready',
          htyped'⟩
  | @call retEnsures facts callee scalarArgs arrayArgs resultId outputs pres posts body next out
      hCall hNext retEnsuresBody factsBody outBody hBodyAcc hBodyWidth hBodyFacts
      hBodyByte hScalarFit hArrayEq hOutputsEq hResultFit hCapIn hCapOut hNextByte ihBody ihNext =>
      intro fuel st s st' result hvalid htyped hrep hready hrun
      have htypedInput : WellTypedArrState widths
          (arrCallInputState scalarArgs arrayArgs st) :=
        arrCallInputState_preserves_wellTyped widths scalarArgs arrayArgs st
          htyped (fun id e hmem bits hb =>
            hScalarFit st hvalid htyped id e hmem bits hb) hArrayEq
      obtain ⟨s1, trace1, hruns1, hrep1, hready1⟩ :=
        copyFold_trace halloc st arrayArgs st.2 s
          (fun p hp a ha => by
            cases hp' : allocOf p.2 with
            | none => exact hCapIn p.1 p.2 hp st htyped ha
            | some aSrc =>
              have h1 : (st.2 p.2).len ≤ aSrc.capacity :=
                (hrep p.2 aSrc hp').len_le_capacity
              have e1 := halloc.capacity_eq hp'
              have e2 := halloc.capacity_eq ha
              omega)
          (fun p hp a ha j hj =>
            htyped.2 p.2 a.width j
              (hArrayEq p.1 p.2 hp a.width (halloc.width_eq ha)) hj)
          hrep hready
      cases hBodyRun : body.runAux fuel (arrCallInputState scalarArgs arrayArgs st) with
      | none =>
        simp [ArrFlow.runAux, hBodyRun] at hrun
      | some p =>
        rcases p with ⟨calleeSt, rB⟩
        obtain ⟨s2, traceB, hrunsB, hrepB, hreadyB, htypedB⟩ :=
          ihBody fuel _ s1 calleeSt rB (hBodyFacts st hvalid)
            htypedInput hrep1 hready1 hBodyRun
        cases rB with
        | none =>
          obtain ⟨s3, traceR, hrunsR, hrepRestore, hready3⟩ :=
            restoreFold_trace halloc st
              (arrayArgs.map Prod.fst ++ body.assignedArrs) calleeSt.2 s2
              (fun id _ a ha => (hrep id a ha).len_le_capacity)
              (fun id _ a ha j hj =>
                htyped.2 id a.width j (halloc.width_eq ha) hj)
              hrepB hreadyB
          have hrepCaller : CollectionReps allocOf st s3 := by
            intro id b hid
            by_cases hidR : id ∈ (arrayArgs.map Prod.fst ++ body.assignedArrs)
            · have h := hrepRestore id b hid
              simpa [hidR] using h
            · have hIdLog : calleeSt.2 id = st.2 id := by
                have h1 := arrCallInputState_arr scalarArgs arrayArgs st id
                  (fun hmem => hidR (List.mem_append_left _ hmem))
                have h2 := (ArrFlow.runAux_preserves_unassigned fuel _
                  calleeSt none body hBodyRun).2 id
                  (fun hmem => hidR (List.mem_append_right _ hmem))
                exact h2.symm.trans h1
              have h := hrepRestore id b hid
              simpa [hidR, hIdLog] using h
          have hrunNext : next.runAux fuel st = some (st', result) := by
            simpa [ArrFlow.runAux, hBodyRun] using hrun
          obtain ⟨callSt, hCallRun, hPost, hFrame⟩ := hCall fuel st hvalid
          have hcallSt : callSt = st := by
            unfold ArrFlow.runCallAux at hCallRun
            rw [hBodyRun] at hCallRun
            exact Option.some.inj hCallRun.symm
          rw [hcallSt] at hPost hFrame
          have hnextValid : ∀ f ∈ (posts ++
              filterArrAvoidsArrs
                (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
                (filterArrAvoidsVars
                  (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts)),
              f.Holds st := by
            intro f hf
            rcases List.mem_append.mp hf with h1 | h2
            · exact hPost f h1
            · exact hFrame f h2
          obtain ⟨s', traceN, hrunsN, hrep', hready', htyped'⟩ :=
            ihNext fuel st s3 st' result hnextValid htyped hrepCaller
              hready3 hrunNext
          exact ⟨s', (trace1 ++ traceB ++ traceR) ++ traceN,
            ((hruns1.append hrunsB).append hrunsR).append hrunsN, hrep',
            hready', htyped'⟩
        | some resultVal =>
          obtain ⟨s3, traceO, hrunsO, hrepOut, hready3⟩ :=
            copyFold_trace halloc calleeSt outputs calleeSt.2 s2
              (fun p hp a ha => by
                cases hp' : allocOf p.2 with
                | none => exact hCapOut p.1 p.2 hp calleeSt htypedB ha
                | some aSrc =>
                  have h1 : (calleeSt.2 p.2).len ≤ aSrc.capacity :=
                    (hrepB p.2 aSrc hp').len_le_capacity
                  have e1 := halloc.capacity_eq hp'
                  have e2 := halloc.capacity_eq ha
                  omega)
              (fun p hp a ha j hj =>
                htypedB.2 p.2 a.width j
                  (hOutputsEq p.1 p.2 hp a.width (halloc.width_eq ha)) hj)
              hrepB hreadyB
          have hrepOutState : CollectionReps allocOf
              (arrCallOutputState resultId outputs resultVal st calleeSt) s3 :=
            hrepOut
          obtain ⟨callSt, hCallRun, hPost, hFrame⟩ := hCall fuel st hvalid
          have hcallSt : callSt =
              arrCallOutputState resultId outputs resultVal st calleeSt := by
            unfold ArrFlow.runCallAux at hCallRun
            rw [hBodyRun] at hCallRun
            exact Option.some.inj hCallRun.symm
          rw [hcallSt] at hPost hFrame
          have hnextValid : ∀ f ∈ (posts ++
              filterArrAvoidsArrs
                (arrayArgs.map Prod.fst ++ body.assignedArrs ++ outputs.map Prod.fst)
                (filterArrAvoidsVars
                  (resultId :: (scalarArgs.map Prod.fst ++ body.assignedVars)) facts)),
              f.Holds (arrCallOutputState resultId outputs resultVal st calleeSt) := by
            intro f hf
            rcases List.mem_append.mp hf with h1 | h2
            · exact hPost f h1
            · exact hFrame f h2
          have htypedOut : WellTypedArrState widths
              (arrCallOutputState resultId outputs resultVal st calleeSt) :=
            arrCallOutputState_preserves_wellTyped widths resultId outputs
              resultVal st calleeSt htypedB
              (hResultFit fuel st calleeSt resultVal hvalid hBodyRun)
              hOutputsEq
          have hrunNext : next.runAux fuel
              (arrCallOutputState resultId outputs resultVal st calleeSt) =
              some (st', result) := by
            simpa [ArrFlow.runAux, hBodyRun] using hrun
          obtain ⟨s', traceN, hrunsN, hrep', hready', htyped'⟩ :=
            ihNext fuel _ s3 st' result hnextValid htypedOut
              hrepOutState hready3 hrunNext
          exact ⟨s', (trace1 ++ traceB ++ traceO) ++ traceN,
            ((hruns1.append hrunsB).append hrunsO).append hrunsN, hrep',
            hready', htyped'⟩

/-- Composed byte-machine safety: a `ByteContracts` derivation together
with Task 3's width contracts gives a checked trace realizing the flow,
preserving well-typedness (Task 3), representations, handle readiness, and
owners/live references/compatible views. -/
theorem composed_byte_safety {allocOf : Nat → Option CollectionArrayAlloc}
    {widths : ArrWidthCtx} {bound : Nat} {flow : ArrFlow}
    {retEnsures : ArrExpr → List ArrProp} {facts : List ArrProp}
    {out : Option (List ArrProp)}
    (accepted : ArrAccepted retEnsures facts flow out)
    (hcontracts : ArrFlow.WidthContracts widths facts flow)
    (hB : ByteContracts allocOf widths accepted)
    {fuel : Nat} {st st' : ArrState} {s : Core.State} {result : Option Nat}
    (halloc : AllocMapValid allocOf widths bound)
    (hvalid : ∀ f ∈ facts, f.Holds st) (htyped : WellTypedArrState widths st)
    (hrep : CollectionReps allocOf st s) (hready : CellHandlesReady allocOf s)
    (hown : s.OwnersValid) (hlive : s.ReferencesLive)
    (hcompat : s.ViewsCompatible)
    (hrun : flow.runAux fuel st = some (st', result)) :
    WellTypedArrState widths st' ∧
      ∃ s' trace, Core.Runs s trace s' ∧ CollectionReps allocOf st' s' ∧
        CellHandlesReady allocOf s' ∧ s'.OwnersValid ∧ s'.ReferencesLive ∧
        s'.ViewsCompatible := by
  have htyped' := ArrFlow.runAux_preserves_wellTyped accepted hcontracts
    fuel st st' result htyped hvalid hrun
  obtain ⟨s', trace, hruns, hrep', hready', -⟩ :=
    byteContracts_preserves halloc hB fuel st s st' result hvalid htyped hrep
      hready hrun
  exact ⟨htyped', s', trace, hruns, hrep', hready',
    hruns.owners_valid hown, hruns.references_live hown hlive,
    hruns.views_compatible hcompat⟩

/-! ## Capacity edge examples -/

example (a : CollectionArrayAlloc) (hpos : 0 < a.capacity) :
    a.cellBase (a.capacity - 1) + 8 ≤ a.regionEnd :=
  cellBase_add_eight_le_regionEnd a (by omega)

example (a : CollectionArrayAlloc) :
    a.cellBase a.capacity = a.regionEnd := by
  simp [CollectionArrayAlloc.cellBase, CollectionArrayAlloc.regionEnd,
    CollectionArrayAlloc.regionSize]

example {s : Core.State} {a : CollectionArrayAlloc} {arr : ArrVal}
    (h : CollectionArrayRep a arr s) (hcap : a.capacity = 0) :
    s.byte ⟨a.owner, a.base⟩ = none := by
  have h1 := h.byte_at_regionEnd_none
  have hreg : a.regionEnd = a.base := by
    simp [CollectionArrayAlloc.regionEnd, CollectionArrayAlloc.regionSize, hcap]
  rwa [hreg] at h1

/-! ## RED tests: loop update folds -/

example {allocOf : Nat → Option CollectionArrayAlloc} {widths : ArrWidthCtx}
    {bound : Nat} (halloc : AllocMapValid allocOf widths bound)
    (envU : Env) (orig : ArrEnv) (L R : List (Nat × Nat)) (s : Core.State)
    (hnodup : ((R ++ L).map Prod.fst).Nodup)
    (hcap : ∀ p ∈ L, ∀ {a}, allocOf p.1 = some a → (orig p.2).len ≤ a.capacity)
    (hfit : ∀ p ∈ L, ∀ {a}, allocOf p.1 = some a → ∀ j, j < (orig p.2).len →
      fitsWidth a.width ((orig p.2).data j))
    (hrep : CollectionReps allocOf (envU, arrUpdatesLogical orig R) s)
    (hready : CellHandlesReady allocOf s) :
    ∃ s' trace, Core.Runs s trace s' ∧
      CollectionReps allocOf (envU, arrUpdatesLogical orig (R ++ L)) s' ∧
      CellHandlesReady allocOf s' :=
  copyUpdates_trace halloc envU orig hnodup hcap hfit hrep hready

example (e : ArrExpr) (vars arrs : List Nat) (env1 env2 : Env) (ae1 ae2 : ArrEnv)
    (hAvV : ∀ v ∈ vars, e.avoidsVar v = true)
    (hAvA : ∀ a ∈ arrs, e.avoidsArr a = true)
    (hEqV : ∀ k, k ∉ vars → env1 k = env2 k)
    (hEqA : ∀ k, k ∉ arrs → ae1 k = ae2 k) :
    e.eval (env1, ae1) = e.eval (env2, ae2) :=
  arrExpr_eval_congr_both e vars arrs env1 env2 ae1 ae2 hAvV hAvA hEqV hEqA

example {allocOf : Nat → Option CollectionArrayAlloc} {widths : ArrWidthCtx}
    {bound : Nat} (halloc : AllocMapValid allocOf widths bound)
    {retEnsures : ArrExpr → List ArrProp} {facts : List ArrProp}
    {flow : ArrFlow} {out : Option (List ArrProp)}
    {accepted : ArrAccepted retEnsures facts flow out}
    (hB : ByteContracts allocOf widths accepted)
    {fuel : Nat} {st st' : ArrState} {s : Core.State} {result : Option Nat}
    (hvalid : ∀ f ∈ facts, f.Holds st) (htyped : WellTypedArrState widths st)
    (hrep : CollectionReps allocOf st s) (hready : CellHandlesReady allocOf s)
    (hrun : flow.runAux fuel st = some (st', result)) :
    ∃ s' trace, Core.Runs s trace s' ∧ CollectionReps allocOf st' s' ∧
      CellHandlesReady allocOf s' ∧ WellTypedArrState widths st' :=
  byteContracts_preserves halloc hB fuel st s st' result hvalid htyped hrep
    hready hrun

example {allocOf : Nat → Option CollectionArrayAlloc} {widths : ArrWidthCtx} {bound : Nat}
    {_flow : ArrFlow} {_retEnsures : ArrExpr → List ArrProp} {_facts : List ArrProp}
    {_out : Option (List ArrProp)}
    (accepted : ArrAccepted retEnsures facts flow out)
    (hcontracts : ArrFlow.WidthContracts widths facts flow)
    (hB : ByteContracts allocOf widths accepted)
    {fuel : Nat} {st st' : ArrState} {s : Core.State} {result : Option Nat}
    (halloc : AllocMapValid allocOf widths bound)
    (hvalid : ∀ f ∈ facts, f.Holds st) (htyped : WellTypedArrState widths st)
    (hrep : CollectionReps allocOf st s) (hready : CellHandlesReady allocOf s)
    (hown : s.OwnersValid) (hlive : s.ReferencesLive)
    (hcompat : s.ViewsCompatible)
    (hrun : flow.runAux fuel st = some (st', result)) :
    WellTypedArrState widths st' ∧
      ∃ s' trace, Core.Runs s trace s' ∧ CollectionReps allocOf st' s' ∧
        CellHandlesReady allocOf s' ∧ s'.OwnersValid ∧ s'.ReferencesLive ∧
        s'.ViewsCompatible :=
  composed_byte_safety accepted hcontracts hB halloc hvalid htyped hrep
    hready hown hlive hcompat hrun


end Aethel.CollectionBytes

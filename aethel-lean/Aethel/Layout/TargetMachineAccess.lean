import Aethel.Layout.CacheLayout

namespace Aethel.TargetMachineAccess

open CacheLayout

def targetAddressLimit (width : Nat) : Nat := 2 ^ width

def wordAddress (width base slot slotBytes : Nat) : BitVec width :=
  BitVec.ofNat width base + BitVec.ofNat width slot * BitVec.ofNat width slotBytes

theorem targetWordAccess_refines_natAccess {width base length fields element field slotBytes : Nat}
    {layout : CollectionLayout} (valid : layout.Valid) (row : element < length)
    (column : field < fields) (positive : 0 < slotBytes)
    (fits : base + layout.byteExtent length fields * slotBytes ≤ targetAddressLimit width) :
    let slot := collectionSlot layout length fields element field
    let address := (wordAddress width base slot slotBytes).toNat
    address = base + slot * slotBytes ∧
      address + slotBytes ≤ targetAddressLimit width ∧ address % slotBytes = base % slotBytes := by
  dsimp only
  have slotBound := collectionSlot_fits valid row column
  have endBound := Nat.mul_le_mul_right slotBytes (Nat.succ_le_of_lt slotBound)
  rw [Nat.succ_mul] at endBound
  have addressBound : base + collectionSlot layout length fields element field * slotBytes <
      targetAddressLimit width := by omega
  have exactAddress : (wordAddress width base (collectionSlot layout length fields element field)
      slotBytes).toNat = base + collectionSlot layout length fields element field * slotBytes := by
    rw [wordAddress, BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt addressBound
  rw [exactAddress]
  exact ⟨rfl, by omega, by simp [Nat.add_mod]⟩

-- Slot selection uses the target word before scaling to a byte address.
def wordSlot (width length fields element field : Nat) (layout : CollectionLayout) :
    BitVec width :=
  let word := BitVec.ofNat width
  match layout with
  | .aos => word element * word fields + word field
  | .soa => word field * word length + word element
  | .aosoa tile =>
    word element / word tile * (word fields * word tile) +
      word field * word tile + word element % word tile

theorem wordSlot_eq {width length fields element field : Nat} {layout : CollectionLayout}
    (elementFits : element < targetAddressLimit width)
    (tileFits : ∀ tile, layout = .aosoa tile → tile < targetAddressLimit width) :
    wordSlot width length fields element field layout =
      BitVec.ofNat width (collectionSlot layout length fields element field) := by
  cases layout with
  | aos => simp [wordSlot, collectionSlot, aosSlot, BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat]
  | soa => simp [wordSlot, collectionSlot, soaSlot, BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat]
  | aosoa tile =>
    have tileBound := tileFits tile rfl
    unfold targetAddressLimit at elementFits tileBound
    simp [wordSlot, collectionSlot, aosoaSlot, BitVec.udiv_def, BitVec.umod_def,
      Nat.mod_eq_of_lt elementFits, Nat.mod_eq_of_lt tileBound,
      BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat]

/-- End-to-end word calculation, including slot selection and AoSoA quotient and lane. -/
theorem wordLayoutAccess_exact {width base length fields element field slotBytes : Nat}
    {layout : CollectionLayout} (valid : layout.Valid) (row : element < length)
    (column : field < fields) (positive : 0 < slotBytes)
    (elementFits : element < targetAddressLimit width)
    (tileFits : ∀ tile, layout = .aosoa tile → tile < targetAddressLimit width)
    (fits : base + layout.byteExtent length fields * slotBytes ≤ targetAddressLimit width) :
    (BitVec.ofNat width base +
      wordSlot width length fields element field layout * BitVec.ofNat width slotBytes).toNat =
      base + collectionSlot layout length fields element field * slotBytes := by
  rw [wordSlot_eq elementFits tileFits]
  exact (targetWordAccess_refines_natAccess valid row column positive fits).1

/-- Each byte touched by a scalar access has the exact target address.
The exclusive end can equal the target limit without encoding that end as a word. -/
theorem targetWordByte_exact {width base length fields element field slotBytes byte : Nat}
    {layout : CollectionLayout} (valid : layout.Valid) (row : element < length)
    (column : field < fields) (inside : byte < slotBytes)
    (fits : base + layout.byteExtent length fields * slotBytes ≤ targetAddressLimit width) :
    let slot := collectionSlot layout length fields element field
    (wordAddress width base slot slotBytes + BitVec.ofNat width byte).toNat =
      base + slot * slotBytes + byte := by
  dsimp only
  obtain ⟨address, ending, _⟩ :=
    targetWordAccess_refines_natAccess valid row column (Nat.zero_lt_of_lt inside) fits
  rw [BitVec.toNat_add, address, BitVec.toNat_ofNat]
  have byteFits : byte < 2 ^ width := by
    unfold targetAddressLimit at ending
    omega
  rw [Nat.mod_eq_of_lt byteFits]
  apply Nat.mod_eq_of_lt
  unfold targetAddressLimit at ending
  omega

theorem wordLayoutByte_exact {width base length fields element field slotBytes byte : Nat}
    {layout : CollectionLayout} (valid : layout.Valid) (row : element < length)
    (column : field < fields) (inside : byte < slotBytes)
    (elementFits : element < targetAddressLimit width)
    (tileFits : ∀ tile, layout = .aosoa tile → tile < targetAddressLimit width)
    (fits : base + layout.byteExtent length fields * slotBytes ≤ targetAddressLimit width) :
    (BitVec.ofNat width base +
      wordSlot width length fields element field layout * BitVec.ofNat width slotBytes +
      BitVec.ofNat width byte).toNat =
      base + collectionSlot layout length fields element field * slotBytes + byte := by
  rw [wordSlot_eq elementFits tileFits]
  exact targetWordByte_exact valid row column inside fits

theorem aosoa_wordTile_aligned {width base length fields tileWidth tile field slotBytes : Nat}
    (row : tile * tileWidth < length) (column : field < fields)
    (line : tileWidth * slotBytes = 64) (aligned : base % 64 = 0)
    (fits : base + (CollectionLayout.aosoa tileWidth).byteExtent length fields * slotBytes ≤
      targetAddressLimit width) :
    (wordAddress width base
      (collectionSlot (.aosoa tileWidth) length fields (tile * tileWidth) field)
      slotBytes).toNat % 64 = 0 := by
  have tilePositive : 0 < tileWidth := by
    rcases Nat.eq_zero_or_pos tileWidth with h | h
    · simp [h] at line
    · exact h
  have slotPositive : 0 < slotBytes := by
    rcases Nat.eq_zero_or_pos slotBytes with h | h
    · simp [h] at line
    · exact h
  have exactAddress := (targetWordAccess_refines_natAccess (layout := .aosoa tileWidth) tilePositive row column
    slotPositive fits).1
  rw [exactAddress, Nat.add_mod, aligned]
  simp [collectionSlot, aosoa_tile_cache_aligned _ _ _ _ _ line]

end Aethel.TargetMachineAccess

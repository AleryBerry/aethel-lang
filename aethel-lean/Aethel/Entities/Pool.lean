import Aethel.Entities.StoreSpec

/-!
# Finite branded entity pools

`Pool` is the finite implementation checkpoint for `EntityStore`.  Sparse
slot metadata identifies a dense row; `denseValues` and `denseSlots` are the
forward and reverse row maps. `handleRows` records the exact generational
handle-to-row mapping used by reads, so a stale or foreign handle has no entry.
A deleted slot advances its generation, and a slot at the maximum generation
is retired instead of wrapping.

The legacy `Handle` record remains the interface handle used by
`StoreSpec.EntityStore`.  Its `index` packs the brand and slot, while its
`generation` is the generation field.  `packHandle` is the exact u64 word
representation.  This keeps the old abstract interface and its proofs intact
while making the physical encoding explicit.
-/

namespace Aethel.Entities

namespace Pool

def slotBits : Nat := 24
def generationBits : Nat := 20
def brandBits : Nat := 20
-- Keep the wire-format bounds as literals.  Expanding `2 ^ n` in proofs that
-- unfold both handle arithmetic and the pool updates made the kernel normalize
-- enormous expressions in the spawn law.
@[irreducible] def slotLimit : Nat := 16777216
@[irreducible] def generationLimit : Nat := 1048576
@[irreducible] def brandLimit : Nat := 1048576
def generationMax : Nat := generationLimit - 1
@[irreducible] def brandShift : Nat := 17592186044416
def generationShift : Nat := slotLimit

theorem slotLimit_matches_width : slotLimit = 2 ^ slotBits := by
  unfold slotLimit slotBits
  decide

theorem generationLimit_matches_width : generationLimit = 2 ^ generationBits := by
  unfold generationLimit generationBits
  decide

theorem brandLimit_matches_width : brandLimit = 2 ^ brandBits := by
  unfold brandLimit brandBits
  decide

theorem brandShift_matches_width : brandShift = 2 ^ (slotBits + generationBits) := by
  unfold brandShift slotBits generationBits
  decide

/-- Index field in the logical interface handle: brand followed by slot. -/
def logicalIndex (brand slot : Nat) : Nat := brand * slotLimit + slot

private theorem logicalIndex_div (brand slot : Nat) (hslot : slot < slotLimit) :
    logicalIndex brand slot / slotLimit = brand := by
  unfold logicalIndex
  rw [Nat.mul_comm brand slotLimit]
  rw [Nat.mul_add_div (by unfold slotLimit; decide)]
  simp [Nat.div_eq_of_lt hslot]

private theorem logicalIndex_mod (brand slot : Nat) (hslot : slot < slotLimit) :
    logicalIndex brand slot % slotLimit = slot := by
  unfold logicalIndex
  rw [Nat.mul_comm brand slotLimit]
  rw [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hslot

/-- The packed handle word; `0` is reserved for the absent optional handle. -/
def packHandle (brand generation slot : Nat) : Nat :=
  brand * brandShift + generation * generationShift + slot

/-- Unpack an optional handle word.  The width checks make malformed words fail closed. -/
def unpackHandle (word : Nat) : Option (Nat × Nat × Nat) :=
  if word = 0 then none else
  let slot := word % slotLimit
  let generation := (word / generationShift) % generationLimit
  let brand := word / brandShift
  if brand = 0 || brand ≥ brandLimit then none
  else some (brand, generation, slot)

theorem pack_nonzero {brand generation slot : Nat}
    (hb : 0 < brand) :
    0 < packHandle brand generation slot := by
  have hshift : 0 < brandShift := by unfold brandShift; decide
  have hp : 0 < brand * brandShift := Nat.mul_pos hb hshift
  unfold packHandle
  omega

theorem unpack_zero : unpackHandle 0 = none := by
  simp [unpackHandle]

/-- Every in-range, nonzero branded handle survives the packed wire encoding. -/
theorem unpack_packHandle {brand generation slot : Nat}
    (hb : 0 < brand) (hb' : brand < brandLimit)
    (hg : generation < generationLimit) (hs : slot < slotLimit) :
    unpackHandle (packHandle brand generation slot) = some (brand, generation, slot) := by
  have hslotlim : 0 < slotLimit := by unfold slotLimit; decide
  have hgenlim : 0 < generationLimit := by unfold generationLimit; decide
  have hshift : brandShift = slotLimit * generationLimit := by
    unfold brandShift slotLimit generationLimit
    decide
  have hpack_nonzero : packHandle brand generation slot ≠ 0 := by
    intro hz
    have := pack_nonzero (brand := brand) (generation := generation) (slot := slot) hb
    omega
  simp only [unpackHandle, hpack_nonzero, ↓reduceIte]
  have hslot : packHandle brand generation slot % slotLimit = slot := by
    have hfactor : packHandle brand generation slot =
        slotLimit * (brand * generationLimit + generation) + slot := by
      unfold packHandle generationShift brandShift slotLimit generationLimit
      omega
    rw [hfactor, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have hgen : (packHandle brand generation slot / generationShift) % generationLimit = generation := by
    have hfactor : packHandle brand generation slot =
        slotLimit * (brand * generationLimit + generation) + slot := by
      unfold packHandle generationShift brandShift slotLimit generationLimit
      omega
    rw [hfactor]
    unfold generationShift slotLimit generationLimit
    change (16777216 * (brand * 1048576 + generation) + slot) /
      16777216 % 1048576 = generation
    rw [Nat.mul_add_div (by decide : 0 < 16777216)]
    have hq : (brand * generationLimit + generation) % generationLimit = generation := by
      rw [Nat.mul_comm brand generationLimit]
      rw [Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hg
    have hslotdiv : slot / 16777216 = 0 := by
      apply Nat.div_eq_of_lt
      simpa [slotLimit] using hs
    rw [hslotdiv]
    simpa [generationLimit] using hq
  have hbrand : packHandle brand generation slot / brandShift = brand := by
    have hfactor : packHandle brand generation slot =
        brand * brandShift + (generation * slotLimit + slot) := by
      unfold packHandle generationShift
      omega
    rw [hfactor]
    have hfactor' : brand * brandShift + (generation * slotLimit + slot) =
        brandShift * brand + (generation * slotLimit + slot) := by
      rw [Nat.mul_comm brand brandShift]
    rw [hfactor']
    unfold brandShift slotLimit
    change (17592186044416 * brand + (generation * 16777216 + slot)) /
      17592186044416 = brand
    rw [Nat.mul_add_div (by decide : 0 < 17592186044416)]
    have hsmall : generation * slotLimit + slot < brandShift := by
      have hg' : generation < 1048576 := by simpa [generationLimit] using hg
      have hs' : slot < 16777216 := by simpa [slotLimit] using hs
      unfold brandShift slotLimit
      omega
    have hsmall' : generation * 16777216 + slot < 17592186044416 := by
      simpa [slotLimit, brandShift] using hsmall
    rw [Nat.div_eq_of_lt hsmall']
    simp
  rw [hslot, hgen, hbrand]
  have hb0 : brand ≠ 0 := by omega
  have hbupper : ¬ brand ≥ brandLimit := by omega
  simp [hb0, hbupper]

inductive SlotState where
  | free
  | live (row : Nat)
  | retired
  deriving DecidableEq, Repr

/-- Sparse-slot/dense-row store with finite slot capacity. -/
structure Store (T : Type u) where
  brand : Nat
  capacity : Nat
  generation : Nat → Nat
  state : Nat → SlotState
  /-- Exact-handle to dense-row index; handles include brand and generation. -/
  handleRows : Handle → Option Nat
  denseValues : Nat → Option T
  denseSlots : Nat → Option Nat
  denseLength : Nat
  issuedHandles : List Handle

def handleAt (s : Store T) (slot : Nat) : Handle :=
  ⟨logicalIndex s.brand slot, s.generation slot⟩

def updateAt {α : Type u} {ι : Type v} [DecidableEq ι]
    (f : ι → α) (i : ι) (v : α) : ι → α :=
  fun j => if j = i then v else f j

private theorem updateAt_at {α : Type u} (f : Nat → α) (i : Nat) (v : α) :
    updateAt f i v i = v := by
  simp [updateAt]

/-- Resolve a logical interface handle through brand, slot generation and sparse row. -/
@[irreducible] def get (s : Store T) (h : Handle) : Option T :=
  match s.handleRows h with
  | none => none
  | some row => if row < s.denseLength then s.denseValues row else none

/-- Ghost view obtained by resolving the sparse handle map into dense payloads. -/
def ghostMapValue (s : Store T) (h : Handle) : Option T :=
  match s.handleRows h with
  | none => none
  | some row => s.denseValues row

/-- The sparse map agrees with the unbounded ghost projection on well-formed rows. -/
def RowBound (s : Store T) : Prop :=
  ∀ h row, s.handleRows h = some row → row < s.denseLength

theorem get_eq_ghostMapValue (s : Store T) (h : Handle) (hwf : RowBound s) :
    get s h = ghostMapValue s h := by
  unfold get ghostMapValue
  cases hrow : s.handleRows h with
  | none => rfl
  | some row => simp [hwf h row hrow]

def available (s : Store T) (slot : Nat) : Bool :=
  slot < s.capacity && slot < slotLimit && s.state slot == .free &&
    handleAt s slot ∉ s.issuedHandles

def Available (s : Store T) (slot : Nat) : Prop := available s slot = true

@[irreducible] private def findFreeFrom (s : Store T) (slot : Nat) : Option { i // Available s i } :=
  if slot < s.capacity then
    if h : available s slot = true then some ⟨slot, h⟩ else findFreeFrom s (slot + 1)
  else none
termination_by s.capacity - slot
decreasing_by omega

@[irreducible] def findFree (s : Store T) : Option { i // Available s i } := findFreeFrom s 0

@[irreducible] def spawnedStore (s : Store T) (slot : Nat) (value : T) : Store T :=
  { s with
    state := updateAt s.state slot (.live s.denseLength)
    handleRows := updateAt s.handleRows (handleAt s slot) (some s.denseLength)
    denseValues := updateAt s.denseValues s.denseLength (some value)
    denseSlots := updateAt s.denseSlots s.denseLength (some slot)
    denseLength := s.denseLength + 1
    issuedHandles := handleAt s slot :: s.issuedHandles }

private theorem spawnedStore_values (s : Store T) (slot : Nat) (value : T) :
    (spawnedStore s slot value).denseValues =
      updateAt s.denseValues s.denseLength (some value) := by unfold spawnedStore; rfl
private theorem spawnedStore_length (s : Store T) (slot : Nat) (value : T) :
    (spawnedStore s slot value).denseLength = s.denseLength + 1 := by unfold spawnedStore; rfl
private theorem spawnedStore_handleRows (s : Store T) (slot : Nat) (value : T) :
    (spawnedStore s slot value).handleRows =
      updateAt s.handleRows (handleAt s slot) (some s.denseLength) := by
  unfold spawnedStore; rfl

private theorem spawnedStore_rowBound (s : Store T) (slot : Nat) (value : T)
    (hwf : RowBound s) : RowBound (spawnedStore s slot value) := by
  intro h row hrow
  rw [spawnedStore_handleRows] at hrow
  by_cases heq : h = handleAt s slot
  · subst h
    simp [updateAt] at hrow
    rw [spawnedStore_length]
    omega
  · simp [updateAt, heq] at hrow
    rw [spawnedStore_length]
    have := hwf h row hrow
    omega

private theorem spawnedStore_get_other (s : Store T) (slot : Nat) (value : T)
    (h : Handle) (hne : handleAt s slot ≠ h) (hwf : RowBound s) :
    get (spawnedStore s slot value) h = get s h := by
  unfold get
  have hne' : h ≠ handleAt s slot := hne.symm
  rw [spawnedStore_handleRows]
  cases hrow : s.handleRows h with
  | none => simp [updateAt, hrow, hne']
  | some row =>
    have hr := hwf h row hrow
    have hr' : row < s.denseLength + 1 := by omega
    have hrowNe : row ≠ s.denseLength := by omega
    rw [spawnedStore_length, spawnedStore_values]
    simp [updateAt, hrow, hne', hr, hr', hrowNe]

private theorem get_of_handleRow (s : Store T) (h : Handle) (row : Nat)
    (hrow : s.handleRows h = some row) (hlen : row < s.denseLength) :
    get s h = s.denseValues row := by
  simp [get, hrow, hlen]

@[irreducible] def spawn (s : Store T) (value : T) : Result (Entity T × Store T) Full :=
  match findFree s with
  | none => .err .full
  | some chosen =>
    let slot := chosen.val
    let h := handleAt s slot
    let s' : Store T := spawnedStore s slot value
    .ok (⟨h, value⟩, s')

def validRow (s : Store T) (slot : Nat) (row : Nat) : Bool :=
  slot < s.capacity && row < s.denseLength &&
    s.generation slot < generationLimit &&
    s.state slot == .live row && s.denseSlots row == some slot

/-! The successful swap-pop update lives behind an irreducible boundary.  The
projection lemmas below are intentionally small: clients can reason about one
store field at a time without asking the kernel to normalize the whole update. -/
@[irreducible] def despawnedStore (s : Store T) (h : Handle)
    (slot row movedSlot : Nat) : Store T := Id.run do
  let last := s.denseLength - 1
  let movedValue := s.denseValues last
  let retired := s.generation slot = generationMax
  let nextGen := if retired then s.generation slot else s.generation slot + 1
  let nextState := if retired then SlotState.retired else SlotState.free
  let vals := updateAt (updateAt s.denseValues row movedValue) last none
  let slots := updateAt (updateAt s.denseSlots row (some movedSlot)) last none
  let states := updateAt s.state slot nextState
  let states := if row = last then states
    else updateAt states movedSlot (.live row)
  let handleRows := updateAt s.handleRows h none
  let handleRows := if row = last then handleRows
    else updateAt handleRows (handleAt s movedSlot) (some row)
  return { s with
    state := states
    handleRows := handleRows
    generation := updateAt s.generation slot nextGen
    denseValues := vals
    denseSlots := slots
    denseLength := last }

theorem despawnedStore_length (s : Store T) (h : Handle)
    (slot row movedSlot : Nat) :
    (despawnedStore s h slot row movedSlot).denseLength = s.denseLength - 1 := by
  unfold despawnedStore
  rfl

theorem despawnedStore_handleRows (s : Store T) (h : Handle)
    (slot row movedSlot : Nat) :
    (despawnedStore s h slot row movedSlot).handleRows =
      (if row = s.denseLength - 1 then updateAt s.handleRows h none
       else updateAt (updateAt s.handleRows h none)
         (handleAt s movedSlot) (some row)) := by
  unfold despawnedStore
  rfl

theorem despawnedStore_values (s : Store T) (h : Handle)
    (slot row movedSlot : Nat) :
    (despawnedStore s h slot row movedSlot).denseValues =
      updateAt (updateAt s.denseValues row (s.denseValues (s.denseLength - 1)))
        (s.denseLength - 1) none := by
  unfold despawnedStore
  rfl

theorem despawnedStore_slots (s : Store T) (h : Handle)
    (slot row movedSlot : Nat) :
    (despawnedStore s h slot row movedSlot).denseSlots =
      updateAt (updateAt s.denseSlots row (some movedSlot))
        (s.denseLength - 1) none := by
  unfold despawnedStore
  rfl

theorem despawnedStore_state (s : Store T) (h : Handle)
    (slot row movedSlot : Nat) :
    (despawnedStore s h slot row movedSlot).state =
      (if row = s.denseLength - 1 then
        updateAt s.state slot
          (if s.generation slot = generationMax then .retired else .free)
       else updateAt (updateAt s.state slot
          (if s.generation slot = generationMax then .retired else .free))
          movedSlot (.live row)) := by
  unfold despawnedStore
  rfl

theorem despawnedStore_generation (s : Store T) (h : Handle)
    (slot row movedSlot : Nat) :
    (despawnedStore s h slot row movedSlot).generation =
      updateAt s.generation slot
        (if s.generation slot = generationMax then s.generation slot
         else s.generation slot + 1) := by
  unfold despawnedStore
  rfl

/-- Despawn and swap-pop the dense row, repairing the moved slot's sparse index. -/
def despawn (s : Store T) (h : Handle) : Option T × Store T :=
  if h.index / slotLimit != s.brand then (none, s) else
  let slot := h.index % slotLimit
  if h.generation != s.generation slot then (none, s) else
  match s.state slot with
  | .free => (none, s)
  | .retired => (none, s)
  | .live row =>
    if !validRow s slot row then (none, s) else
    match s.denseValues row, s.denseSlots (s.denseLength - 1) with
    | some value, some movedSlot =>
      (some value, despawnedStore s h slot row movedSlot)
    | _, _ => (none, s)

theorem despawn_success_decompose (s : Store T) (h : Handle) (value : T)
    (s' : Store T) (hout : despawn s h = (some value, s')) :
    h.index / slotLimit = s.brand ∧
    h.generation = s.generation (h.index % slotLimit) ∧
    ∃ row movedSlot,
      s.state (h.index % slotLimit) = .live row ∧
      validRow s (h.index % slotLimit) row = true ∧
      s.denseValues row = some value ∧
      s.denseSlots (s.denseLength - 1) = some movedSlot ∧
      s' = despawnedStore s h (h.index % slotLimit) row movedSlot := by
  by_cases hbrand : h.index / slotLimit = s.brand
  · by_cases hgen : h.generation = s.generation (h.index % slotLimit)
    · cases hstate : s.state (h.index % slotLimit) with
      | free => simp [despawn, hbrand, hgen, hstate] at hout
      | retired => simp [despawn, hbrand, hgen, hstate] at hout
      | live row =>
        by_cases hvalid : validRow s (h.index % slotLimit) row = true
        · cases hvalue : s.denseValues row with
          | none => simp [despawn, hbrand, hgen, hstate, hvalid, hvalue] at hout
          | some payload =>
            cases hmoved : s.denseSlots (s.denseLength - 1) with
            | none => simp [despawn, hbrand, hgen, hstate, hvalid, hvalue, hmoved] at hout
            | some movedSlot =>
              simp [despawn, hbrand, hgen, hstate, hvalid, hvalue, hmoved] at hout
              rcases hout with ⟨rfl, rfl⟩
              exact ⟨hbrand, hgen, row, movedSlot, rfl, hvalid, hvalue,
                rfl, rfl⟩
        · simp [despawn, hbrand, hgen, hstate, hvalid] at hout
    · simp [despawn, hbrand, hgen] at hout
  · simp [despawn, hbrand] at hout

@[irreducible] def ops : EntityStore Store T :=
  { spawn := spawn
    despawn := despawn
    get := get
    issued := Store.issuedHandles }

theorem spawn_satisfies_spawn_get : LawSpawnGet (ops (T := T)) := by
  unfold LawSpawnGet
  intro v s e s' hSpawn
  unfold ops at hSpawn ⊢
  change spawn s v = .ok (e, s') at hSpawn
  unfold spawn at hSpawn
  change get s' e.handle = some v
  cases hFree : findFree s with
  | none => rw [hFree] at hSpawn; cases hSpawn
  | some chosen =>
    rw [hFree] at hSpawn
    injection hSpawn with hPair
    rcases Prod.mk.inj hPair with ⟨hEntity, hStore⟩
    let slot := chosen.val
    have hrow : (spawnedStore s slot v).handleRows (handleAt s slot) =
        some s.denseLength := by
      rw [spawnedStore_handleRows]
      simp [updateAt]
    have hlen : s.denseLength < (spawnedStore s slot v).denseLength := by
      rw [spawnedStore_length]
      omega
    have hvalue : (spawnedStore s slot v).denseValues s.denseLength = some v := by
      rw [spawnedStore_values]
      simp [updateAt]
    rw [← hStore, ← congrArg Entity.handle hEntity]
    rw [get_of_handleRow _ _ _ hrow hlen, hvalue]

theorem spawn_satisfies_fresh : LawFresh (ops (T := T)) := by
  intro v s e s' hSpawn
  unfold ops at hSpawn ⊢
  change spawn s v = .ok (e, s') at hSpawn
  change e.handle ∉ s.issuedHandles
  unfold spawn at hSpawn
  cases hFree : findFree s with
  | none => rw [hFree] at hSpawn; cases hSpawn
  | some chosen =>
    rw [hFree] at hSpawn
    injection hSpawn with hPair
    have hEntity := (Prod.mk.inj hPair).1
    rw [← congrArg Entity.handle hEntity]
    have hAvail := chosen.property
    simp only [Available, available, Bool.and_eq_true] at hAvail
    exact of_decide_eq_true hAvail.2

/-- Spawn changes no other handle's lookup when sparse rows are in range. -/
theorem spawn_frame_on_wf (s : Store T) (h1 h2 : Handle)
    (hwf : RowBound s) (hne : h1 ≠ h2) :
    ∀ v e s', spawn s v = .ok (e, s') → e.handle = h1 →
      get s' h2 = get s h2 := by
  intro v e s' hSpawn he
  unfold spawn at hSpawn
  cases hFree : findFree s with
  | none => rw [hFree] at hSpawn; cases hSpawn
  | some chosen =>
    rw [hFree] at hSpawn
    injection hSpawn with hPair
    rcases Prod.mk.inj hPair with ⟨hEntity, hStore⟩
    have hHandle : e.handle = handleAt s chosen.val := by
      have h := congrArg Entity.handle hEntity
      exact h.symm
    have hTarget : handleAt s chosen.val ≠ h2 := by
      intro hEq
      apply hne
      calc
        h1 = e.handle := he.symm
        _ = handleAt s chosen.val := hHandle
        _ = h2 := hEq
    rw [← hStore]
    exact spawnedStore_get_other s chosen.val v h2 hTarget hwf

/-- Empty finite store. Slots are implicitly free at generation zero. -/
def empty (brand capacity : Nat) : Store T :=
  { brand := brand
    capacity := min capacity slotLimit
    generation := fun _ => 0
    state := fun _ => .free
    handleRows := fun _ => none
    denseValues := fun _ => none
    denseSlots := fun _ => none
    denseLength := 0
    issuedHandles := [] }

/-- Borrowing is modeled as a projection of the dense payload, with no payload update. -/
def borrow (s : Store T) (h : Handle) : Option T := get s h

theorem borrow_agrees_with_get (s : Store T) (h : Handle) : borrow s h = get s h := rfl

theorem get_unmapped_none (s : Store T) (h : Handle)
    (hrow : s.handleRows h = none) : get s h = none := by
  simp [get, hrow]

theorem spawn_full_if_no_free (s : Store T) (v : T)
    (hfree : findFree s = none) : spawn s v = .err .full := by
  unfold spawn
  rw [hfree]

end Pool
end Aethel.Entities

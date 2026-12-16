import Aethel.Entities.Pool

namespace Aethel.Entities.Pool

/-- A dense row is backed by exactly the handle named by its reverse slot. -/
def RowBacked (s : Store T) (row : Nat) (h : Handle) : Prop :=
  row < s.denseLength ∧ ∃ slot,
    s.denseSlots row = some slot ∧ slot < s.capacity ∧
    s.state slot = .live row ∧ handleAt s slot = h

/-- The sparse map and reverse dense map describe the same live handles. -/
def HandleRowsExact (s : Store T) : Prop :=
  ∀ h row, s.handleRows h = some row ↔ RowBacked s row h

/-- Every row in the active dense prefix has an initialized payload and a handle. -/
def ActiveRowsBacked (s : Store T) : Prop :=
  ∀ row, row < s.denseLength → ∃ h, s.handleRows h = some row ∧
    s.denseValues row ≠ none

/-- Basic invariants needed to interpret sparse rows as a ghost map. -/
structure WellFormed (s : Store T) : Prop where
  capacity_le_slotLimit : s.capacity ≤ slotLimit
  length_le_capacity : s.denseLength ≤ s.capacity
  rows_exact : HandleRowsExact s
  active_rows_backed : ActiveRowsBacked s
  /-- Every handle currently resolving to a row has been issued by this store. -/
  live_issued : ∀ h row, s.handleRows h = some row → h ∈ s.issuedHandles

theorem handleAt_injective (s : Store T) {a b : Nat}
    (ha : a < slotLimit) (hb : b < slotLimit)
    (h : handleAt s a = handleAt s b) : a = b := by
  have hi := congrArg Handle.index h
  unfold handleAt at hi
  have hma : logicalIndex s.brand a % slotLimit = a := by
    unfold logicalIndex
    rw [Nat.mul_comm s.brand slotLimit, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt ha
  have hmb : logicalIndex s.brand b % slotLimit = b := by
    unfold logicalIndex
    rw [Nat.mul_comm s.brand slotLimit, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hb
  have hm := congrArg (fun x : Handle => x.index % slotLimit) h
  change logicalIndex s.brand a % slotLimit = logicalIndex s.brand b % slotLimit at hm
  rw [hma, hmb] at hm
  exact hm

theorem handle_eq_handleAt (s : Store T) (h : Handle) (slot : Nat)
    (hbrand : h.index / slotLimit = s.brand)
    (hindex : h.index % slotLimit = slot)
    (hgen : h.generation = s.generation slot) :
    h = handleAt s slot := by
  have hdecomp := Nat.mod_add_div h.index slotLimit
  rw [hindex, hbrand] at hdecomp
  have hindex' : h.index = logicalIndex s.brand slot := by
    unfold logicalIndex
    calc
      h.index = slot + slotLimit * s.brand := hdecomp.symm
      _ = s.brand * slotLimit + slot := by
        rw [Nat.mul_comm slotLimit s.brand, Nat.add_comm]
  cases h
  cases hindex'
  cases hgen
  rfl

theorem rowsExact_implies_rowBound (s : Store T)
    (hwf : HandleRowsExact s) : RowBound s := by
  intro h row hrow
  exact (hwf h row).mp hrow |>.1

theorem rowsExact_lookup (s : Store T) (hwf : WellFormed s) (h : Handle)
    (row : Nat) (hrow : s.handleRows h = some row) :
    ∃ slot, s.denseSlots row = some slot ∧ slot < s.capacity ∧
      s.state slot = .live row ∧ handleAt s slot = h :=
  (hwf.rows_exact h row).mp hrow |>.2

theorem rowsExact_unique_handle (s : Store T) (hwf : WellFormed s)
    {h₁ h₂ : Handle} {row : Nat}
    (h₁row : s.handleRows h₁ = some row)
    (h₂row : s.handleRows h₂ = some row) : h₁ = h₂ := by
  obtain ⟨slot₁, hslots₁, _hcap₁, _hstate₁, hhandle₁⟩ :=
    rowsExact_lookup s hwf h₁ row h₁row
  obtain ⟨slot₂, hslots₂, _hcap₂, _hstate₂, hhandle₂⟩ :=
    rowsExact_lookup s hwf h₂ row h₂row
  have hslot : slot₁ = slot₂ := by
    rw [hslots₁] at hslots₂
    injection hslots₂
  rw [← hhandle₁, ← hhandle₂, hslot]

theorem live_slots_distinct (s : Store T) {row₁ row₂ slot : Nat}
    (hrow : row₁ ≠ row₂)
    (h₁ : s.state slot = .live row₁)
    (h₂ : s.state slot = .live row₂) : False := by
  rw [h₁] at h₂
  injection h₂ with heq
  exact hrow heq

theorem live_rows_have_distinct_slots (s : Store T)
    {row₁ row₂ slot₁ slot₂ : Nat} (hrow : row₁ ≠ row₂)
    (h₁ : s.state slot₁ = .live row₁)
    (h₂ : s.state slot₂ = .live row₂) : slot₁ ≠ slot₂ := by
  intro hslots
  subst slot₂
  exact live_slots_distinct s hrow h₁ h₂

theorem empty_wellFormed (brand capacity : Nat) :
    WellFormed (empty (T := T) brand capacity) := by
  constructor
  · exact Nat.min_le_right _ _
  · simp [empty]
  · intro h row
    constructor
    · simp [empty]
    · intro hback
      exact False.elim (Nat.not_lt_zero row hback.1)
  · intro row hrow
    simp [empty] at hrow
  · intro h row hrow
    simp [empty] at hrow

private theorem despawn_handle_row (s : Store T) (h : Handle)
    (hwf : WellFormed s) (slot row _movedSlot : Nat)
    (hslot : slot = h.index % slotLimit)
    (hbrand : h.index / slotLimit = s.brand)
    (hgen : h.generation = s.generation slot)
    (hstate : s.state slot = .live row)
    (hvalid : validRow s slot row = true) :
    s.handleRows h = some row := by
  have hrow_lt : row < s.denseLength := by
    simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    exact hvalid.1.1.1.2
  have hslot_lt : slot < s.capacity := by
    simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    exact hvalid.1.1.1.1
  have hreverse : s.denseSlots row = some slot := by
    simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    exact hvalid.2
  have hhandle : handleAt s slot = h := by
    symm
    exact handle_eq_handleAt s h slot hbrand (by simp [hslot]) hgen
  exact (hwf.rows_exact h row).mpr
    ⟨hrow_lt, slot, hreverse, hslot_lt, hstate, hhandle⟩

/-- A successful despawn removes the exact generational handle from the sparse map. -/
theorem despawn_success_handleRow_none (s : Store T) (h : Handle) (value : T)
    (s' : Store T) (hwf : WellFormed s)
    (hout : despawn s h = (some value, s')) : s'.handleRows h = none := by
  obtain ⟨hbrand, hgen, row, movedSlot, hstate, hvalid, _hvalue, _hmoved, rfl⟩ :=
    despawn_success_decompose s h value s' hout
  have hrow := despawn_handle_row s h hwf (h.index % slotLimit) row movedSlot
    rfl hbrand hgen hstate hvalid
  rw [despawnedStore_handleRows]
  by_cases hlast : row = s.denseLength - 1
  · simp [hlast, updateAt]
  · have hrow_lt : row < s.denseLength := by
      simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
      exact hvalid.1.1.1.2
    have hlast_lt : s.denseLength - 1 < s.denseLength := by omega
    obtain ⟨hmoved, hmovedRow, _hvalue⟩ := hwf.active_rows_backed _ hlast_lt
    obtain ⟨movedSlot', hmovedSlot, hmovedSlotLt, hmovedState, hmovedHandle⟩ :=
      rowsExact_lookup s hwf hmoved _ hmovedRow
    have hslotEq : movedSlot' = movedSlot := by
      rw [_hmoved] at hmovedSlot
      injection hmovedSlot
      all_goals omega
    subst movedSlot'
    have hmovedMap : s.handleRows (handleAt s movedSlot) =
        some (s.denseLength - 1) := by
      exact (hwf.rows_exact (handleAt s movedSlot) _).mpr
        ⟨hlast_lt, movedSlot, _hmoved, hmovedSlotLt, hmovedState, rfl⟩
    have hnotMoved : h ≠ handleAt s movedSlot := by
      intro heq
      have hrow' := hrow
      rw [heq, hmovedMap] at hrow'
      injection hrow' with hrows
      exact hlast hrows.symm
    simp [hlast, updateAt, hnotMoved]

/-- Despawning a live handle makes its immediate concrete lookup fail. -/
theorem despawn_success_get_none (s : Store T) (h : Handle) (value : T)
    (s' : Store T) (hwf : WellFormed s)
    (hout : despawn s h = (some value, s')) : get s' h = none := by
  rw [get]
  rw [despawn_success_handleRow_none s h value s' hwf hout]

private theorem backing_of_slot (s : Store T) (wf : WellFormed s)
    {r i : Nat} (lt : r < s.denseLength) (rev : s.denseSlots r = some i) :
    i < s.capacity ∧ s.state i = .live r ∧ s.handleRows (handleAt s i) = some r := by
  obtain ⟨k, hk, _⟩ := wf.active_rows_backed r lt
  obtain ⟨j, hj, cap, st, eq⟩ := rowsExact_lookup s wf k r hk
  cases Option.some.inj (rev.symm.trans hj)
  exact ⟨cap, st, eq.symm ▸ hk⟩

theorem despawn_failure (s : Store T) (h : Handle) (s' : Store T)
    (out : despawn s h = (none, s')) : s = s' := by
  unfold despawn at out
  dsimp only at out
  repeat' split at out
  all_goals simp_all

theorem despawn_issued (s : Store T) (h : Handle) (v : Option T) (s' : Store T)
    (out : despawn s h = (v, s')) : s'.issuedHandles = s.issuedHandles := by
  cases v with
  | none => rw [despawn_failure s h s' out]
  | some v =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := despawn_success_decompose s h v s' out
    unfold despawnedStore
    rfl

theorem despawn_success_issued (s : Store T) (h : Handle) (v : T) (s' : Store T)
    (wf : WellFormed s) (out : despawn s h = (some v, s')) : h ∈ s.issuedHandles := by
  obtain ⟨b, g, r, m, st, valid, _, _, _⟩ := despawn_success_decompose s h v s' out
  exact wf.live_issued h r (despawn_handle_row s h wf _ r m rfl b g st valid)

/-- Swap-pop preserves every lookup except the selected handle. -/
theorem despawn_frame_on_wf (s : Store T) (h k : Handle) (v : Option T) (s' : Store T)
    (wf : WellFormed s) (ne : h ≠ k) (out : despawn s h = (v, s')) :
    get s' k = get s k := by
  cases v with
  | none => rw [despawn_failure s h s' out]
  | some v =>
    obtain ⟨b, g, r, m, st, valid, _, rev, rfl⟩ := despawn_success_decompose s h v s' out
    have hr := despawn_handle_row s h wf _ r m rfl b g st valid
    have lt := rowsExact_implies_rowBound s wf.rows_exact h r hr
    obtain ⟨_, _, hm⟩ := backing_of_slot s wf (by omega) rev
    rw [get, get, despawnedStore_length, despawnedStore_values, despawnedStore_handleRows]
    by_cases moved : k = handleAt s m
    · have diff : r ≠ s.denseLength - 1 := fun eq =>
        ne (rowsExact_unique_handle s wf (eq ▸ hr) (moved.symm ▸ hm))
      simp [moved, diff, hm, updateAt, show r < s.denseLength - 1 by omega,
        show s.denseLength - 1 < s.denseLength by omega]
    · have same : (if r = s.denseLength - 1 then updateAt s.handleRows h none
          else updateAt (updateAt s.handleRows h none) (handleAt s m) (some r)) k =
          s.handleRows k := by split <;> simp [updateAt, moved, Ne.symm ne]
      rw [same]
      cases hk : s.handleRows k with
      | none => rfl
      | some q =>
        have qr : q ≠ r := fun eq => ne (rowsExact_unique_handle s wf hr (eq ▸ hk))
        have ql : q ≠ s.denseLength - 1 :=
          fun eq => moved (rowsExact_unique_handle s wf (eq ▸ hk) hm)
        have bound := rowsExact_implies_rowBound s wf.rows_exact k q hk
        simp [updateAt, qr, ql, bound, show q < s.denseLength - 1 by omega]


private theorem swap_rows (s : Store T) (wf : WellFormed s) (h : Handle) (i r m : Nat)
    (hr : s.handleRows h = some r)
    (hm : s.handleRows (handleAt s m) = some (s.denseLength - 1))
    (k : Handle) (q : Nat) :
    (despawnedStore s h i r m).handleRows k = some q ↔
      q < s.denseLength - 1 ∧
        s.handleRows k = some (if q = r then s.denseLength - 1 else q) := by
  have lt := rowsExact_implies_rowBound s wf.rows_exact h r hr
  rw [despawnedStore_handleRows]
  by_cases kh : k = h
  · subst k
    split
    · simp [updateAt, hr] <;> split <;> omega
    · have diff : h ≠ handleAt s m := by rintro eq; rw [eq, hm] at hr; injection hr; omega
      simp [updateAt, diff, hr] <;> split <;> omega
  by_cases km : k = handleAt s m
  · subst k
    have diff : r ≠ s.denseLength - 1 :=
      fun eq => kh (rowsExact_unique_handle s wf hm (eq ▸ hr))
    simp [diff, updateAt, hm] <;> omega
  have nr : s.handleRows k ≠ some r := fun hk => kh (rowsExact_unique_handle s wf hk hr)
  have nl : s.handleRows k ≠ some (s.denseLength - 1) :=
    fun hk => km (rowsExact_unique_handle s wf hk hm)
  have bound (hk : s.handleRows k = some q) : q < s.denseLength - 1 := by
    have le := rowsExact_implies_rowBound s wf.rows_exact k q hk
    have neq : q ≠ s.denseLength - 1 := fun eq => nl (eq ▸ hk)
    omega
  split <;> by_cases eq : q = r <;> simp [updateAt, kh, km, eq, nr, nl] <;> exact bound

private theorem swap_backed (s : Store T) (wf : WellFormed s) (h : Handle) (i r m : Nat)
    (st : s.state i = .live r)
    (rev : s.denseSlots (s.denseLength - 1) = some m)
    (k : Handle) (q : Nat) (lt : q < s.denseLength - 1)
    (hk : s.handleRows k = some (if q = r then s.denseLength - 1 else q)) :
    RowBacked (despawnedStore s h i r m) q k := by
  obtain ⟨j, hj, cap, state, eq⟩ := rowsExact_lookup s wf k _ hk
  have ji := live_rows_have_distinct_slots s (by split <;> omega) state st
  have brand : (despawnedStore s h i r m).brand = s.brand := by unfold despawnedStore; rfl
  have capacity : (despawnedStore s h i r m).capacity = s.capacity := by unfold despawnedStore; rfl
  refine ⟨by rwa [despawnedStore_length], j, ?_, by rwa [capacity], ?_, ?_⟩
  · rw [despawnedStore_slots]
    simp only [updateAt, Nat.ne_of_lt lt, ↓reduceIte]
    by_cases qr : q = r <;> simpa [qr, rev] using hj

  · rw [despawnedStore_state]
    obtain ⟨_, sm, _⟩ := backing_of_slot s wf (by omega) rev
    by_cases qr : q = r
    · have jm : j = m := Option.some.inj (by simpa [qr, rev] using hj.symm)
      simp [updateAt, show r ≠ s.denseLength - 1 by omega, jm, qr]
    · simp [qr] at state
      have jm := live_rows_have_distinct_slots s (Nat.ne_of_lt lt) state sm
      split <;> simp [updateAt, ji, jm, state]
  · simpa [handleAt, brand, despawnedStore_generation, updateAt, ji] using eq

theorem despawn_wellFormed (s : Store T) (h : Handle) (v : Option T) (s' : Store T)
    (wf : WellFormed s) (out : despawn s h = (v, s')) : WellFormed s' := by
  have issued := despawn_issued s h v s' out
  cases v with
  | none => exact despawn_failure s h s' out ▸ wf
  | some v =>
    obtain ⟨b, g, r, m, st, valid, _, rev, rfl⟩ := despawn_success_decompose s h v s' out
    have hr := despawn_handle_row s h wf _ r m rfl b g st valid
    have lt := rowsExact_implies_rowBound s wf.rows_exact h r hr
    obtain ⟨_, _, hm⟩ := backing_of_slot s wf (by omega) rev
    let t := despawnedStore s h (h.index % slotLimit) r m
    have rows := swap_rows s wf h (h.index % slotLimit) r m hr hm
    have active : ActiveRowsBacked t := by
      intro q hq
      rw [show t.denseLength = _ from despawnedStore_length ..] at hq
      obtain ⟨k, hk, val⟩ := wf.active_rows_backed
        (if q = r then s.denseLength - 1 else q) (by split <;> omega)
      refine ⟨k, (rows k q).mpr ⟨hq, hk⟩, ?_⟩
      simp only [t, despawnedStore_values, updateAt, Nat.ne_of_lt hq, ↓reduceIte]
      by_cases eq : q = r <;> simpa [eq] using val
    have backed (k q) (hk : t.handleRows k = some q) : RowBacked t q k :=
      swap_backed s wf h _ r m st rev k q ((rows k q).mp hk).1 ((rows k q).mp hk).2
    have cap : t.capacity = s.capacity := by unfold t despawnedStore; rfl
    refine ⟨cap.symm ▸ wf.capacity_le_slotLimit, ?_, ?_, active, ?_⟩
    · rw [despawnedStore_length]
      exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans wf.length_le_capacity (Nat.le_of_eq cap.symm))
    · intro k q
      refine ⟨backed k q, ?_⟩
      rintro ⟨bound, i, hi, _, _, ei⟩
      obtain ⟨k', hk', _⟩ := active q bound
      obtain ⟨_, j, hj, _, _, ej⟩ := backed k' q hk'
      have ij := Option.some.inj (hi.symm.trans hj)
      subst j
      exact (ej.symm.trans ei) ▸ hk'
    · intro k q hk
      rw [issued]
      exact wf.live_issued k _ ((rows k q).mp hk).2

end Aethel.Entities.Pool

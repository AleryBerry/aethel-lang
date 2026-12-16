import Aethel.Entities.PoolLaws

namespace Aethel.Entities.Pool

/-- Count the occupied slots by their dense rows, including the newly appended row. -/
private theorem length_bound (s : Store T) (exactRows : HandleRowsExact s)
    (active : ActiveRowsBacked s) : s.denseLength ≤ s.capacity := by
  let slot := fun r => (s.denseSlots r).getD 0
  have backed : ∀ {r}, r ∈ List.range s.denseLength →
      slot r < s.capacity ∧ s.state (slot r) = .live r := by
    intro r hr
    obtain ⟨h, hh, _⟩ := active r (List.mem_range.mp hr)
    obtain ⟨_, i, hi, hc, hl, _⟩ := (exactRows h r).mp hh
    simpa [slot, hi] using And.intro hc hl
  have unique : ((List.range s.denseLength).map slot).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun ha hb ne => live_rows_have_distinct_slots s ne (backed ha).2 (backed hb).2)
      List.nodup_range)
  have sub : (List.range s.denseLength).map slot ⊆ List.range s.capacity := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (backed hr).1
  simpa using unique.length_le_of_subset sub

theorem spawned_wellFormed (s : Store T) (v : T) (i : Nat)
    (wf : WellFormed s) (avail : Available s i) : WellFormed (spawnedStore s i v) := by
  simp only [Available, available, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at avail
  obtain ⟨⟨⟨hc, _⟩, free⟩, fresh⟩ := avail
  have other : ∀ {h r}, s.handleRows h = some r → h ≠ handleAt s i :=
    fun {h r} hh eq => fresh (eq ▸ wf.live_issued h r hh)
  have rows : HandleRowsExact (spawnedStore s i v) := by
    intro h r
    simp only [spawnedStore, updateAt, RowBacked, handleAt]
    constructor
    · split
      · rintro ⟨⟩
        exact ⟨Nat.lt_succ_self _, i, ite_eq_left rfl, hc, ite_eq_left rfl, Eq.symm (by assumption)⟩
      · intro hh
        obtain ⟨lt, j, hj, cap, live, eq⟩ := (wf.rows_exact h r).mp hh
        have ne : j ≠ i := fun e => other hh (eq.symm.trans (congrArg (handleAt s) e))
        exact ⟨Nat.lt_succ_of_lt lt, j, (ite_eq_right (Nat.ne_of_lt lt)).trans hj, cap,
          (ite_eq_right ne).trans live, eq⟩
    · rintro ⟨lt, j, hj, cap, live, eq⟩
      by_cases last : r = s.denseLength
      · simp [last] at hj
        simp [hj, ← eq, last]
      · have ne : j ≠ i := fun e =>
          last (SlotState.live.inj ((ite_eq_left e).symm.trans live)).symm
        have hh := (wf.rows_exact h r).mpr ⟨by omega, j, by simpa [last] using hj,
          cap, by simpa [ne] using live, eq⟩
        exact (ite_eq_right (other hh)).trans hh
  have active : ActiveRowsBacked (spawnedStore s i v) := by
    simp only [ActiveRowsBacked, spawnedStore, updateAt]
    intro r lt
    by_cases last : r = s.denseLength
    · exact ⟨handleAt s i, by simp [last], by simp [last]⟩
    · obtain ⟨h, hh, hv⟩ := wf.active_rows_backed r (by omega)
      exact ⟨h, (ite_eq_right (other hh)).trans hh, by simpa [last] using hv⟩
  refine ⟨by simpa [spawnedStore] using wf.capacity_le_slotLimit, length_bound _ rows active,
    rows, active, ?_⟩
  simp only [spawnedStore, updateAt, List.mem_cons]
  intro h r hh
  split at hh
  · exact Or.inl (by assumption)
  · exact Or.inr (wf.live_issued h r hh)

theorem spawn_wellFormed (s : Store T) (v : T) (e : Entity T) (s' : Store T)
    (wf : WellFormed s) (out : spawn s v = .ok (e, s')) : WellFormed s' := by
  unfold spawn at out
  split at out
  · contradiction
  · rename_i chosen _
    cases out
    exact spawned_wellFormed s v chosen.val wf chosen.property

theorem spawn_success_issued (s : Store T) (v : T) (e : Entity T) (s' : Store T)
    (out : spawn s v = .ok (e, s')) :
    s'.issuedHandles = e.handle :: s.issuedHandles := by
  unfold spawn at out
  split at out
  · contradiction
  · cases out
    simp [spawnedStore]

end Aethel.Entities.Pool

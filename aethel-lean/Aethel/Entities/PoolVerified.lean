import Aethel.Entities.PoolSpawn

namespace Aethel.Entities.Pool

abbrev VerifiedStore (T : Type u) := { s : Store T // WellFormed s }

private def verifiedSpawn (s : VerifiedStore T) (v : T) :
    Result (Entity T × VerifiedStore T) Full :=
  match out : spawn s.val v with
  | .err err => .err err
  | .ok (e, t) => .ok (e, ⟨t, spawn_wellFormed _ _ _ _ s.property out⟩)

private theorem spawn_raw {s t : VerifiedStore T} {v : T} {e : Entity T}
    (out : verifiedSpawn s v = .ok (e, t)) : spawn s.val v = .ok (e, t.val) := by
  unfold verifiedSpawn at out
  split at out
  · contradiction
  · cases out
    assumption

/-- The executable pool, restricted to states satisfying the row invariants. -/
def verifiedOps : EntityStore VerifiedStore T where
  spawn := verifiedSpawn
  despawn s h :=
    let p := despawn s.val h
    (p.1, ⟨p.2, despawn_wellFormed _ _ _ _ s.property rfl⟩)
  get s := get s.val
  issued s := s.val.issuedHandles

private theorem despawn_raw {s t : VerifiedStore T} {h : Handle} {v : Option T}
    (out : verifiedOps.despawn s h = (v, t)) : despawn s.val h = (v, t.val) :=
  congrArg (fun p : Option T × VerifiedStore T => (p.1, p.2.val)) out

theorem verified_spawn_get : LawSpawnGet (verifiedOps (T := T)) := by
  have law := spawn_satisfies_spawn_get (T := T)
  unfold LawSpawnGet ops at law
  exact fun v s e t out => law v s.val e t.val (spawn_raw out)

theorem verified_fresh : LawFresh (verifiedOps (T := T)) := by
  have law := spawn_satisfies_fresh (T := T)
  unfold LawFresh ops at law
  exact fun v s e t out => law v s.val e t.val (spawn_raw out)

theorem verified_frame : LawFrame (verifiedOps (T := T)) := by
  intro s h k ne
  exact ⟨fun v e t out eq => spawn_frame_on_wf s.val h k
      (rowsExact_implies_rowBound _ s.property.rows_exact) ne v e t.val (spawn_raw out) eq,
    fun v t out => despawn_frame_on_wf s.val h k v t.val s.property ne
      (despawn_raw out)⟩

private theorem stays_dead {s t : VerifiedStore T} (h : Handle)
    (path : Reachable verifiedOps s t) (issued : h ∈ s.val.issuedHandles)
    (dead : get s.val h = none) : get t.val h = none := by
  induction path with
  | refl => exact dead
  | @step a b c step _ ih => cases step with
    | spawn v e out =>
      have ne : e.handle ≠ h := fun eq => verified_fresh v a e b out
        (eq.symm ▸ issued : e.handle ∈ a.val.issuedHandles)
      apply ih
      · rw [spawn_success_issued _ _ _ _ (spawn_raw out)]
        exact List.mem_cons_of_mem _ issued
      · exact ((verified_frame a _ _ ne).1
          v e b out rfl).trans dead
    | despawn k v out =>
      have raw := despawn_raw out
      apply ih
      · rwa [despawn_issued _ _ _ _ raw]
      · by_cases eq : k = h
        · subst k
          cases v with
          | none => rwa [← despawn_failure _ _ _ raw]
          | some x => exact despawn_success_get_none _ _ _ _ a.property raw
        · exact (despawn_frame_on_wf _ _ _ _ _ a.property eq raw).trans dead

theorem verified_despawn_kills : LawDespawnKills (verifiedOps (T := T)) := by
  intro s h v t out
  have raw := despawn_raw out
  have dead := despawn_success_get_none _ _ _ _ s.property raw
  have issued : h ∈ t.val.issuedHandles := by
    rw [despawn_issued _ _ _ _ raw]
    exact despawn_success_issued _ _ _ _ s.property raw
  exact ⟨dead, fun _ path => stays_dead h path issued dead⟩

/-- Every finite sequence of raw pool operations preserves the row invariants. -/
theorem reachable_wellFormed {s t : Store T} (wf : WellFormed s)
    (path : Reachable ops s t) : WellFormed t := by
  induction path with
  | refl => exact wf
  | @step a b c step _ ih =>
    apply ih
    cases step with
    | spawn v e out => exact spawn_wellFormed a v e b wf (by simpa [ops] using out)
    | despawn h v out => exact despawn_wellFormed a h v b wf (by simpa [ops] using out)

end Aethel.Entities.Pool

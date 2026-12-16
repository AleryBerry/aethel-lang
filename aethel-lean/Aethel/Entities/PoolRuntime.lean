import Aethel.Entities.PoolVerified

/-!
The free chain is represented in traversal order, with the head first.
The model's handle map and issuance history serve as ghost state. The runtime
lookup and slot selection consult neither. The reference scan and LIFO
reuse both implement the specification allowing any available slot.
-/
namespace Aethel.Entities.Pool.Runtime

structure Valid (s : Store T) : Prop extends WellFormed s where
  brand_range : 0 < s.brand ∧ s.brand < brandLimit
  gen_bound : ∀ i, s.generation i ≤ generationMax
  live : ∀ i r, i < s.capacity → s.state i = .live r →
    r < s.denseLength ∧ s.denseSlots r = some i
  history : ∀ i g, i < s.capacity → (⟨logicalIndex s.brand i, g⟩ : Handle) ∈ s.issuedHandles →
    g < s.generation i ∨ (g = s.generation i ∧ s.state i ≠ .free)

def Chain (s : Store T) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ i, i ∈ xs ↔ i < s.capacity ∧ s.state i = .free

def release (s : Store T) (i : Nat) (xs : List Nat) : List Nat :=
  if s.generation i = generationMax then xs else i :: xs

theorem despawn_refines {s t : Store T} {xs : List Nat} (ok : Valid s) (chain : Chain s xs)
    {h : Handle} {v : T} (out : despawn s h = (some v, t)) :
    Valid t ∧ Chain t (release s (h.index % slotLimit) xs) := by
  obtain ⟨_, _, r, m, st, valid, _, rev, rfl⟩ := despawn_success_decompose s h v t out
  generalize h.index % slotLimit = i at *
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨ci, lr⟩, gi⟩, _⟩, _⟩ := valid
  obtain ⟨k, hk, _⟩ := ok.active_rows_backed (s.denseLength - 1) (by omega)
  obtain ⟨j, hj, cm, sm, _⟩ := rowsExact_lookup s ok.toWellFormed k _ hk
  cases Option.some.inj (rev.symm.trans hj)
  let t := despawnedStore s h i r m
  have cap : t.capacity = s.capacity := by simp [t, despawnedStore]
  have other (a : Nat) (ne : a ≠ i) : t.state a = .free ↔ s.state a = .free := by
    rw [show t.state = _ from despawnedStore_state ..]
    split <;> simp [updateAt, ne] <;> split <;> simp_all
  have removed : t.state i = (if s.generation i = generationMax then .retired else .free) := by
    rw [show t.state = _ from despawnedStore_state ..]
    split <;> simp [updateAt] <;> split <;> grind
  refine ⟨⟨despawn_wellFormed _ _ _ _ ok.toWellFormed out, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [t, despawnedStore] using ok.brand_range
  · intro a
    rw [despawnedStore_generation]
    by_cases ai : a = i
    · subst a
      simp only [updateAt, ite_true]
      split
      · exact ok.gen_bound i
      · have := ok.gen_bound i; omega
    · simp only [updateAt, ite_eq_right ai]
      exact ok.gen_bound a
  · intro a q ca live
    have ai : a ≠ i := by rintro rfl; rw [removed] at live; split at live <;> contradiction
    rw [despawnedStore_state] at live
    rw [despawnedStore_length, despawnedStore_slots]
    by_cases am : a = m
    · subst a
      split at live <;> simp_all [updateAt] <;> grind
    · have old : s.state a = .live q := by split at live <;> simpa [updateAt, ai, am] using live
      obtain ⟨lq, sq⟩ := ok.live a q (cap ▸ ca) old
      unfold updateAt
      grind
  · intro a g ca mem
    have prev := ok.history a g (cap ▸ ca) (by simpa [despawnedStore] using mem)
    rw [despawnedStore_generation]
    by_cases ai : a = i
    · subst a
      rw [removed]
      unfold updateAt
      grind
    · simp only [updateAt, ite_eq_right ai]
      exact prev.imp_right (fun p => ⟨p.1, fun e => p.2 ((other a ai).mp e)⟩)
  · unfold release
    split <;> simp [chain.1, chain.2, st]
  · intro a
    change a ∈ release s i xs ↔ a < t.capacity ∧ t.state a = .free
    by_cases ai : a = i
    · subst a
      unfold release
      split <;> simp_all [chain.2]
    · unfold release
      split <;> simp [ai, chain.2, cap, other a ai]

def resolve (s : Store T) (h : Handle) : Option Nat :=
  let i := h.index % slotLimit
  if h.index / slotLimit = s.brand ∧ i < s.capacity ∧ h.generation = s.generation i then
    match s.state i with
    | .live r => some r
    | _ => none
  else none

def packedResolve (s : Store T) (word : Nat) : Option Nat :=
  match unpackHandle word with
  | none => none
  | some (b, g, i) =>
    if b = s.brand ∧ i < s.capacity ∧ g = s.generation i then
      match s.state i with
      | .live r => some r
      | _ => none
    else none

theorem packedResolve_eq {s : Store T} (w : Nat) {b g i : Nat}
    (h : unpackHandle w = some (b, g, i)) :
    packedResolve s w = resolve s ⟨logicalIndex b i, g⟩ := by
  have hi : i < slotLimit := by
    unfold unpackHandle at h
    split at h <;> simp_all
    rw [← h.2.2.2]
    exact Nat.mod_lt _ (by unfold slotLimit; decide)
  simp only [packedResolve, h, resolve, logicalIndex]
  have hmod : (b * slotLimit + i) % slotLimit = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hdiv : (b * slotLimit + i) / slotLimit = b := by
    rw [Nat.mul_comm, Nat.mul_add_div (by unfold slotLimit; decide), Nat.div_eq_of_lt hi, Nat.add_zero]
  simp only [hmod, hdiv]

theorem resolve_eq {s : Store T} (ok : Valid s) (h : Handle) :
    resolve s h = s.handleRows h := by
  apply Option.ext
  intro r
  rw [ok.rows_exact]
  constructor
  · simp only [resolve]
    split
    · rename_i cond
      split
      · rename_i q live
        rintro ⟨⟩
        obtain ⟨lr, rev⟩ := ok.live _ _ cond.2.1 live
        exact ⟨lr, _, rev, cond.2.1, live, (handle_eq_handleAt s h _ cond.1 rfl cond.2.2).symm⟩
      · simp
    · simp
  · rintro ⟨_, i, _, ci, live, rfl⟩
    have lt := Nat.lt_of_lt_of_le ci ok.capacity_le_slotLimit
    simp [resolve, handleAt, logicalIndex, Nat.mul_comm s.brand slotLimit,
      Nat.mod_eq_of_lt lt, Nat.mul_add_div (by unfold slotLimit; decide : 0 < slotLimit),
      Nat.div_eq_of_lt lt, ci, live]

theorem get_refines {s : Store T} (ok : Valid s) (h : Handle) :
    (resolve s h).bind s.denseValues = get s h := by
  rw [resolve_eq ok, get_eq_ghostMapValue s h (rowsExact_implies_rowBound _ ok.rows_exact)]
  cases e : s.handleRows h <;> simp [ghostMapValue, e]

theorem empty_valid (brand capacity : Nat) (hb : 0 < brand) (hb' : brand < brandLimit) :
    Valid (empty (T := T) brand capacity) ∧ Chain (empty (T := T) brand capacity)
      (List.range (min capacity slotLimit)) := by
  refine ⟨⟨empty_wellFormed .., ⟨hb, hb'⟩, ?_, ?_, ?_⟩, List.nodup_range, ?_⟩ <;> simp [empty]

theorem available_iff {s : Store T} (ok : Valid s) (i : Nat) :
    Available s i ↔ i < s.capacity ∧ s.state i = .free := by
  simp only [Available, available, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun p => ⟨p.1.1.1, p.1.2⟩, fun ⟨ci, free⟩ =>
    ⟨⟨⟨ci, Nat.lt_of_lt_of_le ci ok.capacity_le_slotLimit⟩, free⟩, fun mem =>
      (ok.history i _ ci mem).elim (Nat.lt_irrefl _) (fun p => p.2 free)⟩⟩

theorem full_refines {s : Store T} (ok : Valid s) (chain : Chain s []) (v : T) :
    spawn s v = .err .full := by
  apply spawn_full_if_no_free
  cases findFree s with
  | none => rfl
  | some p => exact False.elim (List.not_mem_nil ((chain.2 _).mpr
      ((available_iff ok _).mp p.property)))

theorem spawn_valid {s : Store T} (ok : Valid s) {i : Nat} (av : Available s i) (v : T) :
    Valid (spawnedStore s i v) := by
  obtain ⟨ci, free⟩ := (available_iff ok _).mp av
  refine ⟨spawned_wellFormed s v i ok.toWellFormed av,
    by simpa [spawnedStore] using ok.brand_range,
    by simpa [spawnedStore] using ok.gen_bound, ?_, ?_⟩
  · simp only [spawnedStore, updateAt]
    intro j r cj live
    have old := ok.live j r cj
    grind
  · simp only [spawnedStore, updateAt, List.mem_cons, handleAt, Handle.mk.injEq, logicalIndex]
    intro j g cj mem
    have old := ok.history j g cj
    unfold logicalIndex at old
    grind

theorem spawn_refines {s : Store T} {xs : List Nat} {i : Nat} (ok : Valid s)
    (chain : Chain s (i :: xs)) (v : T) :
    Available s i ∧ Valid (spawnedStore s i v) ∧ Chain (spawnedStore s i v) xs := by
  have av := (available_iff ok i).mpr ((chain.2 i).mp List.mem_cons_self)
  obtain ⟨ne, nd⟩ := List.nodup_cons.mp chain.1
  refine ⟨av, spawn_valid ok av v, nd, ?_⟩
  intro j
  by_cases eq : j = i
  · simp [eq, spawnedStore, updateAt, ne]
  · simpa [spawnedStore, updateAt, eq] using chain.2 j

theorem reachable_valid {s t : Store T} (ok : Valid s) (path : Reachable ops s t) :
    Valid t := by
  induction path with
  | refl => exact ok
  | @step a b c step _ ih =>
    apply ih
    cases step with
    | spawn v e out =>
      simp only [ops, spawn] at out
      split at out
      · contradiction
      · cases out
        exact spawn_valid ok (Subtype.property _) v
    | despawn h v out =>
      simp only [ops] at out
      cases v with
      | none => exact despawn_failure a h b out ▸ ok
      | some v =>
        let xs := (List.range a.capacity).filter fun i => a.state i == .free
        have chain : Chain a xs := ⟨List.nodup_range.sublist (List.filter_sublist), by simp [xs]⟩
        exact (despawn_refines ok chain out).1

/-- Only links reachable from the free head matter. Live slots can retain old links. -/
def Linked (next : Nat → Option Nat) : Option Nat → List Nat → Prop
  | head, [] => head = none
  | head, i :: xs => head = some i ∧ Linked next (next i) xs

theorem pop_linked {next : Nat → Option Nat} {i : Nat} {xs : List Nat}
    (links : Linked next (some i) xs) : ∃ tail, xs = i :: tail ∧ Linked next (next i) tail := by
  cases xs <;> simp [Linked] at *
  obtain ⟨rfl, rest⟩ := links
  exact ⟨_, ⟨rfl, rfl⟩, rest⟩

private theorem update_linked {next : Nat → Option Nat} {head : Option Nat} {xs : List Nat}
    {i : Nat} (links : Linked next head xs) (absent : i ∉ xs) (v : Option Nat) :
    Linked (updateAt next i v) head xs := by
  induction xs generalizing head with
  | nil => exact links
  | cons j ys ih =>
    simp only [List.mem_cons, not_or] at absent
    simp only [Linked, updateAt, ite_eq_right (Ne.symm absent.1)]
    exact ⟨links.1, ih links.2 absent.2⟩

theorem push_linked {next : Nat → Option Nat} {head : Option Nat} {xs : List Nat}
    {i : Nat} (links : Linked next head xs) (absent : i ∉ xs) :
    Linked (updateAt next i head) (some i) (i :: xs) := by
  rw [Linked, show updateAt next i head i = head by simp [updateAt]]
  exact ⟨rfl, update_linked links absent head⟩


def initialLink (n i : Nat) : Option Nat := if i < n then some i else none

private theorem initial_segment (n start len : Nat) (bound : start + len = n) :
    Linked (fun i => initialLink n (i+1)) (initialLink n start) (List.range' start len) := by
  induction len generalizing start with
  | zero => simp [Linked, initialLink, show start = n by omega]
  | succ len ih =>
    rw [List.range'_succ, Linked]
    exact ⟨by simp [initialLink, show start < n by omega], ih (start+1) (by omega)⟩

theorem initial_linked (n : Nat) :
    Linked (fun i => initialLink n (i+1)) (initialLink n 0) (List.range n) := by
  simpa [List.range_eq_range'] using initial_segment n 0 n (Nat.zero_add _)

end Aethel.Entities.Pool.Runtime

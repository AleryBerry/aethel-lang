import Aethel.Laws.PointPackage

namespace Aethel.PointPackage
open PointLaws LawAutoProver

abbrev Evidence := {d : Declaration // d.Valid}

private def atValue (slot value : Nat) (d : Declaration) : Declaration :=
  let subst := substituteProp (fun i => if i = slot then .const value else .var i)
  ⟨d.premises.map subst, subst d.conclusion⟩

/-- Only split on an explicit upper bound which is itself a premise.
    Each leaf closes symbolically, even when some variables remain free. -/
def splitFinite (d : Declaration) : List (Nat × Nat) → Bool
  | [] => provePoint d.premises d.conclusion
  | (slot, bound) :: rest =>
    d.premises.contains (.lt (.var slot) (.const bound)) &&
    (List.range bound).all fun value => splitFinite (atValue slot value d) rest

theorem splitFinite_sound {d : Declaration} {bounds : List (Nat × Nat)}
    (ok : splitFinite d bounds = true) : d.Valid := by
  induction bounds generalizing d with
  | nil => exact fun env valid => provePoint_sound _ _ env ok valid
  | cons pair rest ih =>
    obtain ⟨slot, bound⟩ := pair
    simp only [splitFinite, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at ok
    intro env valid
    have inRange : env slot < bound := valid _ ok.1
    have leaf := ih (ok.2 _ (List.mem_range.mpr inRange))
    have same : argumentsEnv (fun i => if i = slot then .const (env slot) else .var i) env = env := by
      funext i
      by_cases h : i = slot <;> simp [argumentsEnv, h, LawExpr.eval]
    have result := leaf env (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rw [substituteProp_holds, same]
      exact valid q hq)
    simp only [atValue, substituteProp_holds, same] at result
    exact result

def discharge (proofs : List Evidence) (widths : List Nat) (d : Declaration) :
    Option (PLift d.Valid) := do
  if let some proof := proofs.find? (fun p => p.val == d) then
    if eq : proof.val = d then return ⟨eq ▸ proof.property⟩
  if h : d.check = true then return ⟨d.check_sound h⟩
  if h : provePoint d.premises d.conclusion = true then
    return ⟨fun env valid => provePoint_sound _ _ env h valid⟩
  guard (widths.sum ≤ 16)
  let bounds := widths.zipIdx.map fun (w, id) => (id, 2^w)
  if ok : splitFinite d bounds = true then return ⟨splitFinite_sound ok⟩
  none

def checkClauses (proofs : List Evidence) (widths : List Nat) :
    (ds : List Declaration) → Option (PLift (∀ d ∈ ds, d.Valid))
  | [] => some ⟨by simp⟩
  | d :: ds => do
    let ⟨proof⟩ ← discharge proofs widths d
    let ⟨rest⟩ ← checkClauses proofs widths ds
    return ⟨by simp only [List.forall_mem_cons]; exact ⟨proof, rest⟩⟩

end Aethel.PointPackage

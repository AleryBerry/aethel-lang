import Aethel.Laws.TypedExpression

namespace Aethel.Laws.TypedExpression

open Aethel.Laws.TypedValues
open Aethel.PointPackage

/-! A constructive well-typed logical input for every recursive type. The
record case uses an auxiliary list traversal so recursion follows the type
structure rather than relying on a choice of runtime values. -/
mutual
  def defaultRaw : Ty → RawValue
    | .bool => .bool false
    | .integer kind => .integer kind 0
    | .strictFloat kind => .strictFloat kind 0
    | .record fields => .record (defaultRaws fields)
    | .option _ => .none
    | .result ok _ => .ok (defaultRaw ok)
    | .array _ => .array []
    | .slice _ => .slice []
  termination_by ty => sizeOf ty

  def defaultRaws : List Ty → List RawValue
    | [] => []
    | ty :: types => defaultRaw ty :: defaultRaws types
  termination_by types => sizeOf types
  decreasing_by
    all_goals simp_wf <;> omega
end

theorem defaultRaws_length (types : List Ty) : (defaultRaws types).length = types.length := by
  induction types with
  | nil => simp [defaultRaws]
  | cons ty types ih => simp [defaultRaws, ih]

private def depthStep (depth : Nat) (ty : Ty) : Nat := max depth (ty.depth + 1)

private theorem depthFold_mono (types : List Ty) {left right : Nat}
    (bound : left ≤ right) :
    types.foldl depthStep left ≤ types.foldl depthStep right := by
  induction types generalizing left right with
  | nil => exact bound
  | cons ty types ih =>
      simp only [List.foldl_cons]
      apply ih
      exact Nat.max_le_of_le_of_le
        (Nat.le_trans bound (Nat.le_max_left _ _)) (Nat.le_max_right _ _)

private theorem depth_le_depthFold (types : List Ty) (depth : Nat) :
    depth ≤ types.foldl depthStep depth := by
  induction types generalizing depth with
  | nil => exact Nat.le_refl _
  | cons ty types ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) (ih (max depth (ty.depth + 1)))

private theorem field_depth_lt_record_depth {types : List Ty} {field : Ty}
    (member : field ∈ types) : field.depth < (Ty.record types).depth := by
  have fieldBound : field.depth + 1 ≤ types.foldl depthStep 0 := by
    induction types with
    | nil => simp at member
    | cons head tail ih =>
        change field.depth + 1 ≤ tail.foldl depthStep (max 0 (head.depth + 1))
        rcases List.mem_cons.mp member with same | member
        · cases same
          exact Nat.le_trans (Nat.le_max_right _ _) (depth_le_depthFold tail _)
        · have tailBound := ih member
          have shifted := depthFold_mono tail (left := 0)
            (right := max 0 (head.depth + 1)) (Nat.zero_le _)
          exact Nat.le_trans tailBound shifted
  simp only [Ty.depth]
  change field.depth < types.foldl depthStep 0
  exact Nat.lt_of_succ_le fieldBound

private theorem zero_fits : (kind : IntegerType) → kind.Fits 0
  | .unsigned width => by
      simp only [IntegerType.Fits]
      exact ⟨by omega, Int.pow_pos (by decide : (0 : Int) < 2)⟩
  | .signed width => by
      simp only [IntegerType.Fits]
      have positive : 0 < (2 : Int) ^ (width.bits - 1) :=
        Int.pow_pos (by decide : (0 : Int) < 2)
      constructor <;> omega

mutual
  theorem defaultRaw_checked : (ty : Ty) → (fuel : Nat) → ty.depth < fuel →
      validateFuel fuel ty (defaultRaw ty) = true
    | .bool, _fuel + 1, _ => by simp [validateFuel, defaultRaw]
    | .integer kind, _fuel + 1, _ => by
        simp [validateFuel, defaultRaw, zero_fits]
    | .strictFloat kind, _fuel + 1, _ => by simp [validateFuel, defaultRaw]
    | .record types, fuel + 1, bound => by
        simp only [validateFuel, defaultRaw]
        apply defaultRaws_checked types fuel
        intro field member
        have fieldBound := field_depth_lt_record_depth member
        omega
    | .option _, _fuel + 1, _ => by simp [validateFuel, defaultRaw]
    | .result ok error, fuel + 1, bound => by
        simp only [validateFuel, defaultRaw]
        apply defaultRaw_checked ok fuel
        have : ok.depth < (Ty.result ok error).depth := by simp [Ty.depth]; omega
        omega
    | .array _, _fuel + 1, _ => by simp [validateFuel, defaultRaw, validateElements]
    | .slice _, _fuel + 1, _ => by simp [validateFuel, defaultRaw, validateElements]
  termination_by ty fuel _ => sizeOf ty
  decreasing_by
    all_goals simp_wf <;> omega

  theorem defaultRaws_checked : (types : List Ty) → (fuel : Nat) →
      (bound : ∀ ty, ty ∈ types → ty.depth < fuel) →
      validateFields (validateFuel fuel) types (defaultRaws types) = true
    | [], _fuel, _ => by simp [validateFields, defaultRaws]
    | ty :: types, fuel, bound => by
        simp only [validateFields, defaultRaws, Bool.and_eq_true]
        constructor
        · exact defaultRaw_checked ty fuel (bound ty (by simp))
        · exact defaultRaws_checked types fuel (by
            intro field member
            exact bound field (by simp [member]))
  termination_by types fuel _ => sizeOf types
  decreasing_by
    all_goals simp_wf <;> omega
end

mutual
  theorem defaultRaw_typed : (ty : Ty) → HasType (defaultRaw ty) ty
    | .bool => by simpa [defaultRaw] using HasType.bool false
    | .integer kind => by
        simp only [defaultRaw]
        apply HasType.integer
        simp only [IntegerType.Fits]
        cases kind with
        | unsigned width =>
            constructor
            · omega
            · exact Int.pow_pos (by decide : (0 : Int) < 2)
        | signed width =>
            have positive : 0 < (2 : Int) ^ (width.bits - 1) :=
              Int.pow_pos (by decide : (0 : Int) < 2)
            constructor
            · omega
            · exact positive
    | .strictFloat kind => by simpa [defaultRaw] using HasType.strictFloat kind 0
    | .record fields => by
        simp only [defaultRaw]
        apply HasType.record
        · exact (defaultRaws_length fields).symm
        · intro index fieldBound valueBound
          have typed := defaultRaws_typed fields index fieldBound
          simpa [defaultRaws_length] using typed
    | .option element => by simpa [defaultRaw] using HasType.none element
    | .result ok error => by simpa [defaultRaw] using HasType.ok (defaultRaw_typed ok)
    | .array element => by
        simp only [defaultRaw]
        exact HasType.array (by simp)
    | .slice element => by
        simp only [defaultRaw]
        exact HasType.slice (by simp)
  termination_by ty => sizeOf ty
  decreasing_by
    all_goals simp_wf <;> omega

  theorem defaultRaws_typed : (types : List Ty) →
      ∀ index (bound : index < types.length),
        HasType ((defaultRaws types)[index]'(by rw [defaultRaws_length]; exact bound)) types[index]
    | [], index, bound => by simp at bound
    | ty :: types, index, bound => by
        cases index with
        | zero => simpa [defaultRaws] using defaultRaw_typed ty
        | succ index =>
            have tailBound : index < types.length := by simp at bound; omega
            simpa [defaultRaws] using defaultRaws_typed types index tailBound
  termination_by types => sizeOf types
  decreasing_by
    all_goals simp_wf <;> omega
end

def defaultEnvironment (parameters : List TypedParameter) : Environment :=
  parameters.map fun parameter => ⟨parameter.name, parameter.type, defaultRaw parameter.type⟩

private theorem findDefaultBinding (parameters : List TypedParameter)
    (namesUnique : (parameters.map TypedParameter.name).Nodup)
    (parameter : TypedParameter) (member : parameter ∈ parameters) :
    (defaultEnvironment parameters).find?
      (fun entry : Binding => entry.name == parameter.name) =
        some ⟨parameter.name, parameter.type, defaultRaw parameter.type⟩ := by
  induction parameters with
  | nil => cases member
  | cons head tail ih =>
      change (List.find? (fun entry : Binding => entry.name == parameter.name)
        (⟨head.name, head.type, defaultRaw head.type⟩ :: defaultEnvironment tail)) = _
      by_cases sameName : head.name == parameter.name
      · have namesEqual : head.name = parameter.name := of_decide_eq_true sameName
        rcases List.mem_cons.mp member with same | memberTail
        · cases same
          simp
        · have nameInTail : head.name ∈ tail.map TypedParameter.name := by
            exact List.mem_map.mpr ⟨parameter, memberTail, namesEqual.symm⟩
          have notInTail := (List.nodup_cons.mp namesUnique).1
          exact False.elim (notInTail nameInTail)
      · rcases List.mem_cons.mp member with same | memberTail
        · cases same
          simp at sameName
        · simp [sameName]
          exact ih (List.nodup_cons.mp namesUnique).2 memberTail

theorem defaultEnvironment_valid (parameters : List TypedParameter)
    (namesUnique : (parameters.map TypedParameter.name).Nodup) :
    TypedParameters.EnvironmentValid parameters (defaultEnvironment parameters) := by
  intro parameter member
  refine ⟨⟨parameter.name, parameter.type, defaultRaw parameter.type⟩,
    findDefaultBinding parameters namesUnique parameter member, ?_, ?_⟩
  · simp
  · exact defaultRaw_checked parameter.type (parameter.type.depth + 1) (by omega)

end Aethel.Laws.TypedExpression

import Aethel.Laws.StrictFloat
import Aethel.Layout.IntegerTypes

/-! Typed logical values for recursive Aethel laws. This module is independent
of physical layout and uses no native floating point operations. -/
namespace Aethel.Laws.TypedValues

inductive Ty where
  | bool
  | integer (kind : IntegerType)
  | strictFloat (kind : StrictFloat.Kind)
  | record (fields : List Ty)
  | option (element : Ty)
  | result (ok error : Ty)
  | array (element : Ty)
  | slice (element : Ty)
  deriving Repr

mutual
  def decEqTy : (left right : Ty) → Decidable (left = right)
    | .bool, .bool => isTrue rfl
    | .integer left, .integer right =>
        if h : left = right then
          isTrue (by cases h; rfl)
        else
          isFalse (by intro equality; cases equality; exact h rfl)
    | .strictFloat left, .strictFloat right =>
        if h : left = right then
          isTrue (by cases h; rfl)
        else
          isFalse (by intro equality; cases equality; exact h rfl)
    | .record left, .record right =>
        match decEqTyList left right with
        | isTrue h => isTrue (by cases h; rfl)
        | isFalse h => isFalse (by intro equality; cases equality; exact h rfl)
    | .option left, .option right =>
        match decEqTy left right with
        | isTrue h => isTrue (by cases h; rfl)
        | isFalse h => isFalse (by intro equality; cases equality; exact h rfl)
    | .result leftOk leftError, .result rightOk rightError =>
        match decEqTy leftOk rightOk, decEqTy leftError rightError with
        | isTrue hOk, isTrue hError =>
            isTrue (by cases hOk; cases hError; rfl)
        | isFalse hOk, _ =>
            isFalse (by intro equality; cases equality; exact hOk rfl)
        | _, isFalse hError =>
            isFalse (by intro equality; cases equality; exact hError rfl)
    | .array left, .array right =>
        match decEqTy left right with
        | isTrue h => isTrue (by cases h; rfl)
        | isFalse h => isFalse (by intro equality; cases equality; exact h rfl)
    | .slice left, .slice right =>
        match decEqTy left right with
        | isTrue h => isTrue (by cases h; rfl)
        | isFalse h => isFalse (by intro equality; cases equality; exact h rfl)
    | .bool, .integer _ =>
        isFalse (by intro equality; cases equality)
    | .bool, .strictFloat _ =>
        isFalse (by intro equality; cases equality)
    | .bool, .record _ =>
        isFalse (by intro equality; cases equality)
    | .bool, .option _ =>
        isFalse (by intro equality; cases equality)
    | .bool, .result _ _ =>
        isFalse (by intro equality; cases equality)
    | .bool, .array _ =>
        isFalse (by intro equality; cases equality)
    | .bool, .slice _ =>
        isFalse (by intro equality; cases equality)
    | .integer _, .bool =>
        isFalse (by intro equality; cases equality)
    | .integer _, .strictFloat _ =>
        isFalse (by intro equality; cases equality)
    | .integer _, .record _ =>
        isFalse (by intro equality; cases equality)
    | .integer _, .option _ =>
        isFalse (by intro equality; cases equality)
    | .integer _, .result _ _ =>
        isFalse (by intro equality; cases equality)
    | .integer _, .array _ =>
        isFalse (by intro equality; cases equality)
    | .integer _, .slice _ =>
        isFalse (by intro equality; cases equality)
    | .strictFloat _, .bool =>
        isFalse (by intro equality; cases equality)
    | .strictFloat _, .integer _ =>
        isFalse (by intro equality; cases equality)
    | .strictFloat _, .record _ =>
        isFalse (by intro equality; cases equality)
    | .strictFloat _, .option _ =>
        isFalse (by intro equality; cases equality)
    | .strictFloat _, .result _ _ =>
        isFalse (by intro equality; cases equality)
    | .strictFloat _, .array _ =>
        isFalse (by intro equality; cases equality)
    | .strictFloat _, .slice _ =>
        isFalse (by intro equality; cases equality)
    | .record _, .bool =>
        isFalse (by intro equality; cases equality)
    | .record _, .integer _ =>
        isFalse (by intro equality; cases equality)
    | .record _, .strictFloat _ =>
        isFalse (by intro equality; cases equality)
    | .record _, .option _ =>
        isFalse (by intro equality; cases equality)
    | .record _, .result _ _ =>
        isFalse (by intro equality; cases equality)
    | .record _, .array _ =>
        isFalse (by intro equality; cases equality)
    | .record _, .slice _ =>
        isFalse (by intro equality; cases equality)
    | .option _, .bool =>
        isFalse (by intro equality; cases equality)
    | .option _, .integer _ =>
        isFalse (by intro equality; cases equality)
    | .option _, .strictFloat _ =>
        isFalse (by intro equality; cases equality)
    | .option _, .record _ =>
        isFalse (by intro equality; cases equality)
    | .option _, .result _ _ =>
        isFalse (by intro equality; cases equality)
    | .option _, .array _ =>
        isFalse (by intro equality; cases equality)
    | .option _, .slice _ =>
        isFalse (by intro equality; cases equality)
    | .result _ _, .bool =>
        isFalse (by intro equality; cases equality)
    | .result _ _, .integer _ =>
        isFalse (by intro equality; cases equality)
    | .result _ _, .strictFloat _ =>
        isFalse (by intro equality; cases equality)
    | .result _ _, .record _ =>
        isFalse (by intro equality; cases equality)
    | .result _ _, .option _ =>
        isFalse (by intro equality; cases equality)
    | .result _ _, .array _ =>
        isFalse (by intro equality; cases equality)
    | .result _ _, .slice _ =>
        isFalse (by intro equality; cases equality)
    | .array _, .bool =>
        isFalse (by intro equality; cases equality)
    | .array _, .integer _ =>
        isFalse (by intro equality; cases equality)
    | .array _, .strictFloat _ =>
        isFalse (by intro equality; cases equality)
    | .array _, .record _ =>
        isFalse (by intro equality; cases equality)
    | .array _, .option _ =>
        isFalse (by intro equality; cases equality)
    | .array _, .result _ _ =>
        isFalse (by intro equality; cases equality)
    | .array _, .slice _ =>
        isFalse (by intro equality; cases equality)
    | .slice _, .bool =>
        isFalse (by intro equality; cases equality)
    | .slice _, .integer _ =>
        isFalse (by intro equality; cases equality)
    | .slice _, .strictFloat _ =>
        isFalse (by intro equality; cases equality)
    | .slice _, .record _ =>
        isFalse (by intro equality; cases equality)
    | .slice _, .option _ =>
        isFalse (by intro equality; cases equality)
    | .slice _, .result _ _ =>
        isFalse (by intro equality; cases equality)
    | .slice _, .array _ =>
        isFalse (by intro equality; cases equality)

  def decEqTyList : (left right : List Ty) → Decidable (left = right)
    | [], [] => isTrue rfl
    | leftHead :: leftTail, rightHead :: rightTail =>
        match decEqTy leftHead rightHead, decEqTyList leftTail rightTail with
        | isTrue hHead, isTrue hTail =>
            isTrue (by cases hHead; cases hTail; rfl)
        | isFalse hHead, _ =>
            isFalse (by intro equality; exact hHead (List.cons.inj equality).1)
        | _, isFalse hTail =>
            isFalse (by intro equality; exact hTail (List.cons.inj equality).2)
    | [], _ :: _ => isFalse (by intro equality; cases equality)
    | _ :: _, [] => isFalse (by intro equality; cases equality)
end

instance : DecidableEq Ty := decEqTy

instance : BEq Ty where
  beq left right := decide (left = right)

instance : LawfulBEq Ty where
  rfl := by intro value; simp
  eq_of_beq := by
    intro left right checked
    exact of_decide_eq_true checked

def Ty.depth : Ty → Nat
  | .bool | .integer _ | .strictFloat _ => 1
  | .record fields => fields.foldl (fun depth field => max depth (field.depth + 1)) 0
  | .option element | .array element | .slice element => element.depth + 1
  | .result success failure => max success.depth failure.depth + 1

mutual
  def Ty.containsStrictFloat : Ty → Bool
    | .strictFloat _ => true
    | .record fields => containsStrictFloatList fields
    | .option element | .array element | .slice element => element.containsStrictFloat
    | .result success failure => success.containsStrictFloat || failure.containsStrictFloat
    | .bool | .integer _ => false

  def containsStrictFloatList : List Ty → Bool
    | [] => false
    | element :: rest => element.containsStrictFloat || containsStrictFloatList rest
end

/-- An untyped input shape. Validation assigns its recursive language type. -/
inductive RawValue where
  | bool (value : Bool)
  | integer (kind : IntegerType) (value : Int)
  | strictFloat (kind : StrictFloat.Kind) (bits : StrictFloat.Bits kind)
  | record (fields : List RawValue)
  | none
  | some (value : RawValue)
  | ok (value : RawValue)
  | error (value : RawValue)
  | array (values : List RawValue)
  | slice (values : List RawValue)
  deriving Repr

/-- Independent declarative typing specification for raw values. -/
inductive HasType : RawValue → Ty → Prop where
  | bool (value : Bool) : HasType (.bool value) .bool
  | integer (kind : IntegerType) (value : Int) (fits : kind.Fits value) :
      HasType (.integer kind value) (.integer kind)
  | strictFloat (kind : StrictFloat.Kind) (bits : StrictFloat.Bits kind) :
      HasType (.strictFloat kind bits) (.strictFloat kind)
  | record {fields : List Ty} {values : List RawValue}
      (length : fields.length = values.length)
      (typed : ∀ index (fieldBound : index < fields.length)
        (valueBound : index < values.length),
        HasType (values[index]) (fields[index])) :
      HasType (.record values) (.record fields)
  | none (element : Ty) : HasType .none (.option element)
  | some {element : Ty} {value : RawValue} (typed : HasType value element) :
      HasType (.some value) (.option element)
  | ok {ok error : Ty} {value : RawValue} (typed : HasType value ok) :
      HasType (.ok value) (.result ok error)
  | error {ok error : Ty} {value : RawValue} (typed : HasType value error) :
      HasType (.error value) (.result ok error)
  | array {element : Ty} {values : List RawValue}
      (typed : ∀ value ∈ values, HasType value element) :
      HasType (.array values) (.array element)
  | slice {element : Ty} {values : List RawValue}
      (typed : ∀ value ∈ values, HasType value element) :
      HasType (.slice values) (.slice element)

/-- Structural list checking is parameterized by a recursive element checker. -/
def validateFields (check : Ty → RawValue → Bool) : List Ty → List RawValue → Bool
  | [], [] => true
  | field :: fields, value :: values =>
      check field value && validateFields check fields values
  | _, _ => false

def validateElements (check : Ty → RawValue → Bool) (element : Ty) :
    List RawValue → Bool
  | [] => true
  | value :: values => check element value && validateElements check element values

/-- Executable, fuel-bounded validation of arbitrary raw logical values. -/
def validateFuel : Nat → Ty → RawValue → Bool
  | 0, _, _ => false
  | _fuel + 1, .bool, .bool _ => true
  | _fuel + 1, .integer expected, .integer actual value =>
      (decide (expected = actual)) && (decide (expected.Fits value))
  | _fuel + 1, .strictFloat expected, .strictFloat actual _bits =>
      decide (expected = actual)
  | fuel + 1, .record fields, .record values =>
      validateFields (validateFuel fuel) fields values
  | _fuel + 1, .option _, .none => true
  | fuel + 1, .option element, .some value => validateFuel fuel element value
  | fuel + 1, .result ok _, .ok value => validateFuel fuel ok value
  | fuel + 1, .result _ error, .error value => validateFuel fuel error value
  | fuel + 1, .array element, .array values => validateElements (validateFuel fuel) element values
  | fuel + 1, .slice element, .slice values => validateElements (validateFuel fuel) element values
  | _, _, _ => false

/-- A typed value retains the raw logical value and its typing derivation. -/
abbrev Value (ty : Ty) := { raw : RawValue // HasType raw ty }

/-- Declarative validation is independent of any executable checker. -/
def validate (ty : Ty) (value : RawValue) : Prop := HasType value ty

theorem validate_sound {ty : Ty} {value : RawValue}
    (checked : validate ty value) : HasType value ty := checked

theorem validate_complete {ty : Ty} {value : RawValue}
    (typed : HasType value ty) : validate ty value := typed

theorem validateElements_sound (fuel : Nat) (element : Ty) (values : List RawValue)
    (checked : validateElements (validateFuel fuel) element values = true)
    (validatorSound : ∀ {ty value}, validateFuel fuel ty value = true → HasType value ty) :
    ∀ value ∈ values, HasType value element := by
  induction values with
  | nil => simp
  | cons head tail ih =>
    simp only [validateElements, Bool.and_eq_true] at checked
    intro value member
    rcases List.mem_cons.mp member with h | h
    · cases h
      exact validatorSound checked.1
    · exact ih checked.2 value h

theorem validateFields_sound (fuel : Nat) (fields : List Ty) (values : List RawValue)
    (checked : validateFields (validateFuel fuel) fields values = true)
    (validatorSound : ∀ {ty value}, validateFuel fuel ty value = true → HasType value ty) :
    fields.length = values.length ∧
      ∀ index (fieldBound : index < fields.length) (valueBound : index < values.length),
        HasType values[index] fields[index] := by
  induction fields generalizing values with
  | nil =>
    cases values <;> simp [validateFields] at checked ⊢
  | cons field fields ih =>
    cases values with
    | nil => simp [validateFields] at checked
    | cons value values =>
      simp only [validateFields, Bool.and_eq_true] at checked
      obtain ⟨len, typed⟩ := ih values checked.2
      constructor
      · simp [len]
      · intro index fieldBound valueBound
        cases index with
        | zero =>
          simpa using validatorSound checked.1
        | succ index =>
          have tailValueBound : index < values.length := by simp at valueBound; omega
          have tailFieldBound : index < fields.length := by simp at fieldBound; omega
          simpa using typed index tailFieldBound tailValueBound

theorem validateFuel_sound (fuel : Nat) (ty : Ty) (value : RawValue)
    (checked : validateFuel fuel ty value = true) : HasType value ty := by
  induction fuel generalizing ty value with
  | zero => simp [validateFuel] at checked
  | succ fuel ih =>
    cases ty with
    | bool =>
      cases value with
      | bool value => exact HasType.bool value
      | _ => simp [validateFuel] at checked
    | integer expected =>
      cases value with
      | integer actual n =>
        simp [validateFuel] at checked
        obtain ⟨same, fits⟩ := checked
        subst actual
        exact HasType.integer _ _ fits
      | _ => simp [validateFuel] at checked
    | strictFloat expected =>
      cases value with
      | strictFloat actual bits =>
        simp [validateFuel] at checked
        subst actual
        exact HasType.strictFloat _ _
      | _ => simp [validateFuel] at checked
    | record fields =>
      cases value with
      | record values =>
        simp [validateFuel] at checked
        have sound := validateFields_sound fuel fields values checked (by
          intro ty value valid
          exact ih ty value valid)
        exact HasType.record sound.1 sound.2
      | _ => simp [validateFuel] at checked
    | option element =>
      cases value with
      | none => exact HasType.none _
      | some value => exact HasType.some (ih _ _ (by simpa [validateFuel] using checked))
      | _ => simp [validateFuel] at checked
    | result ok error =>
      cases value with
      | ok value => exact HasType.ok (ih _ _ (by simpa [validateFuel] using checked))
      | error value => exact HasType.error (ih _ _ (by simpa [validateFuel] using checked))
      | _ => simp [validateFuel] at checked
    | array element =>
      cases value with
      | array values =>
        apply HasType.array
        exact validateElements_sound fuel element values (by simpa [validateFuel] using checked) (by
          intro ty value valid
          exact ih ty value valid)
      | _ => simp [validateFuel] at checked
    | slice element =>
      cases value with
      | slice values =>
        apply HasType.slice
        exact validateElements_sound fuel element values (by simpa [validateFuel] using checked) (by
          intro ty value valid
          exact ih ty value valid)
      | _ => simp [validateFuel] at checked

/-- Heterogeneous record projection by a checked field index. -/
def projectRecord? (fields : List Ty) (values : List RawValue) (index : Nat) : Option RawValue :=
  if fields.length = values.length then values[index]? else none

def projectArray? (values : List RawValue) (index : Nat) : Option RawValue := values[index]?
def projectSlice? (values : List RawValue) (index : Nat) : Option RawValue := values[index]?

theorem get?_some_lt {α : Type} (values : List α) (index : Nat) (value : α)
    (found : values[index]? = some value) : index < values.length := by
  induction values generalizing index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero => simp at found; exact Nat.zero_lt_succ _
    | succ index => simp at found; exact Nat.succ_lt_succ (ih index found)

theorem getElem_eq_of_get?_eq {α : Type} (values : List α) (index : Nat)
    (value : α) (bound : index < values.length)
    (found : values[index]? = some value) : values[index]'bound = value := by
  induction values generalizing index with
  | nil => simp at bound
  | cons head tail ih =>
    cases index with
    | zero => simpa using Option.some.inj found
    | succ index =>
      have tailBound : index < tail.length := by simp at bound; omega
      have tailFound : tail[index]? = some value := by simpa using found
      simpa using ih index tailBound tailFound

theorem projectRecord?_field_sound {fields : List Ty} {values : List RawValue} {index : Nat}
    {fieldValue : RawValue}
    (typed : HasType (.record values) (.record fields))
    (projected : projectRecord? fields values index = some fieldValue) :
    HasType fieldValue (fields[index]'(by cases typed with | record len _ =>
      have bound := get?_some_lt values index fieldValue (by simpa [projectRecord?, len] using projected)
      omega)) := by
  cases typed with
  | record lengths fieldTyping =>
    have valueBound := get?_some_lt values index fieldValue (by simpa [projectRecord?, lengths] using projected)
    have fieldBound : index < fields.length := by omega
    have rawEq := getElem_eq_of_get?_eq values index fieldValue valueBound
      (by simpa [projectRecord?, lengths] using projected)
    have result := fieldTyping index fieldBound valueBound
    simpa [rawEq] using result

theorem projectRecord?_sound {fields : List Ty} {values : List RawValue} {index : Nat}
    {fieldValue : RawValue}
    (typed : HasType (.record values) (.record fields))
    (projected : projectRecord? fields values index = some fieldValue) :
    index < fields.length ∧ index < values.length := by
  cases typed with
  | record lengths _ =>
    simp [projectRecord?, lengths] at projected
    have bound : index < values.length := get?_some_lt values index fieldValue projected
    exact ⟨by omega, bound⟩

theorem getElem_mem {α : Type} (values : List α) (index : Nat)
    (bound : index < values.length) : values[index]'bound ∈ values := by
  induction values generalizing index with
  | nil => simp at bound
  | cons head tail ih =>
    cases index with
    | zero => simp
    | succ index =>
      have tailBound : index < tail.length := by simp at bound; omega
      have tailMember := ih index tailBound
      exact List.mem_cons_of_mem head tailMember

theorem projectArray?_field_sound {element : Ty} {values : List RawValue}
    {index : Nat} {fieldValue : RawValue}
    (typed : HasType (.array values) (.array element))
    (projected : projectArray? values index = some fieldValue) : HasType fieldValue element := by
  cases typed with
  | array fieldsTyped =>
    have bound := get?_some_lt values index fieldValue projected
    have same := getElem_eq_of_get?_eq values index fieldValue bound projected
    have member : fieldValue ∈ values := by rw [← same]; exact getElem_mem values index bound
    exact fieldsTyped fieldValue member

theorem projectSlice?_field_sound {element : Ty} {values : List RawValue}
    {index : Nat} {fieldValue : RawValue}
    (typed : HasType (.slice values) (.slice element))
    (projected : projectSlice? values index = some fieldValue) : HasType fieldValue element := by
  cases typed with
  | slice fieldsTyped =>
    have bound := get?_some_lt values index fieldValue projected
    have same := getElem_eq_of_get?_eq values index fieldValue bound projected
    have member : fieldValue ∈ values := by rw [← same]; exact getElem_mem values index bound
    exact fieldsTyped fieldValue member

theorem projectArray?_out_of_bounds (values : List RawValue) (index : Nat)
    (bound : values.length ≤ index) : projectArray? values index = none := by
  simp [projectArray?, bound]

theorem projectSlice?_out_of_bounds (values : List RawValue) (index : Nat)
    (bound : values.length ≤ index) : projectSlice? values index = none := by
  simp [projectSlice?, bound]

/-! Small named fixtures exercise nested validation and projection. -/
def sampleType : Ty := .record [.integer (.unsigned .w8), .option .bool,
  .result .bool (.integer (.signed .w8)), .array .bool, .slice .bool]

def sampleValue : RawValue := .record [
  .integer (.unsigned .w8) 255,
  .some (.bool true),
  .error (.integer (.signed .w8) (-3)),
  .array [.bool false, .bool true],
  .slice [.bool true]]

theorem sampleValue_valid : validate sampleType sampleValue := by
  unfold validate sampleType sampleValue
  apply HasType.record
  · rfl
  · intro index fieldBound bound
    have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by simp at bound; omega
    rcases choices with h | h | h | h | h
    · subst index
      exact HasType.integer _ _ (by simp [IntegerType.Fits])
    · subst index
      exact HasType.some (HasType.bool true)
    · subst index
      exact HasType.error (HasType.integer _ _ (by simp [IntegerType.Fits]))
    · subst index
      apply HasType.array
      intro value member
      simp at member
      rcases member with h | h
      · cases h; exact HasType.bool false
      · cases h; exact HasType.bool true
    · subst index
      apply HasType.slice
      intro value member
      simp at member
      cases member
      exact HasType.bool true


theorem sampleProjection : projectRecord? [.bool, .integer (.unsigned .w8)]
    [.bool true, .integer (.unsigned .w8) 7] 1 = some (.integer (.unsigned .w8) 7) := rfl

theorem invalid_record_arity_rejected :
    ¬ validate (.record [.bool, .bool]) (.record [.bool true]) := by
  intro typed
  cases typed with
  | record length _ => simp at length

theorem invalid_array_element_rejected :
    ¬ validate (.array .bool) (.array [.bool true, .integer (.unsigned .w8) 1]) := by
  intro typed
  cases typed with
  | array fields =>
    have bad := fields (.integer (.unsigned .w8) 1) (by simp)
    cases bad

theorem invalid_integer_range_rejected :
    ¬ validate (.integer (.unsigned .w8)) (.integer (.unsigned .w8) 256) := by
  intro typed
  cases typed with
  | integer _ _ fits => simp [IntegerType.Fits] at fits

end Aethel.Laws.TypedValues

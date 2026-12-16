import Aethel.Laws.TypedValues

namespace Aethel.Laws.TypedValuesTests

open Aethel.Laws.TypedValues

example : validate sampleType sampleValue := sampleValue_valid
example : HasType (.some (.bool true)) (.option .bool) :=
  projectRecord?_field_sound (index := 1) (fieldValue := .some (.bool true))
    (validate_sound sampleValue_valid) (by rfl)

example : validateFuel 4 sampleType sampleValue = true := by decide
example : HasType sampleValue sampleType := validateFuel_sound 4 sampleType sampleValue (by decide)
example : validateFuel 1 (.integer (.unsigned .w8)) (.integer (.unsigned .w8) 256) = false := by decide
example : validateFuel 1 (.record [.bool, .bool]) (.record [.bool true]) = false := by decide
example : validateFuel 2 (.option .bool) (.some (.bool true)) = true := by decide

example : projectArray? [.bool true, .bool false] 0 = some (.bool true) := rfl
example : projectArray? [.bool true] 1 = none := rfl
example : HasType (.bool false) .bool :=
  projectArray?_field_sound (index := 0) (fieldValue := .bool false)
    (HasType.array (element := .bool) (values := [.bool false])
      (by
        intro value member
        have h : value = .bool false := by simp only [List.mem_singleton] at member; exact member
        rw [h]
        exact HasType.bool false)) (by rfl)
example : projectSlice? [.integer (.unsigned .w8) 12] 0 =
    some (.integer (.unsigned .w8) 12) := rfl
example : projectSlice? [.bool true] 2 = none := rfl
example : HasType (.integer (.unsigned .w8) 12) (.integer (.unsigned .w8)) :=
  projectSlice?_field_sound (index := 0) (fieldValue := .integer (.unsigned .w8) 12)
    (HasType.slice (element := .integer (.unsigned .w8))
      (values := [.integer (.unsigned .w8) 12])
      (by
        intro value member
        have h : value = .integer (.unsigned .w8) 12 := by simp only [List.mem_singleton] at member; exact member
        rw [h]
        exact HasType.integer _ _ (by simp [IntegerType.Fits])))
    (by rfl)


example :
    validate .bool (.bool true) := HasType.bool true

example : ¬ validate (.record [.bool, .bool]) (.record [.bool true]) :=
  invalid_record_arity_rejected

example : ¬ validate (.array .bool)
    (.array [.bool true, .integer (.unsigned .w8) 1]) := invalid_array_element_rejected

example : ¬ validate (.integer (.unsigned .w8))
    (.integer (.unsigned .w8) 256) := invalid_integer_range_rejected

end Aethel.Laws.TypedValuesTests

import Aethel.Laws.TypedValuesABI

namespace Aethel.Laws.TypedValuesABITests

open Aethel.Laws.TypedValues
open Aethel.Laws.TypedValuesABI

private def u128 : IntegerType := .unsigned .w128
private def i256 : IntegerType := .signed .w256
private def wideUnsigned : Int := (2 : Int) ^ 100 + 12345
private def wideSigned : Int := -((2 : Int) ^ 200) + 77

example : decodeLE (encodeLE 16 (2 ^ 100 + 12345)) = 2 ^ 100 + 12345 := by
  apply decodeLE_encodeLE
  decide

example : decodeInteger u128 (encodeLE 16 (unsignedResidue u128 wideUnsigned)) =
    some wideUnsigned := by
  decide

example : (encodeInteger u128 wideUnsigned).bind (decodeInteger u128) =
    some wideUnsigned := by
  decide

theorem u128_encoding_round_trip :
    (encodeInteger u128 wideUnsigned).bind (decodeInteger u128) =
      some wideUnsigned := by
  decide

example : decodeInteger i256 (encodeLE 32 (unsignedResidue i256 wideSigned)) =
    some wideSigned := by
  decide

example : (encodeInteger i256 wideSigned).bind (decodeInteger i256) =
    some wideSigned := by
  decide

theorem i256_encoding_round_trip :
    (encodeInteger i256 wideSigned).bind (decodeInteger i256) =
      some wideSigned := by
  decide

example : decodeInteger (.unsigned .w7) [128] = none := by decide
example : decodeInteger (.unsigned .w7) [127] = some 127 := by decide
example : decodeInteger (.signed .w7) [127] = some (-1) := by decide

def nestedType : Ty := .record [
  .integer (.unsigned .w7),
  .option (.record [.integer (.signed .w256), .bool])]

def nestedValue : RawValue := .record [
  .integer (.unsigned .w7) 99,
  .some (.record [.integer (.signed .w256) wideSigned, .bool true])]

example : decode nestedType (encodeValue nestedType nestedValue |>.getD []) =
    some nestedValue := by
  rfl

theorem nested_round_trip :
    decode nestedType (encodeValue nestedType nestedValue |>.getD []) =
      some nestedValue := by
  rfl

example : decode (.record [.integer (.unsigned .w7), .bool]) [42, 1] =
    some (.record [.integer (.unsigned .w7) 42, .bool true]) := by
  rfl

example : decode (.record [.integer (.unsigned .w7), .bool]) [42, 1, 0] = none := by
  decide

theorem u7_high_padding_rejected : decodeInteger (.unsigned .w7) [128] = none := by
  apply decodeInteger_rejects_padding
  · rfl
  · rfl
  · decide

end Aethel.Laws.TypedValuesABITests

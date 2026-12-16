import Aethel.Laws.TypedValues

/-! A byte-oriented codec for booleans, integers, records, options, and results
from `TypedValues`. Integer payloads are little endian and occupy
`ceil(bits/8)` bytes. Bits above the logical width in the final byte are
required to be zero. Records and tagged aggregates are recursively
concatenated. Strict floats, arrays, and slices are outside this codec. -/
namespace Aethel.Laws.TypedValuesABI

open Aethel.Laws.TypedValues

abbrev Bytes := List Nat

def byte (n : Nat) : Bool := n < 256

def encodeLE : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, value => value % 256 :: encodeLE n (value / 256)

def decodeLE : Bytes → Nat
  | [] => 0
  | b :: rest => b + 256 * decodeLE rest

def encodedByteCount (kind : IntegerType) : Nat := (kind.bits + 7) / 8

def unsignedResidue (kind : IntegerType) (value : Int) : Nat :=
  value.emod (2 ^ kind.bits) |>.toNat

def encodeInteger (kind : IntegerType) (value : Int) : Option Bytes :=
  if _h : kind.Fits value then
    some (encodeLE (encodedByteCount kind) (unsignedResidue kind value))
  else none

def signedValue (kind : IntegerType) (bits : Nat) : Int :=
  match kind with
  | .unsigned _ => bits
  | .signed width =>
      if 2 ^ (width.bits - 1) ≤ bits then bits - 2 ^ width.bits else bits

def decodeInteger (kind : IntegerType) (bytes : Bytes) : Option Int :=
  if bytes.length != encodedByteCount kind || !(bytes.all byte) then none
  else
    let bits := decodeLE bytes
    if bits < 2 ^ kind.bits then
      let value := signedValue kind bits
      if kind.Fits value then some value else none
    else none

mutual
def encodeValueFuel : Nat → Ty → RawValue → Option Bytes
  | 0, _, _ => none
  | fuel + 1, ty, value => match ty, value with
  | .bool, .bool b => some [if b then 1 else 0]
  | .integer expected, .integer actual n =>
      if expected = actual then encodeInteger expected n else none
  | .record fields, .record values => encodeFieldsFuel fuel fields values
  | .option _, .none => some [0]
  | .option element, .some inner => do
      let payload ← encodeValueFuel fuel element inner
      pure (1 :: payload)
  | .result ok _, .ok inner => do
      let payload ← encodeValueFuel fuel ok inner
      pure (0 :: payload)
  | .result _ error, .error inner => do
      let payload ← encodeValueFuel fuel error inner
      pure (1 :: payload)
  | _, _ => none

def encodeFieldsFuel : Nat → List Ty → List RawValue → Option Bytes
  | 0, _, _ => none
  | _fuel + 1, [], [] => some []
  | fuel + 1, field :: fields, value :: values => do
      let head ← encodeValueFuel fuel field value
      let tail ← encodeFieldsFuel fuel fields values
      pure (head ++ tail)
  | _fuel + 1, _, _ => none
end

def encodeValue (ty : Ty) (value : RawValue) : Option Bytes :=
  encodeValueFuel 1024 ty value

def encodeFields (fields : List Ty) (values : List RawValue) : Option Bytes :=
  encodeFieldsFuel 1024 fields values

mutual
def decodeValueFuel : Nat → Ty → Bytes → Option (RawValue × Bytes)
  | 0, _, _ => none
  | fuel + 1, ty, bytes => match ty, bytes with
  | .bool, b :: rest =>
      if b = 0 then some (.bool false, rest)
      else if b = 1 then some (.bool true, rest)
      else none
  | .integer kind, _ =>
      let count := encodedByteCount kind
      if bytes.length < count then none
      else do
        let value ← decodeInteger kind (bytes.take count)
        pure (.integer kind value, bytes.drop count)
  | .record fields, _ => do
      let (values, rest) ← decodeFieldsFuel fuel fields bytes
      pure (.record values, rest)
  | .option _, 0 :: rest => some (.none, rest)
  | .option element, 1 :: rest => do
      let (value, tail) ← decodeValueFuel fuel element rest
      pure (.some value, tail)
  | .result ok _, 0 :: rest => do
      let (value, tail) ← decodeValueFuel fuel ok rest
      pure (.ok value, tail)
  | .result _ error, 1 :: rest => do
      let (value, tail) ← decodeValueFuel fuel error rest
      pure (.error value, tail)
  | _, _ => none

def decodeFieldsFuel : Nat → List Ty → Bytes → Option (List RawValue × Bytes)
  | 0, _, _ => none
  | _fuel + 1, [], bytes => some ([], bytes)
  | fuel + 1, field :: fields, bytes => do
      let (head, rest) ← decodeValueFuel fuel field bytes
      let (tail, finalBytes) ← decodeFieldsFuel fuel fields rest
      pure (head :: tail, finalBytes)
end

def decodeValue (ty : Ty) (bytes : Bytes) : Option (RawValue × Bytes) :=
  decodeValueFuel 1024 ty bytes

def decodeFields (fields : List Ty) (bytes : Bytes) : Option (List RawValue × Bytes) :=
  decodeFieldsFuel 1024 fields bytes

def decode (ty : Ty) (bytes : Bytes) : Option RawValue :=
  match decodeValue ty bytes with
  | some (value, []) => some value
  | _ => none

theorem decodeInteger_rejects_padding (kind : IntegerType) (bytes : Bytes)
    (length : bytes.length = encodedByteCount kind)
    (allBytes : bytes.all byte = true)
    (paddingSet : 2 ^ kind.bits ≤ decodeLE bytes) :
    decodeInteger kind bytes = none := by
  simp [decodeInteger, length, allBytes, Nat.not_lt_of_ge paddingSet]

theorem decodeLE_encodeLE (count value : Nat) (bounded : value < 256 ^ count) :
    decodeLE (encodeLE count value) = value := by
  induction count generalizing value with
  | zero => simp [encodeLE, decodeLE] at bounded ⊢; omega
  | succ count ih =>
      simp only [encodeLE, decodeLE]
      have divBound : value / 256 < 256 ^ count := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
        simpa [Nat.pow_succ, Nat.mul_comm] using bounded
      rw [ih _ divBound]
      exact Nat.mod_add_div value 256


end Aethel.Laws.TypedValuesABI

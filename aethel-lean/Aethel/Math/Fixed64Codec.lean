import Std

namespace Aethel.Fixed64

/-- Wire order is always least significant byte first, regardless of slot layout. -/
structure Bytes where
  b0 : BitVec 8
  b1 : BitVec 8
  b2 : BitVec 8
  b3 : BitVec 8
  b4 : BitVec 8
  b5 : BitVec 8
  b6 : BitVec 8
  b7 : BitVec 8
  deriving DecidableEq, Repr

def encodeLE (x : BitVec 64) : Bytes :=
  ⟨x.extractLsb' 0 8, x.extractLsb' 8 8, x.extractLsb' 16 8, x.extractLsb' 24 8,
   x.extractLsb' 32 8, x.extractLsb' 40 8, x.extractLsb' 48 8, x.extractLsb' 56 8⟩

def decodeLE (b : Bytes) : BitVec 64 :=
  b.b7 ++ b.b6 ++ b.b5 ++ b.b4 ++ b.b3 ++ b.b2 ++ b.b1 ++ b.b0

theorem decode_encode (x : BitVec 64) : decodeLE (encodeLE x) = x := by
  simp [decodeLE, encodeLE]
  bv_decide

theorem encode_decode (b : Bytes) : encodeLE (decodeLE b) = b := by
  cases b
  simp [encodeLE, decodeLE]
  bv_decide

end Aethel.Fixed64

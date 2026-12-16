import Aethel.Entities.PoolByteCodecs

namespace Aethel.Tests.PoolByteCodecTests

open Aethel.Entities.Pool
open Aethel.Entities.Pool.Byte

theorem uint8_roundtrip (x : UInt8) :
    uint8Codec.decode (uint8Codec.encode x) = some x :=
  uint8Codec.decode_encode x

theorem uint32_roundtrip (x : UInt32) :
    uint32Codec.decode (uint32Codec.encode x) = some x :=
  uint32Codec.decode_encode x

theorem uint64_roundtrip (x : UInt64) :
    uint64Codec.decode (uint64Codec.encode x) = some x :=
  uint64Codec.decode_encode x

theorem slotWord_roundtrip (w : SlotWord) :
    slotWordCodec.decode (slotWordCodec.encode w) = some w :=
  slotWordCodec.decode_encode w

-- Zero, maximum legal values, and zero padding regressions
#guard uint8Codec.decode (uint8Codec.encode 0) == some 0
#guard uint8Codec.decode (uint8Codec.encode 255) == some 255
#guard uint8Codec.decode [] == none
#guard uint8Codec.decode [1, 2] == none

#guard uint32Codec.decode (uint32Codec.encode 0) == some 0
#guard uint32Codec.decode (uint32Codec.encode 0xffffffff) == some 0xffffffff
#guard uint32Codec.decode [1, 2, 3] == none
#guard uint32Codec.decode [1, 2, 3, 4, 5] == none

#guard uint64Codec.decode (uint64Codec.encode 0) == some 0
#guard uint64Codec.decode (uint64Codec.encode 0xffffffffffffffff) == some 0xffffffffffffffff
#guard uint64Codec.decode [1, 2, 3, 4, 5, 6, 7] == none

#guard
  let wZero : SlotWord := ⟨⟨0, by unfold slotLimit; decide⟩, ⟨0, by unfold generationLimit; decide⟩, false, false, false, ⟨0, by decide⟩⟩
  slotWordCodec.decode (slotWordCodec.encode wZero) == some wZero

#guard
  let wMax : SlotWord :=
    ⟨⟨slotLimit - 1, by unfold slotLimit; decide⟩,
     ⟨generationMax, by unfold generationMax generationLimit; decide⟩,
     true, true, true, ⟨0, by decide⟩⟩
  slotWordCodec.decode (slotWordCodec.encode wMax) == some wMax

#guard slotWordCodec.decode [0, 0, 0] == none

end Aethel.Tests.PoolByteCodecTests

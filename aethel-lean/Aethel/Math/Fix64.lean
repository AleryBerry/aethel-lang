import Aethel.Math.Fixed64Decimal
import Aethel.Math.Fixed64Codec

namespace Aethel

/-- Distinct Q32.32 scalar. Raw bit casts are explicit. -/
structure Fix64 where
  bits : BitVec 64
  deriving DecidableEq, BEq, Repr

namespace Fix64

def fromRaw (raw : Int64) : Fix64 := ⟨raw.toBitVec⟩
def toRaw (x : Fix64) : Int64 := Int64.ofBitVec x.bits

def encode (x : Fix64) := Fixed64.encodeLE x.bits
def decode (bytes : Fixed64.Bytes) : Fix64 := ⟨Fixed64.decodeLE bytes⟩

theorem roundtrip (x : Fix64) : decode x.encode = x := by
  simp [decode, encode, Fixed64.decode_encode]

abbrev Checked := Except Fixed64.Error Fix64
private def lift (v : Except Fixed64.Error (BitVec 64)) : Checked := v.map Fix64.mk

def fromInt (n : Int) := lift (Fixed64.fromInt n)
def fromRatio (n d : Int) := lift (Fixed64.fromRatio n d)
def parse (s : String) := lift (Fixed64.parseDecimal s)
instance : ToString Fix64 := ⟨fun x => Fixed64.formatDecimal x.bits⟩
instance : Ord Fix64 := ⟨fun x y => compare x.bits.toInt y.bits.toInt⟩

def add (x y : Fix64) := lift (Fixed64.add x.bits y.bits)
def sub (x y : Fix64) := lift (Fixed64.sub x.bits y.bits)
def mul (x y : Fix64) := lift (Fixed64.mul x.bits y.bits)
def div (x y : Fix64) := lift (Fixed64.div x.bits y.bits)
def neg (x : Fix64) := lift (Fixed64.neg x.bits)
def abs (x : Fix64) := lift (Fixed64.abs x.bits)
def addSat (x y : Fix64) : Fix64 := ⟨Fixed64.addSat x.bits y.bits⟩
def subSat (x y : Fix64) : Fix64 := ⟨Fixed64.subSat x.bits y.bits⟩
def mulSat (x y : Fix64) : Fix64 := ⟨Fixed64.mulSat x.bits y.bits⟩
def sqrt (x : Fix64) := lift (Fixed64.sqrt x.bits)
def floor (x : Fix64) := Fixed64.floor x.bits
def ceil (x : Fix64) := Fixed64.ceil x.bits
def trunc (x : Fix64) := Fixed64.trunc x.bits
def round (x : Fix64) := Fixed64.round x.bits

end Fix64
end Aethel

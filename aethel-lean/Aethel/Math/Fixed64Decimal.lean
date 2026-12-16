import Aethel.Math.Fixed64Conversions

namespace Aethel.Fixed64

/-- Exact decimal input with optional sign and nonempty digits on each side
of an optional decimal point. Quantize once, after applying the sign. -/
def decimalRatio (s : String) : Except Error (Int × Int) := do
  let negative := s.startsWith "-"
  let digits := if negative || s.startsWith "+" then (s.drop 1).toString else s
  let (whole, frac) ← match digits.splitOn "." with
    | [a] => pure (a, "")
    | [a, b] => if b.isEmpty then throw .invalidNumber else pure (a, b)
    | _ => throw .invalidNumber
  if whole.isEmpty then throw .invalidNumber
  let some n := (whole ++ frac).toNat? | throw .invalidNumber
  return (if negative then -Int.ofNat n else Int.ofNat n, 10 ^ frac.length)

def parseDecimal (s : String) : Except Error (BitVec 64) := do
  let (n,d) ← decimalRatio s
  fromRatio n d

/-- Every fraction k/2^32 has a terminating expansion k*5^32/10^32. -/
def formatDecimal (x : BitVec 64) : String :=
  let n := x.toInt.natAbs
  let sign := if x.toInt < 0 then "-" else ""
  let whole := sign ++ toString (n / 2^32)
  let frac := n % 2^32
  if frac == 0 then whole else
    let digits := (toString (10^32 + frac * 5^32)).drop 1
    whole ++ "." ++ (digits.dropEndWhile (· == '0')).toString

end Aethel.Fixed64

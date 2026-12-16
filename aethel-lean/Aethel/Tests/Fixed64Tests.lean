import Aethel.Math.Fix64

namespace Aethel.Fix64

private def equalsRaw (v : Checked) (n : Int) : Bool :=
  match v with
  | .ok x => x.bits.toInt == n
  | .error _ => false

private def failsWith (v : Checked) (e : Fixed64.Error) : Bool :=
  match v with
  | .ok _ => false
  | .error err => err == e

-- Small positive and negative half steps exercise both tie directions.
#guard equalsRaw (fromRatio 1 (2^33)) 0
#guard equalsRaw (fromRatio 3 (2^33)) 2
#guard equalsRaw (fromRatio 3 (-(2^33))) (-2)
#guard equalsRaw (parse "0.1") 429496730
#guard equalsRaw (parse "-2147483648") (-(2^63))
#guard failsWith (parse "2147483648") .overflow
#guard ["", "1.", "1.2.3", ".5", "1e2", "--1"].all fun s => failsWith (parse s) .invalidNumber
#guard equalsRaw (fromRatio 1 60) 71582788
#guard equalsRaw ((fromRaw 8589934592).mul (fromRaw 8589934592)) 17179869184
#guard failsWith ((fromRaw 1).div (fromRaw 0)) .divisionByZero
#guard failsWith (fromRaw Int64.minValue).neg .overflow
#guard failsWith (fromRaw Int64.minValue).abs .overflow
#guard failsWith (fromRaw (-1)).sqrt .domainError
#guard equalsRaw (fromRaw 8589934592).sqrt 6074001000
#guard (fromRaw (-6442450944)).floor == -2
#guard (fromRaw (-6442450944)).ceil == -1
#guard (fromRaw (-6442450944)).trunc == -1
#guard (fromRaw (-6442450944)).round == -2
#guard toString (fromRaw 1) == "0.00000000023283064365386962890625"
#guard [Int64.minValue, -1, 0, 1, Int64.maxValue].all fun raw =>
  equalsRaw (parse (toString (fromRaw raw))) raw.toInt

end Aethel.Fix64

namespace Aethel.Fix64

private def largest := fromRaw Int64.maxValue
private def smallest := fromRaw Int64.minValue
private def step := fromRaw 1

#guard failsWith (largest.add step) .overflow
#guard failsWith (smallest.sub step) .overflow
#guard largest.addSat step == largest
#guard smallest.subSat step == smallest
#guard largest.mulSat (fromRaw 8589934592) == largest
#guard compare smallest largest == .lt
#guard decide ((fromRaw 4294967296).encode = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩)

end Aethel.Fix64

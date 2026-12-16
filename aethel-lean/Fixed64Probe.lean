import Aethel.Math.Fixed64Conversions

open Aethel.Fixed64

private def probe (line : String) : Option String := do
  let [op, a, b] := line.trimAscii.toString.splitOn " " | none
  let x ← a.toInt?
  let y ← b.toInt?
  let a := BitVec.ofInt 64 x
  let b := BitVec.ofInt 64 y
  guard (a.toInt == x && b.toInt == y)
  let result ← match op with
    | "add" => some (add a b)
    | "sub" => some (sub a b)
    | "mul" => some (mul a b)
    | "div" => some (div a b)
    | "neg" => some (neg a)
    | "abs" => some (abs a)
    | "sqrt" => some (sqrt a)
    | _ => none
  return match result with
    | .ok v => toString v.toInt
    | .error .overflow => "overflow"
    | .error .divisionByZero => "divisionByZero"
    | .error .invalidNumber => "invalidNumber"
    | .error .domainError => "domainError"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some result := probe line | throw (IO.userError s!"invalid probe: {line}")
    IO.println result

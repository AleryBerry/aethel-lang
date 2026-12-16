import Aethel.Native.FixedRuntime
import Aethel.Source.SourceSyntax

namespace Aethel.FixedKernel

open Native.FixedRuntime

private def validName (s : String) : Bool :=
  s.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    s.toList.all (fun c => c.isAlphanum || c == '_') &&
    !["pub", "fn", "Fixed", "fix64", "let", "return", "true", "false"].contains s

/-- Two ABI arguments in declaration order. A checked failure is returned
to the caller, so neither operand requires a precondition. -/
def parse (source : String) : Except String Op := do
  let ["pub", "fn", name, "(", a, ":", "fix64", ",", b, ":", "fix64", ")",
      "->", "Result", "(", "fix64", ",", "MathError", ")", "{", "Fixed", ".",
      operation, "(", x, ",", y, ")", "}"] := SourceVerification.tokens source
    | throw "expected a public checked binary fix64 function"
  unless validName name && validName a && validName b && a != b && x == a && y == b do
    throw "expected distinct fix64 parameters used in declaration order"
  match operation with
  | "checked_add" => return .add
  | "checked_sub" => return .sub
  | _ => throw "expected Fixed.checked_add or Fixed.checked_sub"

structure Accepted (source : String) (file : ByteArray) where
  operation : Op
  parsed : parse source = .ok operation
  verified : check operation file.data.toList = true

def validate (source : String) (file : ByteArray) : Except String (Accepted source file) := do
  match parsed : parse source with
  | .error msg => throw msg
  | .ok op =>
    if h : check op file.data.toList = true then return ⟨op, parsed, h⟩
    else throw "kernel instructions disagree with checked fix64 function"

theorem Accepted.correspondence {source : String} {file : ByteArray}
    (a : Accepted source file) (x y : BitVec 64) :
    parse source = .ok a.operation ∧
    ∃ r, run file.data.toList x y = some r ∧
      observe r = eval a.operation x y ∧ (r.2 = 0 ∨ r.2 = 1) :=
  ⟨a.parsed, check_sound a.verified x y⟩

end Aethel.FixedKernel

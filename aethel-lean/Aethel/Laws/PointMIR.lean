import Aethel.Laws.PointSource
import Lean.Data.Json.Printer

namespace Aethel.PointPackage

open Lean LawAutoProver PointLaws

private def node (tag : String) (fields : List Json := []) : Json :=
  .arr (.str tag :: fields).toArray

private def expr : LawExpr → Json
  | .var id => node "local" [toJson id]
  | .const n => node "constant" [toJson n]
  | .add a b => node "add" [expr a, expr b]
  | .sub a b => node "subSat" [expr a, expr b]
  | .mulConst c e => node "mulConst" [toJson c, expr e]
  | .min a b => node "min" [expr a, expr b]
  | .max a b => node "max" [expr a, expr b]

private def prop : LawProp → Json
  | .tt => node "true"
  | .ff => node "false"
  | .eq a b => node "eq" [expr a, expr b]
  | .ne a b => node "ne" [expr a, expr b]
  | .le a b => node "le" [expr a, expr b]
  | .lt a b => node "lt" [expr a, expr b]
  | .not a => node "not" [prop a]
  | .and a b => node "and" [prop a, prop b]
  | .or a b => node "or" [prop a, prop b]
  | .imp a b => node "imp" [prop a, prop b]

private def parameter (p : Parameter) : Json :=
  node "parameter" [toJson p.name, toJson p.width.bits]

private def argument (a : Argument) : Json :=
  node "argument" [expr a.expression.symbolic]

private def flow : Flow → Json
  | .ret value => node "return" [expr value]
  | .bind id value next => node "bind" [toJson id, expr value, flow next]
  | .branch guard yes no => node "branch" [prop guard, flow yes, flow no]
  | .obligations goals next => node "bounds" [.arr (goals.map prop).toArray, flow next]
  | .assertion locals clauses next =>
    node "assert" [.arr (locals.map parameter).toArray, toJson clauses, flow next]
  | .application caller qualifier name args next =>
    node "apply" [toJson caller, toJson qualifier, toJson name, .arr (args.map argument).toArray, flow next]

/-- The standalone proof MIR format has a distinct tag and version. Retain the
    exact source snapshot, including imported declarations, for artifact identity. -/
def Admitted.mir {package : CheckedSnapshot} (admitted : Admitted package) : Json :=
  Json.mkObj [
    ("format", toJson "aethel-point-mir"),
    ("version", toJson (2 : Nat)),
    ("source", toJson package.snapshot),
    ("function", toJson admitted.function.name),
    ("parameters", .arr (admitted.function.parameters.map parameter).toArray),
    ("resultWidth", toJson admitted.function.result.bits),
    ("flow", flow admitted.function.flow)]

structure MatchedMIR (package : CheckedSnapshot) (candidate : String) where
  admitted : Admitted package
  parsed : Json
  parses : Json.parse candidate = .ok parsed
  exactMatch : parsed.compress = admitted.mir.compress

/-- Compare every field after parsing the candidate. Runtime lowering consumes
    the independently admitted flow only. -/
def checkMIR (package : CheckedSnapshot) (candidate : String) :
    Except String (MatchedMIR package candidate) := do
  let admitted ← admitProofSource package
  match parses : Json.parse candidate with
  | .error message => throw s!"invalid proof MIR: {message}"
  | .ok parsed =>
    if matched : parsed.compress = admitted.mir.compress then
      return ⟨admitted, parsed, parses, matched⟩
    else throw "proof MIR differs from the checked source and imported laws"

private def zigExpr : LawExpr → Except String String
  | .var id => .ok s!"local_{id}"
  | .const n => .ok s!"@as(u64, {n})"
  | .add a b => return s!"({← zigExpr a} + {← zigExpr b})"
  | .sub a b => return s!"({← zigExpr a} -| {← zigExpr b})"
  | _ => .error "unsupported scalar operation in proof MIR lowering"

private def zigCode : Code → Except String String
  | .ret value => return s!"    return @intCast({← zigExpr value});\n"
  | .bind id value next => return s!"    const local_{id}: u64 = {← zigExpr value};\n    _ = &local_{id};\n{← zigCode next}"
  | _ => .error "unsupported control flow in proof MIR lowering"

def MatchedMIR.lowerZig {package : CheckedSnapshot} {candidate : String}
    (matched : MatchedMIR package candidate) : Except String String := do
  let fn := matched.admitted.function
  unless fn.name == "main" && fn.parameters.isEmpty && fn.result == .u8 do
    throw "native proof source requires fn main() -> u8"
  let body ← zigCode fn.flow.erase
  return "const std = @import(\"std\");\nfn run() u8 {\n" ++ body ++
    "}\npub fn main() void {\n    const status = run();\n    if (status != 0) std.process.exit(status);\n}\n"

end Aethel.PointPackage

import Aethel.Laws.PointSource
import Aethel.Laws.PointPermutation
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
  | .cont => node "cont"
  | .unreachable locals => node "unreachable" [.arr (locals.map parameter).toArray]
  | .bind id value next => node "bind" [toJson id, expr value, flow next]
  | .callBind id callee args next => node "call" [toJson id, toJson callee, .arr (args.map expr).toArray, flow next]
  | .branch guard yes no => node "branch" [prop guard, flow yes, flow no]
  | .ifJoin guard yes no next => node "ifJoin" [prop guard, flow yes, flow no, flow next]
  | .whileLoop guard _ invariants measure body updates next =>
    node "while" [prop guard, .arr (invariants.map prop).toArray, expr measure, flow body,
      .arr (updates.map fun (id, e) => .arr #[toJson id, expr e]).toArray, flow next]
  | .forRange idx lo hi _ invariants body updates next =>
    node "for" [toJson idx, expr lo, expr hi, .arr (invariants.map prop).toArray, flow body,
      .arr (updates.map fun (id, e) => .arr #[toJson id, expr e]).toArray, flow next]
  | .obligations goals next => node "bounds" [.arr (goals.map prop).toArray, flow next]
  | .assertion locals clauses next =>
    node "assert" [.arr (locals.map parameter).toArray, toJson clauses, flow next]
  | .application caller qualifier name args next =>
    node "apply" [toJson caller, toJson qualifier, toJson name, .arr (args.map argument).toArray, flow next]

private def verifiedFnJson (f : VerifiedFn) : Json :=
  node "fn" [
    toJson f.name,
    .arr (f.params.map parameter).toArray,
    toJson f.resultWidth.bits,
    .arr (f.preconditions.map prop).toArray,
    .arr (f.postconditions.map prop).toArray,
    match f.measure with | some m => expr m | none => .null,
    flow f.flow]

/-- The standalone proof MIR format has a distinct tag and version. Retain the
    exact source snapshot, including imported declarations, for artifact identity. -/
def Admitted.mir {package : CheckedSnapshot} (admitted : Admitted package) : Json :=
  let base := [
    ("format", toJson "aethel-point-mir"),
    ("version", toJson (2 : Nat)),
    ("source", toJson package.snapshot),
    ("function", toJson admitted.function.name),
    ("parameters", .arr (admitted.function.parameters.map parameter).toArray),
    ("resultWidth", toJson admitted.function.result.bits),
    ("flow", flow admitted.function.flow)]
  if admitted.functions.isEmpty then Json.mkObj base
  else Json.mkObj (base ++ [("functions", .arr (admitted.functions.map verifiedFnJson).toArray)])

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
  | .min a b => return s!"@min({← zigExpr a}, {← zigExpr b})"
  | .max a b => return s!"@max({← zigExpr a}, {← zigExpr b})"
  | _ => .error "unsupported scalar operation in proof MIR lowering"

private def zigProp : LawProp → Except String String
  | .tt => .ok "true"
  | .ff => .ok "false"
  | .eq a b => return s!"({← zigExpr a} == {← zigExpr b})"
  | .ne a b => return s!"({← zigExpr a} != {← zigExpr b})"
  | .le a b => return s!"({← zigExpr a} <= {← zigExpr b})"
  | .lt a b => return s!"({← zigExpr a} < {← zigExpr b})"
  | .not p => return s!"(!({← zigProp p}))"
  | .and p q => return s!"(({← zigProp p}) and ({← zigProp q}))"
  | .or p q => return s!"(({← zigProp p}) or ({← zigProp q}))"
  | .imp _ _ => .error "implication is unsupported as a runtime branch condition"

private def collectBindIds : Code → List Nat
  | .ret _ | .cont | .unreachable => []
  | .bind id _ next | .callBind id _ _ next => id :: collectBindIds next
  | .branch _ yes no => collectBindIds yes ++ collectBindIds no
  | .ifJoin _ yes no next => collectBindIds yes ++ collectBindIds no ++ collectBindIds next
  | .whileLoop _ _ _ body updates next =>
    collectBindIds body ++ updates.map Prod.fst ++ collectBindIds next
  | .forRange idx _ _ _ body updates next =>
    idx :: collectBindIds body ++ updates.map Prod.fst ++ collectBindIds next
  | .applyLaw _ _ next | .assert _ next => collectBindIds next

private def zigCode (castU8 : Bool) (indent : String) : Code → Except String String
  | .ret value =>
    if castU8 then return s!"{indent}return @intCast({← zigExpr value});\n"
    else return s!"{indent}return {← zigExpr value};\n"
  | .cont => .ok ""
  | .unreachable => .ok s!"{indent}unreachable;\n"
  | .bind id value next =>
    return s!"{indent}local_{id} = {← zigExpr value};\n{← zigCode castU8 indent next}"
  | .callBind id callee args next => do
    let argStrs ← args.mapM zigExpr
    return s!"{indent}local_{id} = fn_{callee}({String.intercalate ", " argStrs});\n{← zigCode castU8 indent next}"
  | .branch guard yes no => do
    let g ← zigProp guard
    let y ← zigCode castU8 (indent ++ "    ") yes
    let n ← zigCode castU8 (indent ++ "    ") no
    return s!"{indent}if ({g}) \{\n{y}{indent}} else \{\n{n}{indent}}\n"
  | .ifJoin guard yes no next => do
    let g ← zigProp guard
    let y ← zigCode castU8 (indent ++ "    ") yes
    let n ← zigCode castU8 (indent ++ "    ") no
    let rest ← zigCode castU8 indent next
    return s!"{indent}if ({g}) \{\n{y}{indent}} else \{\n{n}{indent}}\n{rest}"
  | .whileLoop guard _ _ body updates next => do
    let g ← zigProp guard
    let b ← zigCode castU8 (indent ++ "    ") body
    let updInits ← updates.zipIdx.mapM fun ((_, e), i) =>
      return s!"{indent}    const __u{i}: u64 = {← zigExpr e};\n"
    let updAssigns := updates.zipIdx.map fun ((id, _), i) =>
      s!"{indent}    local_{id} = __u{i};\n"
    let updBlock := if updates.isEmpty then "" else
      s!"{indent}    \{\n{String.join updInits}{String.join updAssigns}{indent}    }\n"
    let rest ← zigCode castU8 indent next
    return s!"{indent}while ({g}) \{\n{b}{updBlock}{indent}}\n{rest}"
  | .forRange idx lo hi _ body updates next => do
    let loS ← zigExpr lo
    let hiS ← zigExpr hi
    let b ← zigCode castU8 (indent ++ "    ") body
    let updInits ← updates.zipIdx.mapM fun ((_, e), i) =>
      return s!"{indent}    const __u{i}: u64 = {← zigExpr e};\n"
    let updAssigns := updates.zipIdx.map fun ((id, _), i) =>
      s!"{indent}    local_{id} = __u{i};\n"
    let updBlock := if updates.isEmpty then "" else
      s!"{indent}    \{\n{String.join updInits}{String.join updAssigns}{indent}    }\n"
    let rest ← zigCode castU8 indent next
    return s!"{indent}\{\n{indent}    local_{idx} = {loS};\n{indent}    const __hi_{idx}: u64 = {hiS};\n{indent}    while (local_{idx} < __hi_{idx}) \{\n{b}{updBlock}{indent}        local_{idx} += 1;\n{indent}    }\n{indent}}\n{rest}"
  | _ => .error "unsupported control flow in proof MIR lowering"

private def collectExprVars : LawExpr → List Nat
  | .var id => [id]
  | .const _ => []
  | .add a b | .sub a b | .min a b | .max a b => collectExprVars a ++ collectExprVars b
  | .mulConst _ a => collectExprVars a

private def collectPropVars : LawProp → List Nat
  | .tt | .ff => []
  | .eq a b | .ne a b | .le a b | .lt a b => collectExprVars a ++ collectExprVars b
  | .not a => collectPropVars a
  | .and a b | .or a b | .imp a b => collectPropVars a ++ collectPropVars b

private def collectUsedIds : Code → List Nat
  | .ret v => collectExprVars v
  | .cont | .unreachable => []
  | .bind _ v next => collectExprVars v ++ collectUsedIds next
  | .callBind _ _ args next => (args.map collectExprVars).flatten ++ collectUsedIds next
  | .branch g yes no => collectPropVars g ++ collectUsedIds yes ++ collectUsedIds no
  | .ifJoin g yes no next => collectPropVars g ++ collectUsedIds yes ++ collectUsedIds no ++ collectUsedIds next
  | .whileLoop g _ _ body updates next =>
    collectPropVars g ++ collectUsedIds body ++ (updates.map fun p => p.1 :: collectExprVars p.2).flatten ++ collectUsedIds next
  | .forRange idx lo hi _ body updates next =>
    idx :: collectExprVars lo ++ collectExprVars hi ++ collectUsedIds body ++ (updates.map fun p => p.1 :: collectExprVars p.2).flatten ++ collectUsedIds next
  | .applyLaw _ _ next | .assert _ next => collectUsedIds next

private def lowerVerifiedFn (f : VerifiedFn) : Except String String := do
  let erased := f.flow.erase
  let used := collectUsedIds erased
  let paramDecls := (List.range f.params.length).map fun i => s!"local_{i}: u64"
  let paramIgnores := ((List.range f.params.length).filter (!used.contains ·)).map fun i => s!"    _ = local_{i};\n"
  let localDecls := ((collectBindIds erased).eraseDups.filter (· ≥ f.params.length)).map fun id =>
    s!"    var local_{id}: u64 = 0;\n    _ = &local_{id};\n"
  let body ← zigCode false "    " erased
  return s!"fn fn_{f.name}({String.intercalate ", " paramDecls}) u64 \{\n" ++
    String.join paramIgnores ++ String.join localDecls ++ body ++ "}\n"

def MatchedMIR.lowerZig {package : CheckedSnapshot} {candidate : String}
    (matched : MatchedMIR package candidate) : Except String String := do
  let fn := matched.admitted.function
  unless fn.name == "main" && fn.parameters.isEmpty && fn.result == .u8 do
    throw "native proof source requires fn main() -> u8"
  let fnDefs ← matched.admitted.functions.mapM lowerVerifiedFn
  let erased := fn.flow.erase
  let decls := (collectBindIds erased).eraseDups.map fun id =>
    s!"    var local_{id}: u64 = 0;\n    _ = &local_{id};\n"
  let body ← zigCode true "    " erased
  return "const std = @import(\"std\");\n" ++ String.join fnDefs ++ "fn run() u8 {\n" ++ String.join decls ++ body ++
    "}\npub fn main() void {\n    const status = run();\n    if (status != 0) std.process.exit(status);\n}\n"

/-! ## Unified Collection Proof MIR & Lowering -/

open Aethel.PointCollections

private def arrExprJson : ArrExpr → Json
  | .var id => node "local" [toJson id]
  | .const n => node "constant" [toJson n]
  | .arrLen a => node "arrLen" [toJson a]
  | .select (.var a) idx => node "select" [toJson a, arrExprJson idx]
  | .select _ idx => node "select" [toJson (0 : Nat), arrExprJson idx]
  | .add a b => node "add" [arrExprJson a, arrExprJson b]
  | .sub a b => node "sub" [arrExprJson a, arrExprJson b]
  | .mulConst c e => node "mulConst" [toJson c, arrExprJson e]
  | .min a b => node "min" [arrExprJson a, arrExprJson b]
  | .max a b => node "max" [arrExprJson a, arrExprJson b]

private def arrPropJson : ArrProp → Json
  | .tt => node "true"
  | .ff => node "false"
  | .eq a b => node "eq" [arrExprJson a, arrExprJson b]
  | .ne a b => node "ne" [arrExprJson a, arrExprJson b]
  | .le a b => node "le" [arrExprJson a, arrExprJson b]
  | .lt a b => node "lt" [arrExprJson a, arrExprJson b]
  | .not a => node "not" [arrPropJson a]
  | .and a b => node "and" [arrPropJson a, arrPropJson b]
  | .or a b => node "or" [arrPropJson a, arrPropJson b]
  | .imp a b => node "imp" [arrPropJson a, arrPropJson b]
  | .forallRange k lo hi body => node "forall" [toJson k, arrExprJson lo, arrExprJson hi, arrPropJson body]
  | .perm a b => node "perm" [toJson a, toJson b]

private def arrFlowJson : ArrFlow → Json
  | .ret v => node "return" [arrExprJson v]
  | .cont => node "cont"
  | .unreachable => node "unreachable"
  | .bind id v next => node "bind" [toJson id, arrExprJson v, arrFlowJson next]
  | .branch g y n => node "branch" [arrPropJson g, arrFlowJson y, arrFlowJson n]
  | .ifJoin g y n next => node "ifJoin" [arrPropJson g, arrFlowJson y, arrFlowJson n, arrFlowJson next]
  | .whileLoop g invs m b updates arrUpdates next =>
    node "while" [arrPropJson g, .arr (invs.map arrPropJson).toArray, arrExprJson m, arrFlowJson b,
      .arr (updates.map fun (id, e) => .arr #[toJson id, arrExprJson e]).toArray,
      .arr (arrUpdates.map fun (dst, src) => .arr #[toJson dst, toJson src]).toArray, arrFlowJson next]
  | .forRange idx lo hi invs b updates arrUpdates next =>
    node "for" [toJson idx, arrExprJson lo, arrExprJson hi, .arr (invs.map arrPropJson).toArray, arrFlowJson b,
      .arr (updates.map fun (id, e) => .arr #[toJson id, arrExprJson e]).toArray,
      .arr (arrUpdates.map fun (dst, src) => .arr #[toJson dst, toJson src]).toArray, arrFlowJson next]
  | .obligations goals next => node "bounds" [.arr (goals.map arrPropJson).toArray, arrFlowJson next]
  | .assert clauses next => node "assert" [.arr (clauses.map arrPropJson).toArray, arrFlowJson next]
  | .arrayInit id elems next => node "arrayInit" [toJson id, .arr (elems.map arrExprJson).toArray, arrFlowJson next]
  | .arrayRead dst arr idx next => node "arrayRead" [toJson dst, toJson arr, arrExprJson idx, arrFlowJson next]
  | .arrayWrite dst src idx val next => node "arrayWrite" [toJson dst, toJson src, arrExprJson idx, arrExprJson val, arrFlowJson next]
  | .arraySwap dst src i j next => node "arraySwap" [toJson dst, toJson src, arrExprJson i, arrExprJson j, arrFlowJson next]
  | .arrayCopy dst src next => node "arrayCopy" [toJson dst, toJson src, arrFlowJson next]
  | .call callee scalarArgs arrayArgs resultId outputs pres posts body next =>
    node "call" [toJson callee,
      .arr (scalarArgs.map fun (id, e) => .arr #[toJson id, arrExprJson e]).toArray,
      .arr (arrayArgs.map fun (id, src) => .arr #[toJson id, toJson src]).toArray,
      toJson resultId,
      .arr (outputs.map fun (dst, src) => .arr #[toJson dst, toJson src]).toArray,
      .arr (pres.map arrPropJson).toArray,
      .arr (posts.map arrPropJson).toArray,
      arrFlowJson body, arrFlowJson next]

private def arrParamJson (p : ArrParam) : Json :=
  node "parameter" [toJson p.name, toJson p.bits, toJson p.isArray, toJson p.isMut]

private def arrFnJson (f : ArrFn) : Json :=
  node "fn" [toJson f.name, .arr (f.params.map arrParamJson).toArray, toJson f.resultBits,
    .arr (f.preconditions.map arrPropJson).toArray,
    .arr (f.postconditions.map arrPropJson).toArray,
    arrFlowJson f.flow]

def collectionMir {package : CheckedSnapshot} (admitted : AdmittedCollection package) : Json :=
  Json.mkObj [
    ("format", toJson "aethel-point-mir"),
    ("version", toJson (2 : Nat)),
    ("kind", toJson "collection"),
    ("source", toJson package.snapshot),
    ("function", toJson admitted.function.name),
    ("parameters", .arr (admitted.function.params.map arrParamJson).toArray),
    ("resultWidth", toJson admitted.function.resultBits),
    ("flow", arrFlowJson admitted.function.flow),
    ("functions", .arr (admitted.functions.map arrFnJson).toArray)
  ]

private def zigArrExpr (pfx : String) : ArrExpr → Except String String
  | .var id => .ok s!"{pfx}local_{id}"
  | .const n => .ok s!"@as(u64, {n})"
  | .arrLen a => .ok s!"@as(u64, {pfx}local_arrlen_{a})"
  | .select (.var a) idx => return s!"{pfx}arr_{a}[{← zigArrExpr pfx idx}]"
  | .add a b => return s!"({← zigArrExpr pfx a} + {← zigArrExpr pfx b})"
  | .sub a b => return s!"({← zigArrExpr pfx a} -| {← zigArrExpr pfx b})"
  | .min a b => return s!"@min({← zigArrExpr pfx a}, {← zigArrExpr pfx b})"
  | .max a b => return s!"@max({← zigArrExpr pfx a}, {← zigArrExpr pfx b})"
  | .mulConst c e => return s!"(@as(u64, {c}) * {← zigArrExpr pfx e})"
  | _ => .error "unsupported array expression in proof MIR lowering"

private def zigArrProp (pfx : String) : ArrProp → Except String String
  | .tt => .ok "true"
  | .ff => .ok "false"
  | .eq a b => return s!"({← zigArrExpr pfx a} == {← zigArrExpr pfx b})"
  | .ne a b => return s!"({← zigArrExpr pfx a} != {← zigArrExpr pfx b})"
  | .le a b => return s!"({← zigArrExpr pfx a} <= {← zigArrExpr pfx b})"
  | .lt a b => return s!"({← zigArrExpr pfx a} < {← zigArrExpr pfx b})"
  | .not p => return s!"(!({← zigArrProp pfx p}))"
  | .and p q => return s!"(({← zigArrProp pfx p}) and ({← zigArrProp pfx q}))"
  | .or p q => return s!"(({← zigArrProp pfx p}) or ({← zigArrProp pfx q}))"
  | _ => .error "unsupported array proposition in runtime branch"

mutual
  private partial def collectArrTermLocalIds : ArrTerm → List Nat
    | .var _ => []
    | .store base idx value =>
        collectArrTermLocalIds base ++ collectArrExprLocalIds idx ++ collectArrExprLocalIds value
    | .swapTerm base i j =>
        collectArrTermLocalIds base ++ collectArrExprLocalIds i ++ collectArrExprLocalIds j

  private partial def collectArrExprLocalIds : ArrExpr → List Nat
    | .var id => [id]
    | .const _ | .arrLen _ => []
    | .select arr idx => collectArrTermLocalIds arr ++ collectArrExprLocalIds idx
    | .add a b | .sub a b | .min a b | .max a b =>
        collectArrExprLocalIds a ++ collectArrExprLocalIds b
    | .mulConst _ e => collectArrExprLocalIds e
end

private partial def collectArrPropLocalIds : ArrProp → List Nat
  | .tt | .ff | .perm _ _ => []
  | .eq a b | .ne a b | .le a b | .lt a b =>
      collectArrExprLocalIds a ++ collectArrExprLocalIds b
  | .not p => collectArrPropLocalIds p
  | .and p q | .or p q | .imp p q =>
      collectArrPropLocalIds p ++ collectArrPropLocalIds q
  | .forallRange _ lo hi body =>
      collectArrExprLocalIds lo ++ collectArrExprLocalIds hi ++ collectArrPropLocalIds body

private partial def collectArrLocalIds : ArrFlow → List Nat
  | .ret value => collectArrExprLocalIds value
  | .cont | .unreachable => []
  | .bind id value next => id :: collectArrExprLocalIds value ++ collectArrLocalIds next
  | .branch guard yes no =>
      collectArrPropLocalIds guard ++ collectArrLocalIds yes ++ collectArrLocalIds no
  | .ifJoin guard yes no next =>
      collectArrPropLocalIds guard ++ collectArrLocalIds yes ++ collectArrLocalIds no ++ collectArrLocalIds next
  | .whileLoop guard invariants measure body updates _ next =>
      collectArrPropLocalIds guard ++ (invariants.map collectArrPropLocalIds).flatten ++
        collectArrExprLocalIds measure ++ (updates.map fun (id, value) => id :: collectArrExprLocalIds value).flatten ++
        collectArrLocalIds body ++ collectArrLocalIds next
  | .forRange idx lo hi invariants body updates _ next =>
      idx :: collectArrExprLocalIds lo ++ collectArrExprLocalIds hi ++
        (invariants.map collectArrPropLocalIds).flatten ++
        (updates.map fun (id, value) => id :: collectArrExprLocalIds value).flatten ++
        collectArrLocalIds body ++ collectArrLocalIds next
  | .obligations goals next | .assert goals next =>
      (goals.map collectArrPropLocalIds).flatten ++ collectArrLocalIds next
  | .arrayInit _ elems next =>
      (elems.map collectArrExprLocalIds).flatten ++ collectArrLocalIds next
  | .arrayRead dst _ idx next =>
      dst :: collectArrExprLocalIds idx ++ collectArrLocalIds next
  | .arrayWrite _ _ idx value next =>
      collectArrExprLocalIds idx ++ collectArrExprLocalIds value ++ collectArrLocalIds next
  | .arraySwap _ _ i j next =>
      collectArrExprLocalIds i ++ collectArrExprLocalIds j ++ collectArrLocalIds next
  | .arrayCopy _ _ next => collectArrLocalIds next
  | .call _ scalarArgs _ resultId _ pres posts body next =>
      resultId :: (scalarArgs.map fun (_, value) => collectArrExprLocalIds value).flatten ++
        (pres.map collectArrPropLocalIds).flatten ++ (posts.map collectArrPropLocalIds).flatten ++
        collectArrLocalIds body ++ collectArrLocalIds next

mutual
  private partial def collectArrTermIds : ArrTerm → List Nat
    | .var arr => [arr]
    | .store base idx value => collectArrTermIds base ++ collectArrExprIds idx ++ collectArrExprIds value
    | .swapTerm base i j => collectArrTermIds base ++ collectArrExprIds i ++ collectArrExprIds j

  private partial def collectArrExprIds : ArrExpr → List Nat
    | .var _ | .const _ => []
    | .arrLen arr => [arr]
    | .select arr idx => collectArrTermIds arr ++ collectArrExprIds idx
    | .add a b | .sub a b | .min a b | .max a b => collectArrExprIds a ++ collectArrExprIds b
    | .mulConst _ e => collectArrExprIds e
end

private partial def collectArrPropIds : ArrProp → List Nat
  | .tt | .ff => []
  | .eq a b | .ne a b | .le a b | .lt a b => collectArrExprIds a ++ collectArrExprIds b
  | .not p => collectArrPropIds p
  | .and p q | .or p q | .imp p q => collectArrPropIds p ++ collectArrPropIds q
  | .forallRange _ lo hi body => collectArrExprIds lo ++ collectArrExprIds hi ++ collectArrPropIds body
  | .perm left right => [left, right]

private partial def collectArrIds : ArrFlow → List Nat
  | .ret value => collectArrExprIds value
  | .cont | .unreachable => []
  | .bind _ value next => collectArrExprIds value ++ collectArrIds next
  | .branch guard yes no => collectArrPropIds guard ++ collectArrIds yes ++ collectArrIds no
  | .ifJoin guard yes no next => collectArrPropIds guard ++ collectArrIds yes ++ collectArrIds no ++ collectArrIds next
  | .whileLoop guard invariants measure body updates arrUpdates next =>
      collectArrPropIds guard ++ (invariants.map collectArrPropIds).flatten ++ collectArrExprIds measure ++
        (updates.map fun (_, value) => collectArrExprIds value).flatten ++
        (arrUpdates.map fun (dst, src) => [dst, src]).flatten ++ collectArrIds body ++ collectArrIds next
  | .forRange _ lo hi invariants body updates arrUpdates next =>
      collectArrExprIds lo ++ collectArrExprIds hi ++ (invariants.map collectArrPropIds).flatten ++
        (updates.map fun (_, value) => collectArrExprIds value).flatten ++
        (arrUpdates.map fun (dst, src) => [dst, src]).flatten ++ collectArrIds body ++ collectArrIds next
  | .obligations goals next | .assert goals next =>
      (goals.map collectArrPropIds).flatten ++ collectArrIds next
  | .arrayInit id elems next =>
      id :: (elems.map collectArrExprIds).flatten ++ collectArrIds next
  | .arrayRead _ arr idx next => arr :: collectArrExprIds idx ++ collectArrIds next
  | .arrayWrite dst src idx value next =>
      dst :: src :: collectArrExprIds idx ++ collectArrExprIds value ++ collectArrIds next
  | .arraySwap dst src i j next =>
      dst :: src :: collectArrExprIds i ++ collectArrExprIds j ++ collectArrIds next
  | .arrayCopy dst src next => dst :: src :: collectArrIds next
  | .call _ scalarArgs arrayArgs _ outputs pres posts body next =>
      (arrayArgs.map fun (formal, actual) => [formal, actual]).flatten ++
        (outputs.map fun (dst, src) => [dst, src]).flatten ++
        (scalarArgs.map fun (_, value) => collectArrExprIds value).flatten ++
        (pres.map collectArrPropIds).flatten ++ (posts.map collectArrPropIds).flatten ++
        collectArrIds body ++ collectArrIds next

private partial def maxArrInitLength : ArrFlow → Nat
  | .ret _ | .cont | .unreachable => 0
  | .bind _ _ next | .obligations _ next | .assert _ next => maxArrInitLength next
  | .branch _ yes no => max (maxArrInitLength yes) (maxArrInitLength no)
  | .ifJoin _ yes no next => max (maxArrInitLength yes) (max (maxArrInitLength no) (maxArrInitLength next))
  | .whileLoop _ _ _ body _ _ next => max (maxArrInitLength body) (maxArrInitLength next)
  | .forRange _ _ _ _ body _ _ next => max (maxArrInitLength body) (maxArrInitLength next)
  | .call _ _ _ _ _ _ _ body next => max (maxArrInitLength body) (maxArrInitLength next)
  | .arrayInit _ elems next => max elems.length (maxArrInitLength next)
  | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next => maxArrInitLength next

private partial def zigArrCode (capacity : Nat) (castU8 : Bool) (pfx indent : String) (returnLabel : Option String) :
    ArrFlow → Except String String
  | .ret v =>
    match returnLabel with
    | some label => return s!"{indent}break :{label} {← zigArrExpr pfx v};\n"
    | none =>
      if castU8 then return s!"{indent}return @intCast({← zigArrExpr pfx v});\n"
      else return s!"{indent}return {← zigArrExpr pfx v};\n"
  | .cont => .ok ""
  | .unreachable => .ok s!"{indent}unreachable;\n"
  | .bind id v next =>
    return s!"{indent}{pfx}local_{id} = {← zigArrExpr pfx v};\n{← zigArrCode capacity castU8 pfx indent returnLabel next}"
  | .branch g yes no => do
    return s!"{indent}if ({← zigArrProp pfx g}) \{\n{← zigArrCode capacity castU8 pfx (indent ++ "    ") returnLabel yes}{indent}} else \{\n{← zigArrCode capacity castU8 pfx (indent ++ "    ") returnLabel no}{indent}}\n"
  | .ifJoin g yes no next => do
    return s!"{indent}if ({← zigArrProp pfx g}) \{\n{← zigArrCode capacity castU8 pfx (indent ++ "    ") returnLabel yes}{indent}} else \{\n{← zigArrCode capacity castU8 pfx (indent ++ "    ") returnLabel no}{indent}}\n{← zigArrCode capacity castU8 pfx indent returnLabel next}"
  | .obligations _ next | .assert _ next => zigArrCode capacity castU8 pfx indent returnLabel next
  | .arrayInit id elems next => do
    let es ← elems.mapM (zigArrExpr pfx)
    let stores := String.join (es.zipIdx.map fun (e, i) => s!"{indent}{pfx}arr_{id}[{i}] = {e};\n")
    return s!"{indent}{stores}{indent}{pfx}local_arrlen_{id} = {elems.length};\n{← zigArrCode capacity castU8 pfx indent returnLabel next}"
  | .arrayRead dst arr idx next => do
    return s!"{indent}{pfx}local_{dst} = {pfx}arr_{arr}[{← zigArrExpr pfx idx}];\n{← zigArrCode capacity castU8 pfx indent returnLabel next}"
  | .arrayWrite dst src idx val next => do
    return s!"{indent}{pfx}arr_{dst} = {pfx}arr_{src};\n{indent}{pfx}local_arrlen_{dst} = {pfx}local_arrlen_{src};\n{indent}{pfx}arr_{dst}[{← zigArrExpr pfx idx}] = {← zigArrExpr pfx val};\n{← zigArrCode capacity castU8 pfx indent returnLabel next}"
  | .arraySwap dst src i j next => do
    return s!"{indent}{pfx}arr_{dst} = {pfx}arr_{src};\n{indent}{pfx}local_arrlen_{dst} = {pfx}local_arrlen_{src};\n{indent}\{\n{indent}    const {pfx}__sw_i_{dst} = {← zigArrExpr pfx i};\n{indent}    const {pfx}__sw_j_{dst} = {← zigArrExpr pfx j};\n{indent}    const {pfx}__sw_t_{dst} = {pfx}arr_{dst}[{pfx}__sw_i_{dst}];\n{indent}    {pfx}arr_{dst}[{pfx}__sw_i_{dst}] = {pfx}arr_{dst}[{pfx}__sw_j_{dst}];\n{indent}    {pfx}arr_{dst}[{pfx}__sw_j_{dst}] = {pfx}__sw_t_{dst};\n{indent}}\n{← zigArrCode capacity castU8 pfx indent returnLabel next}"
  | .arrayCopy dst src next => do
    return s!"{indent}{pfx}arr_{dst} = {pfx}arr_{src};\n{indent}{pfx}local_arrlen_{dst} = {pfx}local_arrlen_{src};\n{← zigArrCode capacity castU8 pfx indent returnLabel next}"
  | .whileLoop guard _ _ body updates arrUpdates next => do
    let guardCode ← zigArrProp pfx guard
    let bodyCode ← zigArrCode capacity castU8 pfx (indent ++ "    ") returnLabel body
    let scalarTemps ← updates.mapM fun (id, value) => do
      return s!"{indent}    const {pfx}__loop_tmp_{id} = {← zigArrExpr pfx value};\n"
    let scalarAssignments := String.join (updates.map fun (id, _) =>
      s!"{indent}    {pfx}local_{id} = {pfx}__loop_tmp_{id};\n")
    let arrayTemps := String.join (arrUpdates.map fun (dst, src) =>
      s!"{indent}    const {pfx}__loop_arr_{dst} = {pfx}arr_{src};\n{indent}    const {pfx}__loop_len_{dst} = {pfx}local_arrlen_{src};\n")
    let arrayAssignments := String.join (arrUpdates.map fun (dst, _) =>
      s!"{indent}    {pfx}arr_{dst} = {pfx}__loop_arr_{dst};\n{indent}    {pfx}local_arrlen_{dst} = {pfx}__loop_len_{dst};\n")
    return s!"{indent}while ({guardCode}) \{\n{bodyCode}{String.join scalarTemps}{arrayTemps}{scalarAssignments}{arrayAssignments}{indent}}\n{← zigArrCode capacity castU8 pfx indent returnLabel next}"
  | .forRange idx lo hi _ body updates arrUpdates next => do
    let loCode ← zigArrExpr pfx lo
    let hiCode ← zigArrExpr pfx hi
    let bodyCode ← zigArrCode capacity castU8 pfx (indent ++ "    ") returnLabel body
    let scalarTemps ← updates.mapM fun (id, value) => do
      return s!"{indent}    const {pfx}__loop_tmp_{id} = {← zigArrExpr pfx value};\n"
    let scalarAssignments := String.join (updates.map fun (id, _) =>
      s!"{indent}    {pfx}local_{id} = {pfx}__loop_tmp_{id};\n")
    let arrayTemps := String.join (arrUpdates.map fun (dst, src) =>
      s!"{indent}    const {pfx}__loop_arr_{dst} = {pfx}arr_{src};\n{indent}    const {pfx}__loop_len_{dst} = {pfx}local_arrlen_{src};\n")
    let arrayAssignments := String.join (arrUpdates.map fun (dst, _) =>
      s!"{indent}    {pfx}arr_{dst} = {pfx}__loop_arr_{dst};\n{indent}    {pfx}local_arrlen_{dst} = {pfx}__loop_len_{dst};\n")
    return s!"{indent}{pfx}local_{idx} = {loCode};\n{indent}const {pfx}__hi_{idx} = {hiCode};\n{indent}while ({pfx}local_{idx} < {pfx}__hi_{idx}) \{\n{bodyCode}{String.join scalarTemps}{arrayTemps}{scalarAssignments}{arrayAssignments}{indent}    {pfx}local_{idx} = {pfx}local_{idx} + 1;\n{indent}}\n{← zigArrCode capacity castU8 pfx indent returnLabel next}"
  | .call callee scalarArgs arrayArgs resultId outputs _ _ body next => do
    let scopeName := s!"{pfx}call_{callee}_{resultId}"
    let bodyPrefix := s!"{scopeName}_"
    let scalarInputs ← scalarArgs.mapM fun (formal, value) => do
      return s!"{indent}const {scopeName}_arg_{formal}: u64 = {← zigArrExpr pfx value};\n"
    let arrayInputs := String.join (arrayArgs.map fun (formal, actual) =>
      s!"{indent}const {scopeName}_array_{formal}: [{capacity}]u64 = {pfx}arr_{actual};\n{indent}const {scopeName}_len_{formal}: usize = {pfx}local_arrlen_{actual};\n")
    let usedLocals := collectArrLocalIds body ++ scalarArgs.map Prod.fst
    let callLocals := usedLocals.eraseDups
    let scalarDecls := String.join (callLocals.map fun id =>
      s!"{indent}    var {bodyPrefix}local_{id}: u64 = 0;\n{indent}    _ = &{bodyPrefix}local_{id};\n")
    let usedArrays := collectArrIds body ++ arrayArgs.map Prod.fst ++ outputs.map Prod.snd
    let callArrays := usedArrays.eraseDups
    let arrayDecls := String.join (callArrays.map fun id =>
      s!"{indent}    var {bodyPrefix}arr_{id}: [{capacity}]u64 = undefined;\n{indent}    _ = &{bodyPrefix}arr_{id};\n{indent}    var {bodyPrefix}local_arrlen_{id}: usize = 0;\n{indent}    _ = &{bodyPrefix}local_arrlen_{id};\n")
    let inputBinds := String.join (scalarArgs.map fun (formal, _) =>
      s!"{indent}    {bodyPrefix}local_{formal} = {scopeName}_arg_{formal};\n") ++
      String.join (arrayArgs.map fun (formal, _) =>
        s!"{indent}    {bodyPrefix}arr_{formal} = {scopeName}_array_{formal};\n{indent}    {bodyPrefix}local_arrlen_{formal} = {scopeName}_len_{formal};\n")
    let bodyCode ← zigArrCode capacity castU8 bodyPrefix (indent ++ "    ") (some scopeName) body
    let resultTemp := s!"{scopeName}_result"
    let resultDecl := s!"{indent}const {resultTemp}: u64 = {scopeName}: \{\n"
    let copyBack := s!"{indent}{pfx}local_{resultId} = {resultTemp};\n" ++
      String.join (outputs.map fun (dst, src) =>
        s!"{indent}{pfx}arr_{dst} = {bodyPrefix}arr_{src};\n{indent}{pfx}local_arrlen_{dst} = {bodyPrefix}local_arrlen_{src};\n")
    let callCode := String.join scalarInputs ++ arrayInputs ++ scalarDecls ++ arrayDecls ++ inputBinds ++
      resultDecl ++ bodyCode ++ indent ++ "};\n" ++ copyBack
    return callCode ++ (← zigArrCode capacity castU8 pfx indent returnLabel next)

def isCollectionSource (package : CheckedSnapshot) : Bool :=
  let entrySrc := match package.snapshot.modules.find? (·.key == package.snapshot.entry) with
    | some m => m.source
    | none => ""
  let toks := CollSource.tokenize entrySrc
  toks.any fun t => match t with
    | .sym "[" | .ident "swap" | .ident "perm" | .ident "forall" => true
    | _ => false

def admitAnyProofSource (package : CheckedSnapshot) : Except String String := do
  if isCollectionSource package then
    let admitted ← admitCollectionProofSource package
    return admitted.function.name
  else
    let admitted ← admitProofSource package
    return admitted.function.name

def emitAnyProofMIR (package : CheckedSnapshot) : Except String String := do
  if isCollectionSource package then
    let admitted ← admitCollectionProofSource package
    return (collectionMir admitted).compress
  else
    let admitted ← admitProofSource package
    return admitted.mir.compress

def checkAndLowerAnyProofMIR (package : CheckedSnapshot) (candidate : String) : Except String String := do
  if isCollectionSource package then
    let admitted ← admitCollectionProofSource package
    match Json.parse candidate with
    | .error msg => throw s!"invalid proof MIR: {msg}"
    | .ok parsed =>
      if parsed.compress == (collectionMir admitted).compress then
        let fn := admitted.function
        unless fn.name == "main" && fn.params.isEmpty && fn.resultBits == 8 do
          throw "native collection proof source requires fn main() -> u8"
        let capacity := max 1 (maxArrInitLength fn.flow.erase)
        let body ← zigArrCode capacity true "" "    " none fn.flow.erase
        let locals := (collectArrLocalIds fn.flow.erase).eraseDups
        let declarations := String.join (locals.map fun id =>
          s!"    var local_{id}: u64 = 0;\n    _ = &local_{id};\n")
        let arrays := (collectArrIds fn.flow.erase).eraseDups
        let arrayDeclarations := String.join (arrays.map fun id =>
          s!"    var arr_{id}: [{capacity}]u64 = undefined;\n    _ = &arr_{id};\n    var local_arrlen_{id}: usize = 0;\n    _ = &local_arrlen_{id};\n")
        return "const std = @import(\"std\");\nfn run() u8 {\n" ++ declarations ++ arrayDeclarations ++ body ++
          "}\npub fn main() void {\n    const status = run();\n    if (status != 0) std.process.exit(status);\n}\n"
      else throw "proof MIR differs from the checked collection source"
  else
    let matched ← checkMIR package candidate
    matched.lowerZig

end Aethel.PointPackage

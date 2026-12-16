import Aethel.Laws.PointSource
import Aethel.Laws.PointPermutation
import Aethel.Laws.ZigLite
import Aethel.Laws.LawOptimize
import Aethel.Layout.CollectionBytes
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
  | .mul a b => node "mul" [expr a, expr b]
  | .div a b => node "div" [expr a, expr b]
  | .mod a b => node "mod" [expr a, expr b]
  | .bitAnd a b => node "bitAnd" [expr a, expr b]
  | .bitOr a b => node "bitOr" [expr a, expr b]
  | .bitXor a b => node "bitXor" [expr a, expr b]
  | .shiftLeft a b => node "shiftLeft" [expr a, expr b]
  | .shiftRight a b => node "shiftRight" [expr a, expr b]
  | .wrap bits e => node "wrap" [toJson bits, expr e]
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

private def floatOpTag : Aethel.StrictFloat.BinOp → String
  | .add => "fadd"
  | .sub => "fsub"
  | .mul => "fmul"
  | .div => "fdiv"

private def flow : Flow → Json
  | .ret value => node "return" [expr value]
  | .cont => node "cont"
  | .unreachable locals => node "unreachable" [.arr (locals.map parameter).toArray]
  | .bind id value next => node "bind" [toJson id, expr value, flow next]
  | .castWidth id src dst value next =>
    node "castWidth" [toJson id, toJson src.bits, toJson src.isFloat,
      toJson dst.bits, toJson dst.isFloat, expr value, flow next]
  | .floatBin id kind op lhs rhs next =>
    let bits := kind.format.numBits
    node (floatOpTag op) [toJson id, toJson bits,
      node "floatBits" [toJson bits, expr lhs],
      node "floatBits" [toJson bits, expr rhs], flow next]
  | .callBind id callee args next => node "call" [toJson id, toJson callee, .arr (args.map expr).toArray, flow next]
  | .branch guard yes no => node "branch" [prop guard, flow yes, flow no]
  | .ifJoin guard yes no next => node "ifJoin" [prop guard, flow yes, flow no, flow next]
  | .whileLoop guard _ invariants measure body updates next =>
    node "while" [prop guard, .arr (invariants.map prop).toArray, expr measure, flow body,
      .arr (updates.map fun (id, e) => .arr #[toJson id, expr e]).toArray, flow next]
  | .whileUnmeasured guard _ invariants body updates next =>
    node "whileUnmeasured" [prop guard, .arr (invariants.map prop).toArray, flow body,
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
def checkMIR (package : CheckedSnapshot) (candidate : String) (proofs : ScalarEvidence := {}) :
    Except String (MatchedMIR package candidate) := do
  let admitted ← admitProofSource package proofs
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
  | .min (.add a b) (.const cap) | .min (.const cap) (.add a b) => do
    -- Saturate in the source width, before a u64 carrier operation can trap.
    let bits := Nat.log2 (cap + 1)
    let lhs ← zigExpr a
    let rhs ← zigExpr b
    return s!"@as(u64, (@as(u{bits}, @truncate({lhs})) +| @as(u{bits}, @truncate({rhs}))))"
  | .min (.mul a b) (.const cap) | .min (.const cap) (.mul a b) => do
    -- Likewise, a wide product must not overflow before the saturation step.
    let bits := Nat.log2 (cap + 1)
    let lhs ← zigExpr a
    let rhs ← zigExpr b
    return s!"@as(u64, (@as(u{bits}, @truncate({lhs})) *| @as(u{bits}, @truncate({rhs}))))"
  | .min a b => return s!"@min({← zigExpr a}, {← zigExpr b})"
  | .max a b => return s!"@max({← zigExpr a}, {← zigExpr b})"
  | .mul a b => return s!"(({← zigExpr a}) * ({← zigExpr b}))"
  | .div a b => return s!"(({← zigExpr a}) / ({← zigExpr b}))"
  | .mod a b => return s!"(({← zigExpr a}) % ({← zigExpr b}))"
  | .bitAnd a b => return s!"(({← zigExpr a}) & ({← zigExpr b}))"
  | .bitOr a b => return s!"(({← zigExpr a}) | ({← zigExpr b}))"
  | .bitXor a b => return s!"(({← zigExpr a}) ^ ({← zigExpr b}))"
  | .shiftLeft a b => return s!"(({← zigExpr a}) << @intCast({← zigExpr b}))"
  | .shiftRight a b => return s!"(({← zigExpr a}) >> @intCast({← zigExpr b}))"
  | .wrap bits (.shiftLeft lhs amount) => do
    let left ← zigExpr lhs
    let shift ← zigExpr amount
    return s!"(if ({shift} >= {bits}) @as(u64, 0) else @as(u64, @as(u{bits}, @truncate(({left}) << @intCast({shift})))))"
  | .wrap bits (.shiftRight lhs amount) => do
    let left ← zigExpr lhs
    let shift ← zigExpr amount
    return s!"(if ({shift} >= {bits}) @as(u64, 0) else @as(u64, @as(u{bits}, @truncate(({left}) >> @intCast({shift})))))"
  | .wrap bits (.sub (.add lhs (.const modulus)) rhs) => do
    if modulus != 2 ^ bits then
      return s!"@as(u64, @as(u{bits}, @truncate({← zigExpr (.sub (.add lhs (.const modulus)) rhs)})))"
    let left ← zigExpr lhs
    let right ← zigExpr rhs
    -- sub_wrap is encoded as (lhs + 2^bits - rhs) mod 2^bits. Lower it
    -- directly so the u64 case never materializes the unrepresentable 2^64.
    return s!"@as(u64, (@as(u{bits}, @truncate({left})) -% @as(u{bits}, @truncate({right}))))"
  | .wrap bits (.add a b) => do
    let lhs ← zigExpr a
    let rhs ← zigExpr b
    return s!"@as(u64, (@as(u{bits}, @truncate({lhs})) +% @as(u{bits}, @truncate({rhs}))))"
  | .wrap bits (.mul a b) => do
    let lhs ← zigExpr a
    let rhs ← zigExpr b
    return s!"@as(u64, (@as(u{bits}, @truncate({lhs})) *% @as(u{bits}, @truncate({rhs}))))"
  | .wrap bits e => return s!"@as(u64, @as(u{bits}, @truncate({← zigExpr e})))"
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
  | .floatBin id _ _ _ _ next => id :: collectBindIds next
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
  | .floatBin id kind op lhs rhs next => do
    let helper := match kind, op with
      | .f32, .add => "strictF32Add" | .f32, .sub => "strictF32Sub"
      | .f32, .mul => "strictF32Mul" | .f32, .div => "strictF32Div"
      | .f64, .add => "strictF64Add" | .f64, .sub => "strictF64Sub"
      | .f64, .mul => "strictF64Mul" | .f64, .div => "strictF64Div"
    let uTy := if kind == .f32 then "u32" else "u64"
    let l ← zigExpr lhs
    let r ← zigExpr rhs
    return s!"{indent}local_{id} = @as(u64, {helper}(@as({uTy}, @truncate({l})), @as({uTy}, @truncate({r}))));\n{← zigCode castU8 indent next}"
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

#guard match zigCode false "" (.floatBin 3 .f32 .add (.const 0x3f800000) (.const 0x3f800000) (.ret (.var 3))) with
  | .ok code => code.contains "strictF32Add"
  | .error _ => false

private def collectExprVars : LawExpr → List Nat
  | .var id => [id]
  | .const _ => []
  | .add a b | .sub a b | .min a b | .max a b => collectExprVars a ++ collectExprVars b
  | .mulConst _ a => collectExprVars a
  | .mul a b | .div a b | .mod a b | .bitAnd a b | .bitOr a b | .bitXor a b
  | .shiftLeft a b | .shiftRight a b => collectExprVars a ++ collectExprVars b
  | .wrap _ a => collectExprVars a

private def collectPropVars : LawProp → List Nat
  | .tt | .ff => []
  | .eq a b | .ne a b | .le a b | .lt a b => collectExprVars a ++ collectExprVars b
  | .not a => collectPropVars a
  | .and a b | .or a b | .imp a b => collectPropVars a ++ collectPropVars b

private def collectUsedIds : Code → List Nat
  | .ret v => collectExprVars v
  | .cont | .unreachable => []
  | .bind _ v next => collectExprVars v ++ collectUsedIds next
  | .floatBin _ _ _ lhs rhs next => collectExprVars lhs ++ collectExprVars rhs ++ collectUsedIds next
  | .callBind _ _ args next => (args.map collectExprVars).flatten ++ collectUsedIds next
  | .branch g yes no => collectPropVars g ++ collectUsedIds yes ++ collectUsedIds no
  | .ifJoin g yes no next => collectPropVars g ++ collectUsedIds yes ++ collectUsedIds no ++ collectUsedIds next
  | .whileLoop g _ _ body updates next =>
    collectPropVars g ++ collectUsedIds body ++ (updates.map fun p => p.1 :: collectExprVars p.2).flatten ++ collectUsedIds next
  | .forRange idx lo hi _ body updates next =>
    idx :: collectExprVars lo ++ collectExprVars hi ++ collectUsedIds body ++ (updates.map fun p => p.1 :: collectExprVars p.2).flatten ++ collectUsedIds next
  | .applyLaw _ _ next | .assert _ next => collectUsedIds next

private def collectFlowVars : Flow → List Nat
  | .ret v => collectExprVars v
  | .cont | .unreachable _ => []
  | .bind _ v next | .castWidth _ _ _ v next => collectExprVars v ++ collectFlowVars next
  | .floatBin _ _ _ l r next => collectExprVars l ++ collectExprVars r ++ collectFlowVars next
  | .callBind _ _ args next => (args.map collectExprVars).flatten ++ collectFlowVars next
  | .branch g yes no => collectPropVars g ++ collectFlowVars yes ++ collectFlowVars no
  | .ifJoin g yes no next => collectPropVars g ++ collectFlowVars yes ++ collectFlowVars no ++ collectFlowVars next
  | .whileLoop g _ _ _ body updates next | .whileUnmeasured g _ _ body updates next =>
    collectPropVars g ++ collectFlowVars body ++ (updates.map fun p => p.1 :: collectExprVars p.2).flatten ++ collectFlowVars next
  | .forRange idx lo hi _ _ body updates next =>
    idx :: collectExprVars lo ++ collectExprVars hi ++ collectFlowVars body ++ (updates.map fun p => p.1 :: collectExprVars p.2).flatten ++ collectFlowVars next
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next => collectFlowVars next

private def collectFlowBindIds : Flow → List Nat
  | .ret _ | .cont | .unreachable _ => []
  | .bind id _ next | .castWidth id _ _ _ next | .floatBin id _ _ _ _ next
  | .callBind id _ _ next => id :: collectFlowBindIds next
  | .branch _ yes no => collectFlowBindIds yes ++ collectFlowBindIds no
  | .ifJoin _ yes no next => collectFlowBindIds yes ++ collectFlowBindIds no ++ collectFlowBindIds next
  | .whileLoop _ _ _ _ body updates next | .whileUnmeasured _ _ _ body updates next =>
    collectFlowBindIds body ++ updates.map Prod.fst ++ collectFlowBindIds next
  | .forRange idx _ _ _ _ body updates next =>
    idx :: collectFlowBindIds body ++ updates.map Prod.fst ++ collectFlowBindIds next
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next => collectFlowBindIds next

private partial def hasFloatWidthCast : Flow → Bool
  | .ret _ | .cont | .unreachable _ => false
  | .bind _ _ next | .floatBin _ _ _ _ _ next | .callBind _ _ _ next => hasFloatWidthCast next
  | .castWidth _ src dst _ next => src.isFloat || dst.isFloat || hasFloatWidthCast next
  | .branch _ yes no => hasFloatWidthCast yes || hasFloatWidthCast no
  | .ifJoin _ yes no next => hasFloatWidthCast yes || hasFloatWidthCast no || hasFloatWidthCast next
  | .whileLoop _ _ _ _ body _ next | .whileUnmeasured _ _ _ body _ next =>
    hasFloatWidthCast body || hasFloatWidthCast next
  | .forRange _ _ _ _ _ body _ next => hasFloatWidthCast body || hasFloatWidthCast next
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next => hasFloatWidthCast next

private def zigTypeOfWidth (w : Width) : String :=
  if w.isFloat then s!"f{w.bits}" else if w.isSigned then s!"i{w.bits}" else s!"u{w.bits}"

private def strictFloatZigHelpers : String :=
  "fn strictF32Add(x: u32, y: u32) u32 { @setFloatMode(.strict); const a: f32 = @bitCast(x); const b: f32 = @bitCast(y); const r = a + b; return if (std.math.isNan(r)) 0x7fc00000 else @bitCast(r); }\n" ++
  "fn strictF32Sub(x: u32, y: u32) u32 { @setFloatMode(.strict); const a: f32 = @bitCast(x); const b: f32 = @bitCast(y); const r = a - b; return if (std.math.isNan(r)) 0x7fc00000 else @bitCast(r); }\n" ++
  "fn strictF32Mul(x: u32, y: u32) u32 { @setFloatMode(.strict); const a: f32 = @bitCast(x); const b: f32 = @bitCast(y); const r = a * b; return if (std.math.isNan(r)) 0x7fc00000 else @bitCast(r); }\n" ++
  "fn strictF32Div(x: u32, y: u32) u32 { @setFloatMode(.strict); const a: f32 = @bitCast(x); const b: f32 = @bitCast(y); const r = a / b; return if (std.math.isNan(r)) 0x7fc00000 else @bitCast(r); }\n" ++
  "fn strictF64Add(x: u64, y: u64) u64 { @setFloatMode(.strict); const a: f64 = @bitCast(x); const b: f64 = @bitCast(y); const r = a + b; return if (std.math.isNan(r)) 0x7ff8000000000000 else @bitCast(r); }\n" ++
  "fn strictF64Sub(x: u64, y: u64) u64 { @setFloatMode(.strict); const a: f64 = @bitCast(x); const b: f64 = @bitCast(y); const r = a - b; return if (std.math.isNan(r)) 0x7ff8000000000000 else @bitCast(r); }\n" ++
  "fn strictF64Mul(x: u64, y: u64) u64 { @setFloatMode(.strict); const a: f64 = @bitCast(x); const b: f64 = @bitCast(y); const r = a * b; return if (std.math.isNan(r)) 0x7ff8000000000000 else @bitCast(r); }\n" ++
  "fn strictF64Div(x: u64, y: u64) u64 { @setFloatMode(.strict); const a: f64 = @bitCast(x); const b: f64 = @bitCast(y); const r = a / b; return if (std.math.isNan(r)) 0x7ff8000000000000 else @bitCast(r); }\n"

private def libraryHeader :=
  "const std = @import(\"std\");\npub const LawError = error{PreconditionViolation};\n" ++
  strictFloatZigHelpers ++
  "fn guardAdd(a: u64, b: u64) LawError!u64 { const r = @addWithOverflow(a, b); if (r[1] != 0) return error.PreconditionViolation; return r[0]; }\n" ++
  "fn guardMul(a: u64, b: u64) LawError!u64 { const r = @mulWithOverflow(a, b); if (r[1] != 0) return error.PreconditionViolation; return r[0]; }\n" ++
  "fn guardDiv(a: u64, b: u64) LawError!u64 { if (b == 0) return error.PreconditionViolation; return a / b; }\n" ++
  "fn guardMod(a: u64, b: u64) LawError!u64 { if (b == 0) return error.PreconditionViolation; return a % b; }\n"

/-- Outer arithmetic obligations can precede their operands' obligations.
    Evaluate every partial operation safely even on invalid caller inputs. -/
private def checkedGuard : ZigExpr → ZigExpr
  | .bin .lt a (.u64 bound) =>
    if bound == 2 ^ 64 then .bin .le (checkedGuard a) (.u64 (bound - 1))
    else .bin .lt (checkedGuard a) (.u64 bound)
  | .bin op a b =>
    let x := checkedGuard a
    let y := checkedGuard b
    match op with
    | .add => .call "try guardAdd" [x, y]
    | .mul => .call "try guardMul" [x, y]
    | .div => .call "try guardDiv" [x, y]
    | .mod => .call "try guardMod" [x, y]
    | _ => .bin op x y
  | .not e => .not (checkedGuard e)
  | .logicAnd a b => .logicAnd (checkedGuard a) (checkedGuard b)
  | .logicOr a b => .logicOr (checkedGuard a) (checkedGuard b)
  | .min a b => .min (checkedGuard a) (checkedGuard b)
  | .max a b => .max (checkedGuard a) (checkedGuard b)
  | .wrapCast n e => .wrapCast n (checkedGuard e)
  | .wrapAdd n a b => .wrapAdd n (checkedGuard a) (checkedGuard b)
  | .wrapSub n a b => .wrapSub n (checkedGuard a) (checkedGuard b)
  | .wrapMul n a b => .wrapMul n (checkedGuard a) (checkedGuard b)
  | .satAdd n a b => .satAdd n (checkedGuard a) (checkedGuard b)
  | .satMul n a b => .satMul n (checkedGuard a) (checkedGuard b)
  | .safeShiftLeft n a b => .safeShiftLeft n (checkedGuard a) (checkedGuard b)
  | .safeShiftRight n a b => .safeShiftRight n (checkedGuard a) (checkedGuard b)
  | e => e

private def renderGuards (guards : List ZigExpr) : String :=
  renderZigBlock "    " ⟨guards.map fun g =>
    .ifElse (.not (checkedGuard g)) ⟨[.return (.ident "error.PreconditionViolation")]⟩ ⟨[]⟩⟩

private def lowerVerifiedFn (libMode foldLaws : Bool) (f : VerifiedFn) : Except String String := do
  let flowVal := if foldLaws then optimizeByLaws f else f.flow
  let used := collectFlowVars flowVal
  let ids := List.range f.params.length
  let params := ids.map fun i => s!"local_{i}: u64"
  let ignores := (ids.filter (!used.contains ·)).map fun i => s!"    _ = local_{i};\n"
  let locals := ((collectFlowBindIds flowVal).eraseDups.filter (· ≥ f.params.length)).map fun id =>
    s!"    var local_{id}: u64 = 0;\n    _ = &local_{id};\n"
  let body := renderZigBlock "    " (← lowerFlow false "" none flowVal)
  let helper := s!"fn fn_{f.name}({String.intercalate ", " params}) u64 \{\n" ++
    String.join ignores ++ String.join locals ++ body ++ "}\n"
  unless libMode do return helper
  if f.resultWidth.bits > 64 || f.params.any (·.width.bits > 64) then
    throw "Zig library scalars must fit the 64-bit runtime representation"
  -- elaborateModuleAux prepends one implicit width fact per parameter.
  let guards ← (f.preconditions.drop f.params.length).mapM (lowerFlowProp "")
  let args := f.params.zipIdx.map fun (p, i) => s!"arg_{i}: {zigTypeOfWidth p.width}"
  let conversions := f.params.zipIdx.map fun (p, i) =>
    let value := if p.width.isFloat || p.width.isSigned then
      s!"@as(u{p.width.bits}, @bitCast(arg_{i}))" else s!"arg_{i}"
    s!"    const local_{i}: u64 = {value};\n"
  let callArgs := ids.map fun i => s!"local_{i}"
  let call := s!"fn_{f.name}({String.intercalate ", " callArgs})"
  let narrowed := s!"@as(u{f.resultWidth.bits}, @intCast({call}))"
  let result := if f.resultWidth.isSigned || f.resultWidth.isFloat then
    s!"@as({zigTypeOfWidth f.resultWidth}, @bitCast({narrowed}))" else narrowed
  let retTy := (if guards.isEmpty then "" else "LawError!") ++ zigTypeOfWidth f.resultWidth
  return helper ++ s!"pub fn {f.name}({String.intercalate ", " args}) {retTy} \{\n" ++
    String.join conversions ++ renderGuards guards ++ s!"    return {result};\n" ++ "}\n"

def MatchedMIR.lowerZig {package : CheckedSnapshot} {candidate : String}
    (matched : MatchedMIR package candidate) (foldLaws : Bool := true) (libMode : Bool := false) :
    Except String String := do
  let fn := matched.admitted.function
  if hasFloatWidthCast fn.flow || matched.admitted.functions.any (hasFloatWidthCast ·.flow) then
    throw "strict float width conversions are unsupported by ZigLite lowering"
  let fnDefs ← matched.admitted.functions.mapM (lowerVerifiedFn libMode foldLaws)
  if libMode then
    if (fn.name == "main" || fn.name == "__aethel_library_entry") && !fnDefs.isEmpty then return libraryHeader ++ String.join fnDefs
    if matched.admitted.functions.any (·.name == fn.name) then
      throw "duplicate Zig library export"
    let entryDef ← lowerVerifiedFn true false ⟨fn.name, fn.parameters, fn.result, [], [], none, fn.flow⟩
    return libraryHeader ++ String.join fnDefs ++ entryDef
  else
    unless fn.name == "main" && fn.parameters.isEmpty && fn.result == .u8 do
      throw "native proof source requires fn main() -> u8"
    let decls := (collectFlowBindIds fn.flow).eraseDups.map fun id =>
      s!"    var local_{id}: u64 = 0;\n    _ = &local_{id};\n"
    let bodyBlock ← lowerFlow true "" none fn.flow
    let body := renderZigBlock "    " bodyBlock
    -- Specialize the closed entry at Zig compile time. The linked instruction
    -- bytes are checked separately against the original admitted flow.
    return "const std = @import(\"std\");\n" ++ strictFloatZigHelpers ++ String.join fnDefs ++ "fn run() u8 {\n    @setEvalBranchQuota(1000000);\n" ++
      String.join decls ++ body ++ "}\npub export fn _start() callconv(.naked) noreturn {\n" ++
      "    asm volatile (\"movl $60, %%eax; movl %[code], %%edi; syscall\" : : [code] \"i\" (@as(u32, comptime run())) : .{.memory=true});\n}\n"

/-- Lower only after exact comparison with the unfurled source MIR. The final
    ELF checker still evaluates the original admitted program. -/
def MatchedMIR.lowerLLVMInput {package : CheckedSnapshot} {candidate : String}
    (matched : MatchedMIR package candidate) (foldLaws : Bool) : Except String String := do
  let fn := matched.admitted.function
  unless fn.name == "main" && fn.parameters.isEmpty && fn.result == .u8 do
    throw "native proof source requires fn main() -> u8"
  let mir := matched.admitted.mir
  if !foldLaws || matched.admitted.functions.isEmpty then return mir.compress
  let functions := matched.admitted.functions.map fun f =>
    verifiedFnJson { f with flow := optimizeByLaws f }
  return (mir.setObjVal! "functions" (.arr functions.toArray)).compress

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

/-- The canonical initializer-length traversal now lives in
`PointPermutation` as `CollSource.maxArrInitLength` (Task 5); the collection
capacity bound is `CollSource.collectionBound`. -/

def isCollectionSource (package : CheckedSnapshot) : Bool :=
  let entrySrc := match package.snapshot.modules.find? (·.key == package.snapshot.entry) with
    | some m => m.source
    | none => ""
  let toks := CollSource.tokenize entrySrc
  toks.any fun t => match t with
    | .sym "[" | .ident "swap" | .ident "perm" | .ident "forall" => true
    | _ => false

def admitAnyProofSource (package : CheckedSnapshot) (proofs : ScalarEvidence := {})
    (arrEvidence : ArrEvidenceProvider := fun _ _ => none) : Except String String := do
  if isCollectionSource package then
    let admitted ← admitCollectionProofSourceWithEvidence package arrEvidence
    return admitted.function.name
  else
    let admitted ← admitProofSource package proofs
    return admitted.function.name

def emitAnyProofMIR (package : CheckedSnapshot) (_foldLaws : Bool := true) (proofs : ScalarEvidence := {})
    (arrEvidence : ArrEvidenceProvider := fun _ _ => none) : Except String String := do
  if isCollectionSource package then
    let admitted ← admitCollectionProofSourceWithEvidence package arrEvidence
    return (collectionMir admitted).compress
  else
    let admitted ← admitProofSource package proofs
    return admitted.mir.compress

private def lowerCollectionFn (fn : ArrFn) (libMode : Bool) : Except String String := do
  if fn.params.any (·.isArray) then throw "Zig library array parameters are unsupported"
  let capacity := max 1 (CollSource.maxArrInitLength fn.flow.erase)
  let locals := (usedLocalIds fn.flow.erase ++ fn.params.map (·.id)).eraseDups
  let declarations := String.join (locals.map fun id =>
    s!"    var local_{id}: u64 = 0;\n    _ = &local_{id};\n")
  let arrays := (usedArrayIds fn.flow.erase).eraseDups
  let arrayDeclarations := String.join (arrays.map fun id =>
    s!"    var arr_{id}: [{capacity}]u64 = undefined;\n    _ = &arr_{id};\n    var local_arrlen_{id}: usize = 0;\n    _ = &local_arrlen_{id};\n")
  if !libMode then
    let body := renderZigBlock "    " (← lowerArr capacity true "" none fn.flow.erase)
    return "const std = @import(\"std\");\nfn run() u8 {\n" ++ declarations ++ arrayDeclarations ++ body ++
      "}\npub fn main() void {\n    const status = run();\n    if (status != 0) std.process.exit(status);\n}\n"
  let guards ← fn.preconditions.mapM (lowerProp "")
  let args := fn.params.map fun p => s!"arg_{p.id}: u{p.bits}"
  let inputs := fn.params.map fun p => s!"    local_{p.id} = arg_{p.id};\n"
  let retTy := (if guards.isEmpty then "" else "LawError!") ++ s!"u{fn.resultBits}"
  let resultBody ← lowerArr capacity false "" (some "result") fn.flow.erase
  let result := renderZigBlock "    " ⟨[.constLabelledBlock "value" "result" .u64 resultBody]⟩
  return s!"pub fn {fn.name}({String.intercalate ", " args}) {retTy} \{\n" ++
    declarations ++ String.join inputs ++ renderGuards guards ++ arrayDeclarations ++ result ++
    s!"    return @as(u{fn.resultBits}, @intCast(value));\n" ++ "}\n"

def checkAndLowerAnyProofMIR (package : CheckedSnapshot) (candidate : String)
    (foldLaws : Bool := true) (libMode : Bool := false) (proofs : ScalarEvidence := {})
    (arrEvidence : ArrEvidenceProvider := fun _ _ => none) : Except String String := do
  if isCollectionSource package then
    let admitted ← admitCollectionProofSourceWithEvidence package arrEvidence
    match Json.parse candidate with
    | .error msg => throw s!"invalid proof MIR: {msg}"
    | .ok parsed =>
      if parsed.compress == (collectionMir admitted).compress then
        let fn := admitted.function
        unless libMode || (fn.name == "main" && fn.params.isEmpty && fn.resultBits == 8) do
          throw "native collection proof source requires fn main() -> u8"
        if libMode then
          let exports := admitted.functions.filter (·.name != "main")
          let exports := if exports.isEmpty then [fn] else exports
          return libraryHeader ++ String.join (← exports.mapM (lowerCollectionFn · true))
        lowerCollectionFn fn false
      else throw "proof MIR differs from the checked collection source"
  else
    let matched ← checkMIR package candidate proofs
    matched.lowerZig foldLaws libMode

/-! ## Task 5: finite aligned allocation plan -/

open Aethel.CollectionBytes

/-- Cantor pairing `(a+b)² + a`, injective on pairs. -/
def pairNat (a b : Nat) : Nat := (a + b) * (a + b) + a

theorem pairNat_inj {a b c d : Nat} (h : pairNat a b = pairNat c d) : a = c ∧ b = d := by
  have hlt1 : pairNat a b < ((a + b) + 1) * ((a + b) + 1) := by
    unfold pairNat
    have hexp : ((a + b) + 1) * ((a + b) + 1) = (a + b) * (a + b) + 2 * (a + b) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      simp only [Nat.mul_one, Nat.one_mul]
      omega
    rw [hexp]
    omega
  have hlt2 : pairNat c d < ((c + d) + 1) * ((c + d) + 1) := by
    unfold pairNat
    have hexp : ((c + d) + 1) * ((c + d) + 1) = (c + d) * (c + d) + 2 * (c + d) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      simp only [Nat.mul_one, Nat.one_mul]
      omega
    rw [hexp]
    omega
  have hge1 : (a + b) * (a + b) ≤ pairNat a b := Nat.le_add_right _ _
  have hge2 : (c + d) * (c + d) ≤ pairNat c d := Nat.le_add_right _ _
  have hseq : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with hlt | heq | hgt
    · exfalso
      have hstep : ((a + b) + 1) * ((a + b) + 1) ≤ (c + d) * (c + d) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · exact heq
    · exfalso
      have hstep : ((c + d) + 1) * ((c + d) + 1) ≤ (a + b) * (a + b) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  have hsq : (a + b) * (a + b) = (c + d) * (c + d) := by rw [hseq]
  have hac : a = c := by
    unfold pairNat at h
    omega
  exact ⟨hac, by omega⟩

/-- Globally injective handle naming for the initial-state construction. -/
def collectionHandle (owner i k : Nat) : Core.HandleId :=
  pairNat (pairNat owner i) k

theorem collectionHandle_inj : ∀ o₁ i₁ k₁ o₂ i₂ k₂,
    collectionHandle o₁ i₁ k₁ = collectionHandle o₂ i₂ k₂ →
    o₁ = o₂ ∧ i₁ = i₂ ∧ k₁ = k₂ := by
  intro o₁ i₁ k₁ o₂ i₂ k₂ h
  obtain ⟨h1, h2⟩ := pairNat_inj h
  obtain ⟨h3, h4⟩ := pairNat_inj h1
  exact ⟨h3, h4, h2⟩

/-- Descriptor for array `id`: owner is the array ID itself (globally unique),
capacity is the global bound, base is `id`-indexed eight-byte-aligned slot. -/
def collectionAllocDescriptor (bound width id : Nat) : CollectionArrayAlloc :=
  ⟨id, id, width, bound, id * bound * 8, (id + 1) * bound * 8⟩

def collectionAllocOf (widths : ArrWidthCtx) (bound : Nat) (ids : List Nat) :
    Nat → Option CollectionArrayAlloc :=
  fun id => if id ∈ ids then
    (widths.arrayBits id).map (collectionAllocDescriptor bound · id) else none

theorem collectionAllocOf_eq_some_iff {widths : ArrWidthCtx} {bound : Nat} {ids : List Nat}
    {id : Nat} {a : CollectionArrayAlloc} :
    collectionAllocOf widths bound ids id = some a ↔
      id ∈ ids ∧ ∃ w, widths.arrayBits id = some w ∧
        a = collectionAllocDescriptor bound w id := by
  by_cases hmem : id ∈ ids
  · constructor
    · intro h
      have h2 : (widths.arrayBits id).map (collectionAllocDescriptor bound · id) = some a := by
        simpa [collectionAllocOf, hmem] using h
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h2
      exact ⟨hmem, w, hw, rfl⟩
    · rintro ⟨-, w, hw, rfl⟩
      simp [collectionAllocOf, hmem, hw]
  · constructor
    · intro h; simp [collectionAllocOf, hmem] at h
    · rintro ⟨h2, -⟩; exact absurd h2 hmem

theorem collectionAllocDescriptor_regionEnd {bound width id : Nat} :
    (collectionAllocDescriptor bound width id).regionEnd =
      id * bound * 8 + bound * 8 := by
  simp only [CollectionArrayAlloc.regionEnd, CollectionArrayAlloc.regionSize,
    collectionAllocDescriptor]

theorem collectionAllocOf_valid {widths : ArrWidthCtx} {bound : Nat} {ids : List Nat}
    (hWidthLe : ∀ id w, widths.arrayBits id = some w → w ≤ 32) :
    AllocMapValid (collectionAllocOf widths bound ids) widths bound where
  width_eq := by
    intro id a h
    obtain ⟨-, w, hw, rfl⟩ := collectionAllocOf_eq_some_iff.mp h
    exact hw
  width_le := by
    intro id a h
    obtain ⟨-, w, hw, rfl⟩ := collectionAllocOf_eq_some_iff.mp h
    exact hWidthLe id w hw
  fitsLimit := by
    intro id a h
    obtain ⟨-, w, _, rfl⟩ := collectionAllocOf_eq_some_iff.mp h
    show (collectionAllocDescriptor bound w id).regionEnd ≤
      (collectionAllocDescriptor bound w id).limit
    rw [collectionAllocDescriptor_regionEnd]
    have hlim : (collectionAllocDescriptor bound w id).limit =
        id * bound * 8 + bound * 8 := by
      show (id + 1) * bound * 8 = id * bound * 8 + bound * 8
      rw [Nat.add_mul, Nat.add_mul]
      simp only [Nat.one_mul]
    rw [hlim]
    exact Nat.le_refl _
  aligned := by
    intro id a h
    obtain ⟨-, w, _, rfl⟩ := collectionAllocOf_eq_some_iff.mp h
    show (collectionAllocDescriptor bound w id).base % 8 = 0
    show (id * bound * 8) % 8 = 0
    rw [Nat.mul_comm (id * bound) 8]
    exact Nat.mul_mod_right 8 _
  capacity_eq := by
    intro id a h
    obtain ⟨-, w, _, rfl⟩ := collectionAllocOf_eq_some_iff.mp h
    rfl
  nonoverlap := by
    intro id₁ a₁ id₂ a₂ h1 h2 hne
    obtain ⟨-, w₁, _, rfl⟩ := collectionAllocOf_eq_some_iff.mp h1
    obtain ⟨-, w₂, _, rfl⟩ := collectionAllocOf_eq_some_iff.mp h2
    left
    exact hne

def collectionAllocList (widths : ArrWidthCtx) (bound : Nat) (ids : List Nat) :
    List (Nat × CollectionArrayAlloc) :=
  ids.filterMap fun id => (widths.arrayBits id).map
    (fun w => (id, collectionAllocDescriptor bound w id))

theorem mem_collectionAllocList_iff {widths : ArrWidthCtx} {bound : Nat} {ids : List Nat}
    {id : Nat} {a : CollectionArrayAlloc} :
    (id, a) ∈ collectionAllocList widths bound ids ↔
      id ∈ ids ∧ ∃ w, widths.arrayBits id = some w ∧
        a = collectionAllocDescriptor bound w id := by
  constructor
  · intro h
    obtain ⟨x, hx, hSome⟩ := List.mem_filterMap.mp h
    obtain ⟨w, hw, hEq⟩ := Option.map_eq_some_iff.mp hSome
    have hxid : x = id := congrArg Prod.fst hEq
    subst hxid
    exact ⟨hx, w, hw, (congrArg Prod.snd hEq).symm⟩
  · rintro ⟨hx, w, hw, rfl⟩
    exact List.mem_filterMap.mpr ⟨id, hx, by rw [hw]; rfl⟩

private theorem nodup_filterMap_id (widths : ArrWidthCtx) :
    ∀ (l : List Nat), l.Nodup →
      (l.filterMap (fun id => (widths.arrayBits id).map (fun _ => id))).Nodup
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hxnot, hxs⟩ := hnd
    cases hw : widths.arrayBits x with
    | none =>
      have hcons : (x :: xs).filterMap (fun id => (widths.arrayBits id).map (fun _ => id)) =
          xs.filterMap (fun id => (widths.arrayBits id).map (fun _ => id)) := by
        simp [hw]
      rw [hcons]
      exact nodup_filterMap_id widths xs hxs
    | some _ =>
      have hcons : (x :: xs).filterMap (fun id => (widths.arrayBits id).map (fun _ => id)) =
          x :: xs.filterMap (fun id => (widths.arrayBits id).map (fun _ => id)) := by
        simp [hw]
      rw [hcons, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨y, hy, hySome⟩ := List.mem_filterMap.mp hmem
        obtain ⟨wy, _, hEq⟩ := Option.map_eq_some_iff.mp hySome
        obtain rfl : y = x := hEq
        exact hxnot hy
      · exact nodup_filterMap_id widths xs hxs

theorem collectionAllocList_owner_nodup {widths : ArrWidthCtx} {bound : Nat}
    {ids : List Nat} (hids : ids.Nodup) :
    ((collectionAllocList widths bound ids).map (fun q => q.2.owner)).Nodup := by
  have hmap : ∀ (l : List Nat),
      (collectionAllocList widths bound l).map (fun q => q.2.owner) =
        l.filterMap (fun id => (widths.arrayBits id).map (fun _ => id)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have h1 : collectionAllocList widths bound (x :: xs) =
          (match widths.arrayBits x with
            | none => []
            | some w => [(x, collectionAllocDescriptor bound w x)]) ++
            collectionAllocList widths bound xs := by
        cases hw : widths.arrayBits x <;> simp [collectionAllocList, hw]
      rw [h1, List.map_append, ih]
      cases hw : widths.arrayBits x with
      | none => simp [hw]
      | some w => simp [hw, collectionAllocDescriptor]
  rw [hmap ids]
  exact nodup_filterMap_id widths ids hids

/-- Flows of all certificates in an admitted package (entry included). -/
def collectionPlanFlows {package : CheckedSnapshot} (adm : AdmittedCollection package) :
    List ArrFlow :=
  adm.certificates.map ArrFunctionCertificate.flow

def collectionExcludedIds {package : CheckedSnapshot} (adm : AdmittedCollection package) :
    List Nat :=
  (collectionPlanFlows adm).flatMap CollSource.byteExcludedArrayIds

/-- Order-preserving deduplication (local, with a proved nodup lemma). -/
def dedupNat (l : List Nat) : List Nat :=
  l.foldl (fun acc id => if id ∈ acc then acc else acc ++ [id]) []

private theorem nodup_append_singleton (acc : List Nat) (x : Nat) :
    acc.Nodup → x ∉ acc → (acc ++ [x]).Nodup := by
  induction acc with
  | nil => intro _ _; simp
  | cons a acc ih =>
    intro hnd hx
    simp only [List.cons_append]
    rw [List.nodup_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2 (fun h => hx (List.mem_cons_of_mem a h))⟩
    simp only [List.mem_append, List.mem_singleton]
    rintro (h | rfl)
    · exact hnd.1 h
    · exact hx List.mem_cons_self

theorem nodup_dedupNat (l : List Nat) : (dedupNat l).Nodup := by
  have key : ∀ (l : List Nat) (acc : List Nat), acc.Nodup →
      (l.foldl (fun acc id => if id ∈ acc then acc else acc ++ [id]) acc).Nodup := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons x xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      by_cases hx : x ∈ acc
      · rw [ite_eq_left hx]; exact ih acc hacc
      · rw [ite_eq_right hx]; exact ih _ (nodup_append_singleton acc x hacc hx)
  exact key l [] (by simp)

theorem mem_dedupNat {l : List Nat} {id : Nat} : id ∈ dedupNat l ↔ id ∈ l := by
  have key : ∀ (l : List Nat) (acc : List Nat),
      id ∈ l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc ↔
        id ∈ acc ∨ id ∈ l := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      by_cases hx : x ∈ acc
      · rw [ite_eq_left hx, ih acc]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl h
          · subst h; exact Or.inl hx
          · exact Or.inr h
      · rw [ite_eq_right hx]
        have hmem : ∀ y, y ∈ acc ++ [x] ↔ y ∈ acc ∨ y = x := by
          intro y; simp [List.mem_append]
        rw [ih]
        simp [hmem, or_assoc]
  have := key l []
  simpa [dedupNat] using this

/-- Mapped array IDs: every array ID used by a certificate flow, except the
excluded loop/call destinations. -/
def collectionPlanIds {package : CheckedSnapshot} (adm : AdmittedCollection package) :
    List Nat :=
  (dedupNat ((collectionPlanFlows adm).flatMap usedArrayIds)).filter
    (fun id => !(collectionExcludedIds adm).contains id)

/-- Canonical finite capacity bound from the admitted package metadata. -/
def collectionCapacityBound {package : CheckedSnapshot}
    (adm : AdmittedCollection package) : Nat :=
  CollSource.collectionBound adm.functions

theorem collectionPlanIds_nodup {package : CheckedSnapshot}
    (adm : AdmittedCollection package) : (collectionPlanIds adm).Nodup := by
  unfold collectionPlanIds
  exact List.Sublist.nodup List.filter_sublist (nodup_dedupNat _)

theorem collectionAllocOf_excluded {package : CheckedSnapshot}
    (adm : AdmittedCollection package) {id : Nat}
    (hid : id ∈ collectionExcludedIds adm) :
    collectionAllocOf adm.widths.toCtx (collectionCapacityBound adm)
      (collectionPlanIds adm) id = none := by
  have hnot : id ∉ collectionPlanIds adm := by
    intro hmem
    have hmem2 : id ∈ collectionExcludedIds adm := hid
    simp only [collectionPlanIds, List.mem_filter] at hmem
    obtain ⟨-, hnotc⟩ := hmem
    have hcont : (collectionExcludedIds adm).contains id = true :=
      List.contains_iff_mem.mpr hid
    rw [hcont] at hnotc
    simp at hnotc
  simp [collectionAllocOf, hnot]

/-- The finite allocation plan for an admitted collection package is valid,
and the initial byte state (from the empty state, by allocation and alias
steps) represents every mapped array with handle readiness. -/
theorem collectionPlan_initial {package : CheckedSnapshot}
    (adm : AdmittedCollection package)
    (hWidthLe : ∀ id w, adm.widths.toCtx.arrayBits id = some w → w ≤ 32)
    (st0 : ArrState)
    (hLen : ∀ id ∈ collectionPlanIds adm,
      (st0.2 id).len ≤ collectionCapacityBound adm)
    (hFits : ∀ id ∈ collectionPlanIds adm, ∀ w,
      adm.widths.toCtx.arrayBits id = some w → (st0.2 id).Fits w) :
    AllocMapValid (collectionAllocOf adm.widths.toCtx (collectionCapacityBound adm)
        (collectionPlanIds adm)) adm.widths.toCtx (collectionCapacityBound adm) ∧
      ∃ s trace, Core.Runs {} trace s ∧
        CollectionReps (collectionAllocOf adm.widths.toCtx (collectionCapacityBound adm)
          (collectionPlanIds adm)) st0 s ∧
        CellHandlesReady (collectionAllocOf adm.widths.toCtx (collectionCapacityBound adm)
          (collectionPlanIds adm)) s ∧
        s.OwnersValid ∧ s.ReferencesLive ∧ s.ViewsCompatible := by
  have halloc := collectionAllocOf_valid (widths := adm.widths.toCtx)
    (bound := collectionCapacityBound adm) (ids := collectionPlanIds adm) hWidthLe
  refine ⟨halloc, ?_⟩
  exact initial_ready halloc
    (collectionAllocList adm.widths.toCtx (collectionCapacityBound adm)
      (collectionPlanIds adm))
    collectionHandle collectionHandle_inj
    (collectionAllocList_owner_nodup (collectionPlanIds_nodup adm))
    (by
      intro id a ha
      obtain ⟨hid, w, hw, rfl⟩ := collectionAllocOf_eq_some_iff.mp ha
      exact mem_collectionAllocList_iff.mpr ⟨hid, w, hw, rfl⟩)
    st0
    (by
      intro p hp
      obtain ⟨pi, pa⟩ := p
      obtain ⟨hid, w, hw, rfl⟩ := mem_collectionAllocList_iff.mp hp
      refine ⟨rfl, hWidthLe _ w hw, ?_, ?_⟩
      · show (st0.2 _).len ≤ (collectionAllocDescriptor _ w _).capacity
        exact hLen _ hid
      · exact hFits _ hid w hw)

end Aethel.PointPackage

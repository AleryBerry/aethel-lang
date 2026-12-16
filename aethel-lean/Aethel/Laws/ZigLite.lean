import Aethel.Laws.PointCollections

namespace Aethel.PointPackage

open Aethel.PointCollections

inductive ZigBinOp where
  | add | sub | subSat | addSat | mulSat | mul
  | addWrap | subWrap | mulWrap
  | div | mod
  | bitAnd | bitOr | bitXor | shiftLeft | shiftRight
  | eq | ne | le | lt | and | or
  deriving DecidableEq, Repr

inductive ZigType where
  | u8 | u16 | u32 | u64
  | i8 | i16 | i32 | i64
  | f32 | f64
  | usize | bool
  | array (elem : ZigType) (capacity : Nat)
  | arrayU64 (capacity : Nat)
  deriving DecidableEq, Repr

def ZigType.bits : ZigType → Nat
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .u32 | .i32 | .f32 => 32
  | .u64 | .i64 | .f64 | .usize => 64
  | .bool => 1
  | .array elem _ => elem.bits
  | .arrayU64 _ => 64

inductive ZigExpr where
  | ident (name : String)
  | natural (value : Nat)
  | u64 (value : Nat)
  | typedLit (ty : ZigType) (value : Nat)
  | bool (value : Bool)
  | not (value : ZigExpr)
  | index (array : ZigExpr) (idx : ZigExpr)
  | bin (op : ZigBinOp) (left right : ZigExpr)
  | binBare (op : ZigBinOp) (left right : ZigExpr)
  | min (left right : ZigExpr)
  | max (left right : ZigExpr)
  | castU64 (value : ZigExpr)
  | cast (ty : ZigType) (value : ZigExpr)
  | truncate (ty : ZigType) (value : ZigExpr)
  | intCast (ty : ZigType) (value : ZigExpr)
  | wrapCast (bits : Nat) (value : ZigExpr)
  | safeShiftLeft (bits : Nat) (left right : ZigExpr)
  | safeShiftRight (bits : Nat) (left right : ZigExpr)
  | satAdd (bits : Nat) (left right : ZigExpr)
  | satMul (bits : Nat) (left right : ZigExpr)
  | wrapAdd (bits : Nat) (left right : ZigExpr)
  | wrapSub (bits : Nat) (left right : ZigExpr)
  | wrapMul (bits : Nat) (left right : ZigExpr)
  | castWidth (src dst : PointLaws.Width) (value : ZigExpr)
  | floatBin (kind : StrictFloat.Kind) (op : StrictFloat.BinOp) (left right : ZigExpr)
  | call (callee : String) (args : List ZigExpr)
  | typedU64 (value : Nat)
  | arrLenU64 (name : String)
  | logicAnd (left right : ZigExpr)
  | logicOr (left right : ZigExpr)

mutual
inductive ZigStmt where
  | assign (target value : ZigExpr)
  | constDecl (name : String) (type : Option ZigType) (value : ZigExpr)
  | varDecl (name : String) (type : ZigType) (value : ZigExpr)
  | discardAddress (name : String)
  | return (value : ZigExpr)
  | returnU8 (value : ZigExpr)
  | breakLabel (label : String) (value : ZigExpr)
  | unreachable
  | block (body : ZigBlock)
  | ifElse (guard : ZigExpr) (yes no : ZigBlock)
  | whileLoop (guard : ZigExpr) (body : ZigBlock)
  | forRange (idxName : String) (lo hi : ZigExpr) (body : ZigBlock)
  | constLabelledBlock (resultName label : String) (type : ZigType) (body : ZigBlock)
  | indented (spaces : Nat) (body : ZigBlock)
  | arrayInitStores (arrayName lengthName : String) (elems : List ZigExpr)
structure ZigBlock where
  statements : List ZigStmt
end

def zblock (statements : List ZigStmt) : ZigBlock := ⟨statements⟩
def ident (s : String) : ZigExpr := .ident s
def arrName (pfx : String) (id : Nat) : String := s!"{pfx}arr_{id}"
def localName (pfx : String) (id : Nat) : String := s!"{pfx}local_{id}"
def lenName (pfx : String) (id : Nat) : String := s!"{pfx}local_arrlen_{id}"
def arrIdent (pfx : String) (id : Nat) : ZigExpr := ident (arrName pfx id)
def localIdent (pfx : String) (id : Nat) : ZigExpr := ident (localName pfx id)

private def renderBinOp : ZigBinOp → String
  | .add => " + " | .sub => " - " | .subSat => " -| " | .addSat => " +| " | .mulSat => " *| " | .mul => " * "
  | .addWrap => " +% " | .subWrap => " -% " | .mulWrap => " *% "
  | .div => " / " | .mod => " % "
  | .bitAnd => " & " | .bitOr => " | " | .bitXor => " ^ "
  | .shiftLeft => " << " | .shiftRight => " >> "
  | .eq => " == " | .ne => " != " | .le => " <= " | .lt => " < "
  | .and => " and " | .or => " or "

private def renderType : ZigType → String
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64"
  | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64"
  | .f32 => "f32" | .f64 => "f64"
  | .usize => "usize" | .bool => "bool"
  | .array elem n => s!"[{n}]{renderType elem}"
  | .arrayU64 n => s!"[{n}]u64"

private partial def renderExpr : ZigExpr → String
  | .ident name => name
  | .natural n => toString n
  | .u64 n => s!"@as(u64, {n})"
  | .typedLit ty n => s!"@as({renderType ty}, {n})"
  | .bool b => if b then "true" else "false"
  | .not e => s!"(!({renderExpr e}))"
  | .index a i => s!"{renderExpr a}[{renderExpr i}]"
  | .bin op a b => s!"({renderExpr a}{renderBinOp op}{renderExpr b})"
  | .binBare op a b => s!"{renderExpr a}{renderBinOp op}{renderExpr b}"
  | .min a b => s!"@min({renderExpr a}, {renderExpr b})"
  | .max a b => s!"@max({renderExpr a}, {renderExpr b})"
  | .castU64 e => s!"@as(u64, {renderExpr e})"
  | .cast ty e => s!"@as({renderType ty}, {renderExpr e})"
  | .truncate ty e => s!"@as({renderType ty}, @truncate({renderExpr e}))"
  | .intCast ty e => s!"@as({renderType ty}, @intCast({renderExpr e}))"
  | .wrapCast bits e => s!"@as(u64, @as(u{bits}, @truncate({renderExpr e})))"
  | .safeShiftLeft bits a b =>
    let left := renderExpr a
    let shift := renderExpr b
    s!"(if ({shift} >= {bits}) @as(u64, 0) else @as(u64, @as(u{bits}, @truncate(({left}) << @intCast({shift})))))"
  | .safeShiftRight bits a b =>
    let left := renderExpr a
    let shift := renderExpr b
    s!"(if ({shift} >= {bits}) @as(u64, 0) else @as(u64, @as(u{bits}, @truncate(({left}) >> @intCast({shift})))))"
  | .satAdd bits a b =>
    s!"@as(u64, (@as(u{bits}, @truncate({renderExpr a})) +| @as(u{bits}, @truncate({renderExpr b}))))"
  | .satMul bits a b =>
    s!"@as(u64, (@as(u{bits}, @truncate({renderExpr a})) *| @as(u{bits}, @truncate({renderExpr b}))))"
  | .wrapAdd bits a b =>
    s!"@as(u64, (@as(u{bits}, @truncate({renderExpr a})) +% @as(u{bits}, @truncate({renderExpr b}))))"
  | .wrapSub bits a b =>
    s!"@as(u64, (@as(u{bits}, @truncate({renderExpr a})) -% @as(u{bits}, @truncate({renderExpr b}))))"
  | .wrapMul bits a b =>
    s!"@as(u64, (@as(u{bits}, @truncate({renderExpr a})) *% @as(u{bits}, @truncate({renderExpr b}))))"
  | .castWidth _ dst a =>
    if dst.isFloat then
      s!"@as(u64, @as(u{dst.bits}, @bitCast(@as(f{dst.bits}, @floatFromInt({renderExpr a})))))"
    else
      s!"@as(u64, @as(u{dst.bits}, @truncate({renderExpr a})))"
  | .floatBin kind op a b =>
    let uTy := match kind with | .f32 => "u32" | .f64 => "u64"
    let helper := match kind, op with
      | .f32, .add => "strictF32Add" | .f32, .sub => "strictF32Sub"
      | .f32, .mul => "strictF32Mul" | .f32, .div => "strictF32Div"
      | .f64, .add => "strictF64Add" | .f64, .sub => "strictF64Sub"
      | .f64, .mul => "strictF64Mul" | .f64, .div => "strictF64Div"
    s!"@as(u64, {helper}(@as({uTy}, @truncate({renderExpr a})), @as({uTy}, @truncate({renderExpr b}))))"
  | .call callee args =>
    s!"{callee}({String.intercalate ", " (args.map renderExpr)})"
  | .typedU64 n => s!"@as(u64, {n})"
  | .arrLenU64 n => s!"@as(u64, {n})"
  | .logicAnd a b => s!"(({renderExpr a}) and ({renderExpr b}))"
  | .logicOr a b => s!"(({renderExpr a}) or ({renderExpr b}))"

#guard (renderExpr (.floatBin .f32 .add (.typedU64 0x3f800000) (.typedU64 0x3f800000))) ==
  "@as(u64, strictF32Add(@as(u32, @truncate(@as(u64, 1065353216))), @as(u32, @truncate(@as(u64, 1065353216)))))"

private partial def renderStmts (indent : String) : List ZigStmt → String
  | [] => ""
  | stmt :: rest => renderStmt indent stmt ++ renderStmts indent rest
where
  renderStmt (indent : String) : ZigStmt → String
    | .assign target value => s!"{indent}{renderExpr target} = {renderExpr value};\n"
    | .constDecl name none value => s!"{indent}const {name} = {renderExpr value};\n"
    | .constDecl name (some ty) value => s!"{indent}const {name}: {renderType ty} = {renderExpr value};\n"
    | .varDecl name ty value => s!"{indent}var {name}: {renderType ty} = {renderExpr value};\n"
    | .discardAddress name => s!"{indent}_ = &{name};\n"
    | .return value => s!"{indent}return {renderExpr value};\n"
    | .returnU8 value => s!"{indent}return @intCast({renderExpr value});\n"
    | .breakLabel label value => s!"{indent}break :{label} {renderExpr value};\n"
    | .unreachable => s!"{indent}unreachable;\n"
    | .block body =>
      indent ++ "{\n" ++ renderStmts (indent ++ "    ") body.statements ++ indent ++ "}\n"
    | .ifElse guard yes no =>
      indent ++ "if (" ++ renderExpr guard ++ ") {\n" ++
        renderStmts (indent ++ "    ") yes.statements ++ indent ++ "} else {\n" ++
        renderStmts (indent ++ "    ") no.statements ++ indent ++ "}\n"
    | .whileLoop guard body =>
      indent ++ "while (" ++ renderExpr guard ++ ") {\n" ++
        renderStmts (indent ++ "    ") body.statements ++ indent ++ "}\n"
    | .forRange idxName lo hi body =>
      let hiName := s!"__hi_{idxName}"
      indent ++ "{\n" ++
      indent ++ s!"    {idxName} = {renderExpr lo};\n" ++
      indent ++ s!"    const {hiName}: u64 = {renderExpr hi};\n" ++
      indent ++ s!"    while ({idxName} < {hiName}) \{\n" ++
        renderStmts (indent ++ "        ") body.statements ++
      indent ++ s!"        {idxName} += 1;\n" ++
      indent ++ "    }\n" ++
      indent ++ "}\n"
    | .constLabelledBlock resultName label ty body =>
      indent ++ "const " ++ resultName ++ ": " ++ renderType ty ++ " = " ++ label ++ ": {\n" ++
        renderStmts (indent ++ "    ") body.statements ++ indent ++ "};\n"
    | .indented spaces body => renderStmts (indent ++ String.ofList (List.replicate spaces ' ')) body.statements
    | .arrayInitStores arrayName lengthName elems =>
      let stores := String.join (elems.zipIdx.map fun (e, i) =>
        s!"{indent}{arrayName}[{i}] = {renderExpr e};\n")
      s!"{indent}{stores}{indent}{lengthName} = {elems.length};\n"

def renderZigBlock (indent : String) (block : ZigBlock) : String :=
  renderStmts indent block.statements

def lowerExpr (pfx : String) : ArrExpr → Except String ZigExpr
  | .var id => .ok (localIdent pfx id)
  | .const n => .ok (.u64 n)
  | .arrLen id => .ok (.arrLenU64 s!"{pfx}local_arrlen_{id}")
  | .select (.var a) idx => return .index (arrIdent pfx a) (← lowerExpr pfx idx)
  | .add a b => return .bin .add (← lowerExpr pfx a) (← lowerExpr pfx b)
  | .sub a b => return .bin .subSat (← lowerExpr pfx a) (← lowerExpr pfx b)
  | .min a b => return .min (← lowerExpr pfx a) (← lowerExpr pfx b)
  | .max a b => return .max (← lowerExpr pfx a) (← lowerExpr pfx b)
  | .mulConst c e => return .bin .mul (.typedU64 c) (← lowerExpr pfx e)
  | _ => .error "unsupported array expression in proof MIR lowering"
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; omega

def lowerProp (pfx : String) : ArrProp → Except String ZigExpr
  | .tt => .ok (.bool true)
  | .ff => .ok (.bool false)
  | .eq a b => return .bin .eq (← lowerExpr pfx a) (← lowerExpr pfx b)
  | .ne a b => return .bin .ne (← lowerExpr pfx a) (← lowerExpr pfx b)
  | .le a b => return .bin .le (← lowerExpr pfx a) (← lowerExpr pfx b)
  | .lt a b => return .bin .lt (← lowerExpr pfx a) (← lowerExpr pfx b)
  | .not p => return .not (← lowerProp pfx p)
  | .and p q => return .logicAnd (← lowerProp pfx p) (← lowerProp pfx q)
  | .or p q => return .logicOr (← lowerProp pfx p) (← lowerProp pfx q)
  | _ => .error "unsupported array proposition in runtime branch"

mutual
  def usedLocalIds : ArrFlow → List Nat
    | .ret e => exprLocalIds e
    | .cont | .unreachable => []
    | .bind id e next => id :: exprLocalIds e ++ usedLocalIds next
    | .branch g a b => propLocalIds g ++ usedLocalIds a ++ usedLocalIds b
    | .ifJoin g a b next => propLocalIds g ++ usedLocalIds a ++ usedLocalIds b ++ usedLocalIds next
    | .whileLoop g inv m body ups _ next => propLocalIds g ++ (inv.map propLocalIds).flatten ++ exprLocalIds m ++
        (ups.map fun (id, e) => id :: exprLocalIds e).flatten ++ usedLocalIds body ++ usedLocalIds next
    | .forRange idx lo hi inv body ups _ next => idx :: exprLocalIds lo ++ exprLocalIds hi ++
        (inv.map propLocalIds).flatten ++ (ups.map fun (id, e) => id :: exprLocalIds e).flatten ++
        usedLocalIds body ++ usedLocalIds next
    | .obligations _ next | .assert _ next => usedLocalIds next
    | .arrayInit _ es next => (es.map exprLocalIds).flatten ++ usedLocalIds next
    | .arrayRead dst _ idx next => dst :: exprLocalIds idx ++ usedLocalIds next
    | .arrayWrite _ _ idx val next => exprLocalIds idx ++ exprLocalIds val ++ usedLocalIds next
    | .arraySwap _ _ i j next => exprLocalIds i ++ exprLocalIds j ++ usedLocalIds next
    | .arrayCopy _ _ next => usedLocalIds next
    | .call _ scalarArgs _ resultId _ pres posts body next => resultId ::
        (scalarArgs.map fun (_, e) => exprLocalIds e).flatten ++ (pres.map propLocalIds).flatten ++
        (posts.map propLocalIds).flatten ++ usedLocalIds body ++ usedLocalIds next

  def exprLocalIds : ArrExpr → List Nat
    | .var id => [id]
    | .const _ | .arrLen _ => []
    | .select arr idx => termLocalIds arr ++ exprLocalIds idx
    | .add a b | .sub a b | .min a b | .max a b => exprLocalIds a ++ exprLocalIds b
    | .mulConst _ e => exprLocalIds e

  def termLocalIds : ArrTerm → List Nat
    | .var _ => []
    | .store b i v => termLocalIds b ++ exprLocalIds i ++ exprLocalIds v
    | .swapTerm b i j => termLocalIds b ++ exprLocalIds i ++ exprLocalIds j

  def propLocalIds : ArrProp → List Nat
    | .tt | .ff | .perm _ _ => []
    | .eq a b | .ne a b | .le a b | .lt a b => exprLocalIds a ++ exprLocalIds b
    | .not p => propLocalIds p
    | .and p q | .or p q | .imp p q => propLocalIds p ++ propLocalIds q
    | .forallRange _ lo hi p => exprLocalIds lo ++ exprLocalIds hi ++ propLocalIds p
end

mutual
  def usedArrayIds : ArrFlow → List Nat
    | .ret e => exprArrayIds e
    | .cont | .unreachable => []
    | .bind _ e next => exprArrayIds e ++ usedArrayIds next
    | .branch g a b => propArrayIds g ++ usedArrayIds a ++ usedArrayIds b
    | .ifJoin g a b next => propArrayIds g ++ usedArrayIds a ++ usedArrayIds b ++ usedArrayIds next
    | .whileLoop g inv m body _ arrUps next => propArrayIds g ++ (inv.map propArrayIds).flatten ++
        exprArrayIds m ++ (arrUps.map fun (a, b) => [a,b]).flatten ++ usedArrayIds body ++ usedArrayIds next
    | .forRange _ lo hi inv body _ arrUps next => exprArrayIds lo ++ exprArrayIds hi ++
        (inv.map propArrayIds).flatten ++ (arrUps.map fun (a, b) => [a,b]).flatten ++ usedArrayIds body ++ usedArrayIds next
    | .obligations goals next | .assert goals next => (goals.map propArrayIds).flatten ++ usedArrayIds next
    | .arrayInit id es next => id :: (es.map exprArrayIds).flatten ++ usedArrayIds next
    | .arrayRead _ a i next => a :: exprArrayIds i ++ usedArrayIds next
    | .arrayWrite dst src i v next => dst :: src :: exprArrayIds i ++ exprArrayIds v ++ usedArrayIds next
    | .arraySwap dst src i j next => dst :: src :: exprArrayIds i ++ exprArrayIds j ++ usedArrayIds next
    | .arrayCopy dst src next => dst :: src :: usedArrayIds next
    | .call _ scalarArgs arrayArgs _ outputs pres posts body next =>
        (arrayArgs.map fun (a, b) => [a,b]).flatten ++ (outputs.map fun (a,b) => [a,b]).flatten ++
        (scalarArgs.map fun (_, e) => exprArrayIds e).flatten ++ (pres.map propArrayIds).flatten ++
        (posts.map propArrayIds).flatten ++ usedArrayIds body ++ usedArrayIds next

  def exprArrayIds : ArrExpr → List Nat
    | .var _ | .const _ => []
    | .arrLen a => [a]
    | .select a i => termArrayIds a ++ exprArrayIds i
    | .add a b | .sub a b | .min a b | .max a b => exprArrayIds a ++ exprArrayIds b
    | .mulConst _ e => exprArrayIds e

  def termArrayIds : ArrTerm → List Nat
    | .var a => [a]
    | .store b i v => termArrayIds b ++ exprArrayIds i ++ exprArrayIds v
    | .swapTerm b i j => termArrayIds b ++ exprArrayIds i ++ exprArrayIds j

  def propArrayIds : ArrProp → List Nat
    | .tt | .ff => []
    | .eq a b | .ne a b | .le a b | .lt a b => exprArrayIds a ++ exprArrayIds b
    | .not p => propArrayIds p
    | .and p q | .or p q | .imp p q => propArrayIds p ++ propArrayIds q
    | .forallRange _ lo hi p => exprArrayIds lo ++ exprArrayIds hi ++ propArrayIds p
    | .perm a b => [a,b]
end

private def uniq (xs : List Nat) : List Nat := xs.eraseDups
def assign (name : String) (value : ZigExpr) : ZigStmt := .assign (.ident name) value
def copyArr (pfx : String) (dst src : Nat) : List ZigStmt :=
  [assign (arrName pfx dst) (arrIdent pfx src), assign (lenName pfx dst) (ident (lenName pfx src))]

def lowerArrM (capacity : Nat) (castU8 : Bool) (pfx : String)
    (returnLabel : Option String) : ArrFlow → Except String (List ZigStmt)
  | .ret value => do
    let e ← lowerExpr pfx value
    match returnLabel with
    | some label => pure [.breakLabel label e]
    | none => pure [if castU8 then .returnU8 e else .return e]
  | .cont => .ok []
  | .unreachable => .ok [.unreachable]
  | .bind id value next => do
    let e ← lowerExpr pfx value
    return assign (localName pfx id) e :: (← lowerArrM capacity castU8 pfx returnLabel next)
  | .branch guard yes no => do
    let g ← lowerProp pfx guard
    return [.ifElse g (zblock (← lowerArrM capacity castU8 pfx returnLabel yes))
      (zblock (← lowerArrM capacity castU8 pfx returnLabel no))]
  | .ifJoin guard yes no next => do
    let g ← lowerProp pfx guard
    let branch := .ifElse g (zblock (← lowerArrM capacity castU8 pfx returnLabel yes))
      (zblock (← lowerArrM capacity castU8 pfx returnLabel no))
    return branch :: (← lowerArrM capacity castU8 pfx returnLabel next)
  | .obligations _ next | .assert _ next => lowerArrM capacity castU8 pfx returnLabel next
  | .arrayInit id elems next => do
    let es ← elems.mapM (lowerExpr pfx)
    let head : ZigStmt := .arrayInitStores (arrName pfx id) (lenName pfx id) es
    return head :: (← lowerArrM capacity castU8 pfx returnLabel next)
  | .arrayRead dst arr idx next => do
    let i ← lowerExpr pfx idx
    return assign (localName pfx dst) (.index (arrIdent pfx arr) i) ::
      (← lowerArrM capacity castU8 pfx returnLabel next)
  | .arrayWrite dst src idx val next => do
    let i ← lowerExpr pfx idx
    let v ← lowerExpr pfx val
    return copyArr pfx dst src ++ [.assign (.index (arrIdent pfx dst) i) v] ++
      (← lowerArrM capacity castU8 pfx returnLabel next)
  | .arraySwap dst src i j next => do
    let i ← lowerExpr pfx i
    let j ← lowerExpr pfx j
    let iName := s!"{pfx}__sw_i_{dst}"
    let jName := s!"{pfx}__sw_j_{dst}"
    let tName := s!"{pfx}__sw_t_{dst}"
    let array := arrIdent pfx dst
    let swapBody := zblock [
      .constDecl iName none i,
      .constDecl jName none j,
      .constDecl tName none (.index array (ident iName)),
      .assign (.index array (ident iName)) (.index array (ident jName)),
      .assign (.index array (ident jName)) (ident tName)]
    return copyArr pfx dst src ++ [.block swapBody] ++ (← lowerArrM capacity castU8 pfx returnLabel next)
  | .arrayCopy dst src next =>
    return copyArr pfx dst src ++ (← lowerArrM capacity castU8 pfx returnLabel next)
  | .whileLoop guard _ _ body updates arrUpdates next => do
    let g ← lowerProp pfx guard
    let bodyCode ← lowerArrM capacity castU8 pfx returnLabel body
    let scalarTemps ← updates.mapM fun (id, value) => do
      return .constDecl s!"{pfx}__loop_tmp_{id}" none (← lowerExpr pfx value)
    let scalarAssignments := updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__loop_tmp_{id}")
    let arrayTemps := arrUpdates.flatMap fun (dst, src) => [
      ZigStmt.constDecl s!"{pfx}__loop_arr_{dst}" none (arrIdent pfx src),
      ZigStmt.constDecl s!"{pfx}__loop_len_{dst}" none (ident (lenName pfx src))]
    let arrayAssignments := arrUpdates.flatMap fun (dst, _) => [
      assign (arrName pfx dst) (ident s!"{pfx}__loop_arr_{dst}"),
      assign (lenName pfx dst) (ident s!"{pfx}__loop_len_{dst}")]
    let loop := .whileLoop g (zblock (bodyCode ++ scalarTemps ++ arrayTemps ++ scalarAssignments ++ arrayAssignments))
    return loop :: (← lowerArrM capacity castU8 pfx returnLabel next)
  | .forRange idx lo hi _ body updates arrUpdates next => do
    let lo ← lowerExpr pfx lo
    let hi ← lowerExpr pfx hi
    let bodyCode ← lowerArrM capacity castU8 pfx returnLabel body
    let scalarTemps ← updates.mapM fun (id, value) => do
      return .constDecl s!"{pfx}__loop_tmp_{id}" none (← lowerExpr pfx value)
    let scalarAssignments := updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__loop_tmp_{id}")
    let arrayTemps := arrUpdates.flatMap fun (dst, src) => [
      ZigStmt.constDecl s!"{pfx}__loop_arr_{dst}" none (arrIdent pfx src),
      ZigStmt.constDecl s!"{pfx}__loop_len_{dst}" none (ident (lenName pfx src))]
    let arrayAssignments := arrUpdates.flatMap fun (dst, _) => [
      assign (arrName pfx dst) (ident s!"{pfx}__loop_arr_{dst}"),
      assign (lenName pfx dst) (ident s!"{pfx}__loop_len_{dst}")]
    let header := [assign (localName pfx idx) lo, .constDecl s!"{pfx}__hi_{idx}" none hi]
    let guard := .binBare .lt (localIdent pfx idx) (ident s!"{pfx}__hi_{idx}")
    let increment := assign (localName pfx idx) (.binBare .add (localIdent pfx idx) (.natural 1))
    let loop := .whileLoop guard (zblock (bodyCode ++ scalarTemps ++ arrayTemps ++ scalarAssignments ++ arrayAssignments ++ [increment]))
    return header ++ [loop] ++ (← lowerArrM capacity castU8 pfx returnLabel next)
  | .call callee scalarArgs arrayArgs resultId outputs _ _ body next => do
    let scopeName := s!"{pfx}call_{callee}_{resultId}"
    let bodyPrefix := s!"{scopeName}_"
    let scalarInputs ← scalarArgs.mapM fun (formal, value) => do
      return .constDecl s!"{scopeName}_arg_{formal}" (some .u64) (← lowerExpr pfx value)
    let arrayInputs := arrayArgs.flatMap fun (formal, actual) => [
      .constDecl s!"{scopeName}_array_{formal}" (some (.arrayU64 capacity)) (arrIdent pfx actual),
      .constDecl s!"{scopeName}_len_{formal}" (some .usize) (ident (lenName pfx actual))]
    let callLocals := uniq (usedLocalIds body ++ scalarArgs.map Prod.fst)
    let scalarDecls := callLocals.flatMap fun id => [
      .varDecl (localName bodyPrefix id) .u64 (.natural 0),
      .discardAddress (localName bodyPrefix id)]
    let usedArrays := uniq (usedArrayIds body ++ arrayArgs.map Prod.fst ++ outputs.map Prod.snd)
    let arrayDecls := usedArrays.flatMap fun id => [
      .varDecl (arrName bodyPrefix id) (.arrayU64 capacity) (.ident "undefined"),
      .discardAddress (arrName bodyPrefix id),
      .varDecl (lenName bodyPrefix id) .usize (.natural 0),
      .discardAddress (lenName bodyPrefix id)]
    let scalarInputBinds := scalarArgs.map fun (formal, _) =>
      assign (localName bodyPrefix formal) (ident s!"{scopeName}_arg_{formal}")
    let arrayInputBinds := arrayArgs.flatMap fun (formal, _) => [
      assign (arrName bodyPrefix formal) (ident s!"{scopeName}_array_{formal}"),
      assign (lenName bodyPrefix formal) (ident s!"{scopeName}_len_{formal}")]
    let bodyCode ← lowerArrM capacity castU8 bodyPrefix (some scopeName) body
    let labelBlock : ZigStmt := .constLabelledBlock s!"{scopeName}_result" scopeName .u64 (zblock bodyCode)
    let indentedSetup := .indented 4 (zblock (scalarDecls ++ arrayDecls ++ scalarInputBinds ++ arrayInputBinds))
    let callItems := scalarInputs ++ arrayInputs ++ [indentedSetup, labelBlock]
    let resultCopy := [assign (localName pfx resultId) (ident s!"{scopeName}_result")] ++
      outputs.flatMap fun (dst, src) => [
        assign (arrName pfx dst) (arrIdent bodyPrefix src),
        assign (lenName pfx dst) (ident (lenName bodyPrefix src))]
    return callItems ++ resultCopy ++ (← lowerArrM capacity castU8 pfx returnLabel next)
termination_by flow => sizeOf flow
decreasing_by all_goals simp_wf; omega

def lowerArr (capacity : Nat) (castU8 : Bool) (pfx : String)
    (returnLabel : Option String) (flow : ArrFlow) : Except String ZigBlock := do
  return zblock (← lowerArrM capacity castU8 pfx returnLabel flow)


private def zigGoldenMutations : ArrFlow :=
  .arrayInit 1 [.const 7, .const 9]
    (.arrayRead 2 1 (.const 0)
      (.arrayWrite 3 1 (.const 1) (.var 2)
        (.arraySwap 4 3 (.const 0) (.const 1)
          (.arrayCopy 5 4 (.ret (.select (.var 5) (.const 0)))))))

private def zigGoldenLoops : ArrFlow :=
  .ifJoin (.lt (.var 0) (.const 4))
    (.bind 1 (.const 10) .cont)
    (.bind 1 (.const 20) .cont)
    (.whileLoop (.lt (.var 0) (.const 3)) [] (.var 0)
      (.branch (.eq (.var 0) (.const 1))
        (.bind 2 (.const 8) .cont)
        (.bind 2 (.const 9) .cont))
      [(0, .add (.var 0) (.const 1)), (2, .add (.var 2) (.const 1))]
      [(2, 1)]
      (.forRange 3 (.const 0) (.const 2) []
        (.arrayRead 4 2 (.var 3) .cont)
        [(0, .add (.var 0) (.const 2))]
        [(2, 1)]
        (.ret (.var 0))))

private def zigGoldenCall : ArrFlow :=
  .call "helper" [(0, .const 5)] [(1, 2)] 3 [(4, 1)] [] []
    (.arrayWrite 5 1 (.const 0) (.var 0) (.ret (.var 0)))
    (.ret (.var 3))

private def zigGoldenUnsupported : ArrFlow :=
  .ret (.select (.store (.var 1) (.const 0) (.const 2)) (.const 0))

private def zigGoldenMutationsBytes : ByteArray :=
  (String.intercalate "\n" [
    "        g_arr_1[0] = @as(u64, 7);",
    "    g_arr_1[1] = @as(u64, 9);",
    "    g_local_arrlen_1 = 2;",
    "    g_local_2 = g_arr_1[@as(u64, 0)];",
    "    g_arr_3 = g_arr_1;",
    "    g_local_arrlen_3 = g_local_arrlen_1;",
    "    g_arr_3[@as(u64, 1)] = g_local_2;",
    "    g_arr_4 = g_arr_3;",
    "    g_local_arrlen_4 = g_local_arrlen_3;",
    "    {",
    "        const g___sw_i_4 = @as(u64, 0);",
    "        const g___sw_j_4 = @as(u64, 1);",
    "        const g___sw_t_4 = g_arr_4[g___sw_i_4];",
    "        g_arr_4[g___sw_i_4] = g_arr_4[g___sw_j_4];",
    "        g_arr_4[g___sw_j_4] = g___sw_t_4;",
    "    }",
    "    g_arr_5 = g_arr_4;",
    "    g_local_arrlen_5 = g_local_arrlen_4;",
    "    return g_arr_5[@as(u64, 0)];"
  ] ++ "\n").toUTF8

private def zigGoldenLoopsBytes : ByteArray :=
  (String.intercalate "\n" [
    "    if ((g_local_0 < @as(u64, 4))) {",
    "        g_local_1 = @as(u64, 10);",
    "    } else {",
    "        g_local_1 = @as(u64, 20);",
    "    }",
    "    while ((g_local_0 < @as(u64, 3))) {",
    "        if ((g_local_0 == @as(u64, 1))) {",
    "            g_local_2 = @as(u64, 8);",
    "        } else {",
    "            g_local_2 = @as(u64, 9);",
    "        }",
    "        const g___loop_tmp_0 = (g_local_0 + @as(u64, 1));",
    "        const g___loop_tmp_2 = (g_local_2 + @as(u64, 1));",
    "        const g___loop_arr_2 = g_arr_1;",
    "        const g___loop_len_2 = g_local_arrlen_1;",
    "        g_local_0 = g___loop_tmp_0;",
    "        g_local_2 = g___loop_tmp_2;",
    "        g_arr_2 = g___loop_arr_2;",
    "        g_local_arrlen_2 = g___loop_len_2;",
    "    }",
    "    g_local_3 = @as(u64, 0);",
    "    const g___hi_3 = @as(u64, 2);",
    "    while (g_local_3 < g___hi_3) {",
    "        g_local_4 = g_arr_2[g_local_3];",
    "        const g___loop_tmp_0 = (g_local_0 + @as(u64, 2));",
    "        const g___loop_arr_2 = g_arr_1;",
    "        const g___loop_len_2 = g_local_arrlen_1;",
    "        g_local_0 = g___loop_tmp_0;",
    "        g_arr_2 = g___loop_arr_2;",
    "        g_local_arrlen_2 = g___loop_len_2;",
    "        g_local_3 = g_local_3 + 1;",
    "    }",
    "    return g_local_0;"
  ] ++ "\n").toUTF8

private def zigGoldenCallBytes : ByteArray :=
  (String.intercalate "\n" [
    "    const g_call_helper_3_arg_0: u64 = @as(u64, 5);",
    "    const g_call_helper_3_array_1: [4]u64 = g_arr_2;",
    "    const g_call_helper_3_len_1: usize = g_local_arrlen_2;",
    "        var g_call_helper_3_local_0: u64 = 0;",
    "        _ = &g_call_helper_3_local_0;",
    "        var g_call_helper_3_arr_5: [4]u64 = undefined;",
    "        _ = &g_call_helper_3_arr_5;",
    "        var g_call_helper_3_local_arrlen_5: usize = 0;",
    "        _ = &g_call_helper_3_local_arrlen_5;",
    "        var g_call_helper_3_arr_1: [4]u64 = undefined;",
    "        _ = &g_call_helper_3_arr_1;",
    "        var g_call_helper_3_local_arrlen_1: usize = 0;",
    "        _ = &g_call_helper_3_local_arrlen_1;",
    "        g_call_helper_3_local_0 = g_call_helper_3_arg_0;",
    "        g_call_helper_3_arr_1 = g_call_helper_3_array_1;",
    "        g_call_helper_3_local_arrlen_1 = g_call_helper_3_len_1;",
    "    const g_call_helper_3_result: u64 = g_call_helper_3: {",
    "        g_call_helper_3_arr_5 = g_call_helper_3_arr_1;",
    "        g_call_helper_3_local_arrlen_5 = g_call_helper_3_local_arrlen_1;",
    "        g_call_helper_3_arr_5[@as(u64, 0)] = g_call_helper_3_local_0;",
    "        break :g_call_helper_3 g_call_helper_3_local_0;",
    "    };",
    "    g_local_3 = g_call_helper_3_result;",
    "    g_arr_4 = g_call_helper_3_arr_1;",
    "    g_local_arrlen_4 = g_call_helper_3_local_arrlen_1;",
    "    return g_local_3;"
  ] ++ "\n").toUTF8

#guard match lowerArr 4 false "g_" none zigGoldenMutations with
  | .ok code => (renderZigBlock "    " code).toUTF8.data == zigGoldenMutationsBytes.data
  | .error _ => false
#guard match lowerArr 4 false "g_" none zigGoldenLoops with
  | .ok code => (renderZigBlock "    " code).toUTF8.data == zigGoldenLoopsBytes.data
  | .error _ => false
#guard match lowerArr 4 false "g_" none zigGoldenCall with
  | .ok code => (renderZigBlock "    " code).toUTF8.data == zigGoldenCallBytes.data
  | .error _ => false
#guard match lowerArr 4 false "g_" none zigGoldenUnsupported with
  | .error message => message == "unsupported array expression in proof MIR lowering"
  | .ok _ => false

/-! ## Scalar Flow Lowering (`lowerFlow`) -/

def lowerFlowExpr (pfx : String) : LawAutoProver.LawExpr → Except String ZigExpr
  | .var id => .ok (localIdent pfx id)
  | .const n => .ok (.u64 n)
  | .add a b => return .bin .add (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .sub a b => return .bin .subSat (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .min (.add a b) (.const cap) | .min (.const cap) (.add a b) => do
    let bits := Nat.log2 (cap + 1)
    if cap == 2 ^ bits - 1 then
      return .satAdd bits (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
    else
      return .min (← lowerFlowExpr pfx (.add a b)) (.u64 cap)
  | .min (.mul a b) (.const cap) | .min (.const cap) (.mul a b) => do
    let bits := Nat.log2 (cap + 1)
    if cap == 2 ^ bits - 1 then
      return .satMul bits (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
    else
      return .min (← lowerFlowExpr pfx (.mul a b)) (.u64 cap)
  | .min a b => return .min (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .max a b => return .max (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .mulConst c e => return .bin .mul (.u64 c) (← lowerFlowExpr pfx e)
  | .mul a b => return .bin .mul (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .div a b => return .bin .div (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .mod a b => return .bin .mod (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .bitAnd a b => return .bin .bitAnd (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .bitOr a b => return .bin .bitOr (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .bitXor a b => return .bin .bitXor (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .shiftLeft a b => return .bin .shiftLeft (← lowerFlowExpr pfx a) (.intCast .usize (← lowerFlowExpr pfx b))
  | .shiftRight a b => return .bin .shiftRight (← lowerFlowExpr pfx a) (.intCast .usize (← lowerFlowExpr pfx b))
  | .wrap bits (.shiftLeft lhs amount) =>
    return .safeShiftLeft bits (← lowerFlowExpr pfx lhs) (← lowerFlowExpr pfx amount)
  | .wrap bits (.shiftRight lhs amount) =>
    return .safeShiftRight bits (← lowerFlowExpr pfx lhs) (← lowerFlowExpr pfx amount)
  | .wrap bits (.sub (.add lhs (.const modulus)) rhs) => do
    if modulus != 2 ^ bits then
      return .wrapCast bits (← lowerFlowExpr pfx (.sub (.add lhs (.const modulus)) rhs))
    return .wrapSub bits (← lowerFlowExpr pfx lhs) (← lowerFlowExpr pfx rhs)
  | .wrap bits (.add a b) =>
    return .wrapAdd bits (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .wrap bits (.mul a b) =>
    return .wrapMul bits (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .wrap bits e =>
    return .wrapCast bits (← lowerFlowExpr pfx e)
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; omega

def lowerFlowProp (pfx : String) : LawAutoProver.LawProp → Except String ZigExpr
  | .tt => .ok (.bool true)
  | .ff => .ok (.bool false)
  | .eq a b => return .bin .eq (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .ne a b => return .bin .ne (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .le a b => return .bin .le (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .lt a b => return .bin .lt (← lowerFlowExpr pfx a) (← lowerFlowExpr pfx b)
  | .not p => return .not (← lowerFlowProp pfx p)
  | .and p q => return .logicAnd (← lowerFlowProp pfx p) (← lowerFlowProp pfx q)
  | .or p q => return .logicOr (← lowerFlowProp pfx p) (← lowerFlowProp pfx q)
  | .imp _ _ => .error "implication is unsupported as a runtime branch condition"

def lowerFlowTemps (pfx : String) :
    List (Nat × LawAutoProver.LawExpr) → Except String (List ZigStmt)
  | [] => .ok []
  | (id, value) :: rest => do
    let e ← lowerFlowExpr pfx value
    return ZigStmt.constDecl s!"{pfx}__u_{id}" (some .u64) e :: (← lowerFlowTemps pfx rest)

def lowerFlowM (castU8 : Bool) (pfx : String) (returnLabel : Option String) :
    Flow → Except String (List ZigStmt)
  | .ret value => do
    let e ← lowerFlowExpr pfx value
    match returnLabel with
    | some label => pure [.breakLabel label e]
    | none => pure [if castU8 then .returnU8 e else .return e]
  | .cont => .ok []
  | .unreachable _ => .ok [.unreachable]
  | .bind id value next => do
    let e ← lowerFlowExpr pfx value
    return assign (localName pfx id) e :: (← lowerFlowM castU8 pfx returnLabel next)
  | .castWidth id src dst value next => do
    let e ← lowerFlowExpr pfx value
    return assign (localName pfx id) (.castWidth src dst e) :: (← lowerFlowM castU8 pfx returnLabel next)
  | .floatBin id kind op lhs rhs next => do
    let l ← lowerFlowExpr pfx lhs
    let r ← lowerFlowExpr pfx rhs
    return assign (localName pfx id) (.floatBin kind op l r) :: (← lowerFlowM castU8 pfx returnLabel next)
  | .callBind id callee args next => do
    let argExprs ← args.mapM (lowerFlowExpr pfx)
    return assign (localName pfx id) (.call s!"fn_{callee}" argExprs) ::
      (← lowerFlowM castU8 pfx returnLabel next)
  | .branch guard yes no => do
    let g ← lowerFlowProp pfx guard
    return [.ifElse g (zblock (← lowerFlowM castU8 pfx returnLabel yes))
      (zblock (← lowerFlowM castU8 pfx returnLabel no))]
  | .ifJoin guard yes no next => do
    let g ← lowerFlowProp pfx guard
    let branch := .ifElse g (zblock (← lowerFlowM castU8 pfx returnLabel yes))
      (zblock (← lowerFlowM castU8 pfx returnLabel no))
    return branch :: (← lowerFlowM castU8 pfx returnLabel next)
  | .whileLoop guard _ _ _ body updates next => do
    let g ← lowerFlowProp pfx guard
    let bodyCode ← lowerFlowM castU8 pfx returnLabel body
    let scalarTemps ← lowerFlowTemps pfx updates
    let scalarAssigns := updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")
    let updStmts := if updates.isEmpty then [] else [.block (zblock (scalarTemps ++ scalarAssigns))]
    return .whileLoop g (zblock (bodyCode ++ updStmts)) :: (← lowerFlowM castU8 pfx returnLabel next)
  | .whileUnmeasured guard _ _ body updates next => do
    let g ← lowerFlowProp pfx guard
    let bodyCode ← lowerFlowM castU8 pfx returnLabel body
    let scalarTemps ← lowerFlowTemps pfx updates
    let scalarAssigns := updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")
    let updStmts := if updates.isEmpty then [] else [.block (zblock (scalarTemps ++ scalarAssigns))]
    return .whileLoop g (zblock (bodyCode ++ updStmts)) :: (← lowerFlowM castU8 pfx returnLabel next)
  | .forRange idx lo hi _ _ body updates next => do
    let loE ← lowerFlowExpr pfx lo
    let hiE ← lowerFlowExpr pfx hi
    let bodyCode ← lowerFlowM castU8 pfx returnLabel body
    let scalarTemps ← lowerFlowTemps pfx updates
    let scalarAssigns := updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")
    let updStmts := if updates.isEmpty then [] else [.block (zblock (scalarTemps ++ scalarAssigns))]
    return [.forRange (localName pfx idx) loE hiE (zblock (bodyCode ++ updStmts))] ++
      (← lowerFlowM castU8 pfx returnLabel next)
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next =>
    lowerFlowM castU8 pfx returnLabel next
termination_by flow => sizeOf flow
decreasing_by all_goals simp_wf; omega

def lowerFlow (castU8 : Bool) (pfx : String) (returnLabel : Option String)
    (flow : Flow) : Except String ZigBlock := do
  return zblock (← lowerFlowM castU8 pfx returnLabel flow)

private def zigGoldenHelperIds : ArrFlow :=
  .call "ids" [(4, .var 17)] [(6, 31)] 22 [(32, 6)] [] []
    (.arrayRead 29 6 (.var 17) (.bind 30 (.var 29) (.ret (.var 30))))
    (.ret (.var 22))

#guard (usedLocalIds zigGoldenHelperIds).contains 17
#guard (usedLocalIds zigGoldenHelperIds).contains 29
#guard (usedLocalIds zigGoldenHelperIds).contains 30
#guard (usedArrayIds zigGoldenHelperIds).contains 6
#guard (usedArrayIds zigGoldenHelperIds).contains 31
#guard (usedArrayIds zigGoldenHelperIds).contains 32

/-! ## Independent value semantics for the ZigLite expression AST

This interpreter is a mathematical specification of the generated AST. It does
not inspect rendered Zig text or use the lowering procedure to define values.
The correspondence below is the scalar expression part of the lowering gate.
-/

structure ZigLiteState where
  scalars : String → Nat
  arrays : String → ArrVal
  fns : String → List Nat → Nat := fun _ _ => 0

private def evalZigBin (op : ZigBinOp) (a b : Nat) : Nat :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .subSat => a - b
  | .addSat => a + b
  | .mulSat => a * b
  | .mul => a * b
  | .addWrap => a + b
  | .subWrap => a - b
  | .mulWrap => a * b
  | .div => a / b
  | .mod => a % b
  | .bitAnd => a &&& b
  | .bitOr => a ||| b
  | .bitXor => a ^^^ b
  | .shiftLeft => a <<< b
  | .shiftRight => a >>> b
  | .eq => if a = b then 1 else 0
  | .ne => if a ≠ b then 1 else 0
  | .le => if a ≤ b then 1 else 0
  | .lt => if a < b then 1 else 0
  | .and => if a ≠ 0 && b ≠ 0 then 1 else 0
  | .or => if a ≠ 0 || b ≠ 0 then 1 else 0

def evalZigLiteExpr (st : ZigLiteState) : ZigExpr → Nat
  | .ident name => st.scalars name
  | .natural n | .u64 n | .typedU64 n | .typedLit _ n => n
  | .bool b => if b then 1 else 0
  | .not e => if evalZigLiteExpr st e = 0 then 1 else 0
  | .index arr idx => (st.arrays (match arr with
      | .ident name => name
      | _ => "")).data (evalZigLiteExpr st idx)
  | .bin op a b | .binBare op a b =>
      evalZigBin op (evalZigLiteExpr st a) (evalZigLiteExpr st b)
  | .min a b => min (evalZigLiteExpr st a) (evalZigLiteExpr st b)
  | .max a b => max (evalZigLiteExpr st a) (evalZigLiteExpr st b)
  | .castU64 e | .cast _ e | .intCast _ e => evalZigLiteExpr st e
  | .truncate ty e => evalZigLiteExpr st e % 2 ^ ty.bits
  | .wrapCast bits e => evalZigLiteExpr st e % 2 ^ bits
  | .safeShiftLeft bits a b =>
      let shift := evalZigLiteExpr st b
      if shift ≥ bits then 0 else (evalZigLiteExpr st a <<< shift) % 2 ^ bits
  | .safeShiftRight bits a b =>
      let shift := evalZigLiteExpr st b
      if shift ≥ bits then 0 else (evalZigLiteExpr st a >>> shift) % 2 ^ bits
  | .satAdd bits a b => min (evalZigLiteExpr st a + evalZigLiteExpr st b) (2 ^ bits - 1)
  | .satMul bits a b => min (evalZigLiteExpr st a * evalZigLiteExpr st b) (2 ^ bits - 1)
  | .wrapAdd bits a b => (evalZigLiteExpr st a + evalZigLiteExpr st b) % 2 ^ bits
  | .wrapSub bits a b =>
      ((evalZigLiteExpr st a % 2 ^ bits) + 2 ^ bits - (evalZigLiteExpr st b % 2 ^ bits)) % 2 ^ bits
  | .wrapMul bits a b => (evalZigLiteExpr st a * evalZigLiteExpr st b) % 2 ^ bits
  | .castWidth src dst a => PointLaws.castWidthValue src dst (evalZigLiteExpr st a)
  | .floatBin kind op a b => PointLaws.floatBinValue kind op (evalZigLiteExpr st a) (evalZigLiteExpr st b)
  | .call callee args => st.fns callee (evalZigLiteExprList st args)
  | .arrLenU64 name => st.scalars name
  | .logicAnd a b =>
      if evalZigLiteExpr st a ≠ 0 && evalZigLiteExpr st b ≠ 0 then 1 else 0
  | .logicOr a b =>
      if evalZigLiteExpr st a ≠ 0 || evalZigLiteExpr st b ≠ 0 then 1 else 0
where
  evalZigLiteExprList (st : ZigLiteState) : List ZigExpr → List Nat
    | [] => []
    | x :: xs => evalZigLiteExpr st x :: evalZigLiteExprList st xs

def ZigLiteState.Agrees (pfx : String) (source : ArrState) (target : ZigLiteState) : Prop :=
  (∀ id, target.scalars (localName pfx id) = source.1 id) ∧
  (∀ id, target.arrays (arrName pfx id) = source.2 id) ∧
  (∀ id, target.scalars (lenName pfx id) = (source.2 id).len)

theorem lowerExpr_correct (pfx : String) (source : ArrState) (target : ZigLiteState)
    (hAgree : target.Agrees pfx source) (e : ArrExpr) (out : ZigExpr)
    (hLower : lowerExpr pfx e = .ok out) :
    evalZigLiteExpr target out = e.eval source := by
  refine (ArrExpr.rec
    (motive_1 := fun _ => True)
    (motive_2 := fun e => ∀ out, lowerExpr pfx e = .ok out →
      evalZigLiteExpr target out = e.eval source)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e out hLower)
  · intro id; trivial
  · intro base idx val ihBase ihIdx ihVal; trivial
  · intro base i j ihBase ihI ihJ; trivial
  · intro id out hLower
    simp [lowerExpr] at hLower
    subst out
    exact hAgree.1 id
  · intro n out hLower
    simp [lowerExpr] at hLower
    subst out
    rfl
  · intro id out hLower
    simp [lowerExpr] at hLower
    subst out
    exact hAgree.2.2 id
  · intro term idx _ ih out hLower
    cases term with
    | var id =>
      simp only [lowerExpr] at hLower
      cases hIdx : lowerExpr pfx idx with
      | error msg => simp [hIdx] at hLower; contradiction
      | ok idxOut =>
        simp only [hIdx] at hLower
        injection hLower with hout
        subst out
        simp [evalZigLiteExpr, ArrExpr.eval, ArrTerm.eval, arrIdent, arrName, ident]
        rw [ih idxOut hIdx]
        exact congrArg (fun a : ArrVal => a.data (idx.eval source)) (hAgree.2.1 id)
    | store base i v => simp [lowerExpr] at hLower
    | swapTerm base i j => simp [lowerExpr] at hLower
  · intro a b ihA ihB out hLower
    simp [lowerExpr] at hLower
    cases ha : lowerExpr pfx a with
    | error msg => simp [ha] at hLower; contradiction
    | ok ao =>
      cases hb : lowerExpr pfx b with
      | error msg => simp [ha, hb] at hLower; contradiction
      | ok bo =>
        simp only [ha, hb] at hLower
        injection hLower with hout
        subst out
        simp [evalZigLiteExpr, evalZigBin, ArrExpr.eval, ihA ao ha, ihB bo hb]
  · intro a b ihA ihB out hLower
    simp [lowerExpr] at hLower
    cases ha : lowerExpr pfx a with
    | error msg => simp [ha] at hLower; contradiction
    | ok ao =>
      cases hb : lowerExpr pfx b with
      | error msg => simp [ha, hb] at hLower; contradiction
      | ok bo =>
        simp only [ha, hb] at hLower
        injection hLower with hout
        subst out
        simp [evalZigLiteExpr, evalZigBin, ArrExpr.eval, ihA ao ha, ihB bo hb]
  · intro c e ih out hLower
    simp [lowerExpr] at hLower
    cases he : lowerExpr pfx e with
    | error msg => simp [he] at hLower; contradiction
    | ok eo =>
      simp only [he] at hLower
      injection hLower with hout
      subst out
      simp [evalZigLiteExpr, evalZigBin, ArrExpr.eval, ih eo he]
  · intro a b ihA ihB out hLower
    simp [lowerExpr] at hLower
    cases ha : lowerExpr pfx a with
    | error msg => simp [ha] at hLower; contradiction
    | ok ao =>
      cases hb : lowerExpr pfx b with
      | error msg => simp [ha, hb] at hLower; contradiction
      | ok bo =>
        simp only [ha, hb] at hLower
        injection hLower with hout
        subst out
        simp [evalZigLiteExpr, ArrExpr.eval, ihA ao ha, ihB bo hb]

  · intro a b ihA ihB out hLower
    simp [lowerExpr] at hLower
    cases ha : lowerExpr pfx a with
    | error msg => simp [ha] at hLower; contradiction
    | ok ao =>
      cases hb : lowerExpr pfx b with
      | error msg => simp [ha, hb] at hLower; contradiction
      | ok bo =>
        simp only [ha, hb] at hLower
        injection hLower with hout
        subst out
        simp [evalZigLiteExpr, ArrExpr.eval, ihA ao ha, ihB bo hb]

def ZigLiteState.setScalar (st : ZigLiteState) (name : String) (value : Nat) : ZigLiteState :=
  { st with scalars := fun key => if key = name then value else st.scalars key }

def ZigLiteState.setArray (st : ZigLiteState) (name : String) (value : ArrVal) : ZigLiteState :=
  { st with arrays := fun key => if key = name then value else st.arrays key }

def ZigLiteState.initializeArray (st : ZigLiteState) (name : String) (values : List Nat) : ZigLiteState :=
  let value : ArrVal := { len := values.length, data := fun i => values[i]?.getD 0 }
  st.setArray name value

inductive ZigLiteControl where
  | normal
  | returned (value : Nat)
  | broken (label : String) (value : Nat)
  deriving DecidableEq

/-! Big-step semantics for the syntax tree consumed by the ZigLite renderer.
    This relation is independent of `lowerArrM` and the rendered byte strings. -/
mutual
  inductive ZigLiteBlockExec : ZigLiteState → ZigBlock → ZigLiteState → ZigLiteControl → Prop where
    | nil (st : ZigLiteState) : ZigLiteBlockExec st (zblock []) st .normal
    | stop {st mid body rest c} :
        ZigLiteStmtExec st body mid c → c ≠ .normal →
        ZigLiteBlockExec st (zblock (body :: rest)) mid c
    | continue {st mid out body rest c} :
        ZigLiteStmtExec st body mid .normal →
        ZigLiteBlockExec mid (zblock rest) out c →
        ZigLiteBlockExec st (zblock (body :: rest)) out c

  inductive ZigLiteStmtExec : ZigLiteState → ZigStmt → ZigLiteState → ZigLiteControl → Prop where
    | assignScalar {st name value} :
        ZigLiteStmtExec st (.assign (.ident name) value)
          (st.setScalar name (evalZigLiteExpr st value)) .normal
    | assignArray {st dst src} :
        ZigLiteStmtExec st (.assign (.ident dst) (.ident src))
          (st.setArray dst (st.arrays src)) .normal
    | assignArrayElem {st idx value name} :
        ZigLiteStmtExec st (.assign (.index (.ident name) idx) value)
          (st.setArray name ((st.arrays name).write (evalZigLiteExpr st idx)
            (evalZigLiteExpr st value))) .normal
    | constDecl {st name ty value} :
        ZigLiteStmtExec st (.constDecl name ty value)
          (st.setScalar name (evalZigLiteExpr st value)) .normal
    | constDeclArray {st name ty src} :
        ZigLiteStmtExec st (.constDecl name ty (.ident src))
          (st.setArray name (st.arrays src)) .normal
    | varDecl {st name ty value} :
        ZigLiteStmtExec st (.varDecl name ty value)
          (st.setScalar name (evalZigLiteExpr st value)) .normal
    | discardAddress (st : ZigLiteState) (name : String) :
        ZigLiteStmtExec st (.discardAddress name) st .normal
    | returnValue {st value} :
        ZigLiteStmtExec st (.return value) st (.returned (evalZigLiteExpr st value))
    | returnU8 {st value} (hByte : evalZigLiteExpr st value < 256) :
        ZigLiteStmtExec st (.returnU8 value) st (.returned (evalZigLiteExpr st value))
    | breakLabel {st label value} :
        ZigLiteStmtExec st (.breakLabel label value) st (.broken label (evalZigLiteExpr st value))
    | block {st body mid c} :
        ZigLiteBlockExec st body mid c → ZigLiteStmtExec st (.block body) mid c
    | ifYes {st guard yes no out c} (hGuard : evalZigLiteExpr st guard ≠ 0) :
        ZigLiteBlockExec st yes out c → ZigLiteStmtExec st (.ifElse guard yes no) out c
    | ifNo {st guard yes no out c} (hGuard : evalZigLiteExpr st guard = 0) :
        ZigLiteBlockExec st no out c → ZigLiteStmtExec st (.ifElse guard yes no) out c
    | whileFalse {st guard body} (hGuard : evalZigLiteExpr st guard = 0) :
        ZigLiteStmtExec st (.whileLoop guard body) st .normal
    | whileTrue {st guard body mid out c} (hGuard : evalZigLiteExpr st guard ≠ 0) :
        ZigLiteBlockExec st body mid .normal →
        ZigLiteStmtExec mid (.whileLoop guard body) out c →
        ZigLiteStmtExec st (.whileLoop guard body) out c
    | whileExit {st guard body mid c} (hGuard : evalZigLiteExpr st guard ≠ 0) :
        ZigLiteBlockExec st body mid c → c ≠ .normal →
        ZigLiteStmtExec st (.whileLoop guard body) mid c
    | forRange {st idxName lo hi body mid c} :
        ZigLiteBlockExec (st.setScalar idxName (evalZigLiteExpr st lo))
          (zblock [.constDecl s!"__hi_{idxName}" none hi,
            .whileLoop (.binBare .lt (.ident idxName) (.ident s!"__hi_{idxName}"))
              (zblock (body.statements ++ [.assign (.ident idxName) (.binBare .add (.ident idxName) (.natural 1))]))])
          mid c →
        ZigLiteStmtExec st (.forRange idxName lo hi body) mid c
    | labelledBreak {st result label ty body mid value} :
        ZigLiteBlockExec st body mid (.broken label value) →
        ZigLiteStmtExec st (.constLabelledBlock result label ty body)
          (mid.setScalar result value) .normal
    | labelledReturn {st result label ty body mid value} :
        ZigLiteBlockExec st body mid (.returned value) →
        ZigLiteStmtExec st (.constLabelledBlock result label ty body) mid (.returned value)
    | labelledOuterBreak {st result label ty body mid other value} :
        ZigLiteBlockExec st body mid (.broken other value) →
        other ≠ label →
        ZigLiteStmtExec st (.constLabelledBlock result label ty body) mid (.broken other value)
    | indented {st spaces body out c} :
        ZigLiteBlockExec st body out c → ZigLiteStmtExec st (.indented spaces body) out c
    | arrayInitStores {st arrayName lengthName elems} :
        ZigLiteStmtExec st (.arrayInitStores arrayName lengthName elems)
          (ZigLiteState.setScalar
            (st.initializeArray arrayName (elems.map (evalZigLiteExpr st)))
            lengthName elems.length) .normal
end

theorem lowerArr_return_preserves (capacity : Nat) (castU8 : Bool) (pfx : String)
    (source : ArrState) (target : ZigLiteState) (e : ArrExpr) (out : ZigExpr)
    (hAgree : target.Agrees pfx source)
    (hLower : lowerExpr pfx e = .ok out)
    (hByte : evalZigLiteExpr target out < 256) :
    ∃ code, lowerArrM capacity castU8 pfx none (.ret e) = .ok code ∧
      ZigLiteBlockExec target (zblock code) target (.returned (e.eval source)) := by
  have hExpr := lowerExpr_correct pfx source target hAgree e out hLower
  cases castU8 with
  | false =>
      refine ⟨[.return out], ?_, ?_⟩
      · simp [lowerArrM, hLower]
        rfl
      · have hStmt : ZigLiteStmtExec target (.return out) target
            (.returned (e.eval source)) := by
          simpa [hExpr] using (ZigLiteStmtExec.returnValue (st := target) (value := out))
        exact ZigLiteBlockExec.stop hStmt (by intro h; cases h)
  | true =>
      refine ⟨[.returnU8 out], ?_, ?_⟩
      · simp [lowerArrM, hLower]
        rfl
      · have hStmt : ZigLiteStmtExec target (.returnU8 out) target
            (.returned (e.eval source)) := by
          simpa [hExpr] using (ZigLiteStmtExec.returnU8 (st := target) (value := out) hByte)
        exact ZigLiteBlockExec.stop hStmt (by intro h; cases h)

theorem lowerArr_bind_executes_assignment (capacity : Nat) (castU8 : Bool) (pfx : String)
    (target : ZigLiteState) (id : Nat) (e : ArrExpr) (out : ZigExpr)
    (hLower : lowerExpr pfx e = .ok out) :
    ∃ code, lowerArrM capacity castU8 pfx none (.bind id e .cont) = .ok code ∧
      ZigLiteStmtExec target (.assign (.ident (localName pfx id)) out)
        (target.setScalar (localName pfx id) (evalZigLiteExpr target out)) .normal := by
  refine ⟨[assign (localName pfx id) out], ?_, ?_⟩
  · simp [lowerArrM, hLower]
    rfl
  · exact ZigLiteStmtExec.assignScalar

theorem lowerProp_correct (pfx : String) (source : ArrState) (target : ZigLiteState)
    (hAgree : target.Agrees pfx source) (p : ArrProp) (out : ZigExpr)
    (hLower : lowerProp pfx p = .ok out) :
    (evalZigLiteExpr target out ≠ 0 ↔ p.evalBool source = true) := by
  induction p generalizing out with
  | tt =>
    simp [lowerProp] at hLower; subst out
    simp [evalZigLiteExpr, ArrProp.evalBool]
  | ff =>
    simp [lowerProp] at hLower; subst out
    simp [evalZigLiteExpr, ArrProp.evalBool]
  | eq a b =>
    cases ha : lowerExpr pfx a with
    | error _ => simp [lowerProp, ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerExpr pfx b with
      | error _ => simp [lowerProp, ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [lowerProp, ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have hae := lowerExpr_correct pfx source target hAgree a ao ha
        have hbe := lowerExpr_correct pfx source target hAgree b bo hb
        simp [evalZigLiteExpr, evalZigBin, ArrProp.evalBool, hae, hbe]
  | ne a b =>
    cases ha : lowerExpr pfx a with
    | error _ => simp [lowerProp, ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerExpr pfx b with
      | error _ => simp [lowerProp, ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [lowerProp, ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have hae := lowerExpr_correct pfx source target hAgree a ao ha
        have hbe := lowerExpr_correct pfx source target hAgree b bo hb
        simp [evalZigLiteExpr, evalZigBin, ArrProp.evalBool, hae, hbe]
  | le a b =>
    cases ha : lowerExpr pfx a with
    | error _ => simp [lowerProp, ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerExpr pfx b with
      | error _ => simp [lowerProp, ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [lowerProp, ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have hae := lowerExpr_correct pfx source target hAgree a ao ha
        have hbe := lowerExpr_correct pfx source target hAgree b bo hb
        simp [evalZigLiteExpr, evalZigBin, ArrProp.evalBool, hae, hbe]
  | lt a b =>
    cases ha : lowerExpr pfx a with
    | error _ => simp [lowerProp, ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerExpr pfx b with
      | error _ => simp [lowerProp, ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [lowerProp, ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have hae := lowerExpr_correct pfx source target hAgree a ao ha
        have hbe := lowerExpr_correct pfx source target hAgree b bo hb
        simp [evalZigLiteExpr, evalZigBin, ArrProp.evalBool, hae, hbe]
  | not p ih =>
    cases hp : lowerProp pfx p with
    | error _ => simp [lowerProp, hp, Functor.map, Except.map] at hLower
    | ok po =>
      simp only [lowerProp, hp] at hLower
      injection hLower with hout
      subst out
      have ihp := ih po hp
      simp only [evalZigLiteExpr, ArrProp.evalBool]
      constructor
      · intro h
        have h0 : evalZigLiteExpr target po = 0 := by
          by_cases hne : evalZigLiteExpr target po = 0
          · exact hne
          · simp [hne] at h
        have hpf : p.evalBool source ≠ true := fun ht => (ihp.mpr ht) h0
        cases hpb : p.evalBool source <;> simp_all
      · intro h
        have hpf : p.evalBool source = false := by
          cases hpb : p.evalBool source <;> simp_all
        have h0 : evalZigLiteExpr target po = 0 := by
          by_cases hne : evalZigLiteExpr target po = 0
          · exact hne
          · have := ihp.mp hne
            rw [hpf] at this; cases this
        simp [h0]
  | and p q ihp ihq =>
    cases hp : lowerProp pfx p with
    | error _ => simp [lowerProp, hp, bind, Except.bind] at hLower
    | ok po =>
      cases hq : lowerProp pfx q with
      | error _ => simp [lowerProp, hp, hq, bind, Except.bind] at hLower
      | ok qo =>
        simp only [lowerProp, hp, hq, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have hp' := ihp po hp
        have hq' := ihq qo hq
        simp only [evalZigLiteExpr, ArrProp.evalBool]
        constructor
        · intro h
          by_cases h1 : evalZigLiteExpr target po = 0
          · simp [h1] at h
          · by_cases h2 : evalZigLiteExpr target qo = 0
            · simp [h1, h2] at h
            · simp [hp'.mp h1, hq'.mp h2]
        · intro h
          simp only [Bool.and_eq_true] at h
          simp [hp'.mpr h.1, hq'.mpr h.2]
  | or p q ihp ihq =>
    cases hp : lowerProp pfx p with
    | error _ => simp [lowerProp, hp, bind, Except.bind] at hLower
    | ok po =>
      cases hq : lowerProp pfx q with
      | error _ => simp [lowerProp, hp, hq, bind, Except.bind] at hLower
      | ok qo =>
        simp only [lowerProp, hp, hq, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have hp' := ihp po hp
        have hq' := ihq qo hq
        simp only [evalZigLiteExpr, ArrProp.evalBool]
        constructor
        · intro h
          by_cases h1 : evalZigLiteExpr target po = 0
          · by_cases h2 : evalZigLiteExpr target qo = 0
            · simp [h1, h2] at h
            · simp [hq'.mp h2]
          · simp [hp'.mp h1]
        · intro h
          simp only [Bool.or_eq_true] at h
          rcases h with h | h
          · simp [hp'.mpr h]
          · simp [hq'.mpr h]
  | imp _ _ => simp [lowerProp] at hLower
  | forallRange _ _ _ _ => simp [lowerProp] at hLower
  | perm _ _ => simp [lowerProp] at hLower

theorem ZigLiteBlockExec.append_normal {st mid out : ZigLiteState} {a b : List ZigStmt}
    (ha : ZigLiteBlockExec st (zblock a) mid .normal)
    (hb : ZigLiteBlockExec mid (zblock b) out .normal) :
    ZigLiteBlockExec st (zblock (a ++ b)) out .normal := by
  induction a generalizing st with
  | nil =>
    cases ha
    exact hb
  | cons s ss ih =>
    cases ha with
    | stop _ hne => exact absurd rfl hne
    | «continue» hs hrest =>
      exact ZigLiteBlockExec.continue hs (ih hrest)

theorem ZigLiteBlockExec.append_stop {st mid : ZigLiteState} {a b : List ZigStmt} {c : ZigLiteControl}
    (ha : ZigLiteBlockExec st (zblock a) mid c) (hc : c ≠ .normal) :
    ZigLiteBlockExec st (zblock (a ++ b)) mid c := by
  induction a generalizing st with
  | nil =>
    cases ha
    exact absurd rfl hc
  | cons s ss ih =>
    cases ha with
    | stop hs hne => exact ZigLiteBlockExec.stop hs hne
    | «continue» hs hrest =>
      exact ZigLiteBlockExec.continue hs (ih hrest)

theorem ZigLiteBlockExec.append_any {st mid out : ZigLiteState} {a b : List ZigStmt} {c : ZigLiteControl}
    (ha : ZigLiteBlockExec st (zblock a) mid .normal)
    (hb : ZigLiteBlockExec mid (zblock b) out c) :
    ZigLiteBlockExec st (zblock (a ++ b)) out c := by
  induction a generalizing st with
  | nil =>
    cases ha
    exact hb
  | cons s ss ih =>
    cases ha with
    | stop _ hne => exact absurd rfl hne
    | «continue» hs hrest =>
      exact ZigLiteBlockExec.continue hs (ih hrest)

private theorem digitChar_ne_alpha (d : Nat) (hd : d < 10) :
    Nat.digitChar d ≠ 'a' ∧ Nat.digitChar d ≠ '_' ∧ Nat.digitChar d ≠ 'l' ∧ Nat.digitChar d ≠ 'c' := by
  match d, hd with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide

private theorem toDigitsCore_not_mem (fuel n : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, c ≠ 'a' ∧ c ≠ '_' ∧ c ≠ 'l' ∧ c ≠ 'c') :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n acc, c ≠ 'a' ∧ c ≠ '_' ∧ c ≠ 'l' ∧ c ≠ 'c' := by
  induction fuel generalizing n acc with
  | zero => exact hacc
  | succ fuel ih =>
    unfold Nat.toDigitsCore
    have hmod : n % 10 < 10 := Nat.mod_lt _ (by omega)
    have hacc' : ∀ c ∈ Nat.digitChar (n % 10) :: acc,
        c ≠ 'a' ∧ c ≠ '_' ∧ c ≠ 'l' ∧ c ≠ 'c' := by
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact digitChar_ne_alpha _ hmod
      · exact hacc c hc
    dsimp only
    split
    · exact hacc'
    · exact ih _ _ hacc'

private theorem nat_toString_no_alpha (n : Nat) :
    ∀ c ∈ (toString n).toList, c ≠ 'a' ∧ c ≠ '_' ∧ c ≠ 'l' ∧ c ≠ 'c' := by
  change ∀ c ∈ (Nat.repr n).toList, c ≠ 'a' ∧ c ≠ '_' ∧ c ≠ 'l' ∧ c ≠ 'c'
  rw [Nat.repr, Nat.toDigits, String.toList_ofList]
  exact toDigitsCore_not_mem (n + 1) n [] (fun _ h => nomatch h)

private theorem localName_ne_lenName (pfx : String) (id1 id2 : Nat) :
    localName pfx id1 ≠ lenName pfx id2 := by
  intro h
  have hl := congrArg String.toList h
  simp only [localName, lenName, String.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left hl
  have h2 := congrArg (List.drop 6) h1
  change (toString id1).toList = "arrlen_".toList ++ (toString id2).toList at h2
  have ha : 'a' ∈ ("arrlen_".toList ++ (toString id2).toList) :=
    List.mem_append.mpr (Or.inl (by decide))
  rw [← h2] at ha
  exact (nat_toString_no_alpha id1 'a' ha).1 rfl

theorem tempName_ne_localName (pfx s : String) (n id : Nat)
    (hs : s.toList.head? = some '_') :
    toString pfx ++ toString s ++ toString n ≠ localName pfx id := by
  intro h
  have hl := congrArg String.toList h
  simp only [toString, localName, String.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left hl
  have hc := congrArg List.head? h1
  simp only [List.head?_append] at hc
  rw [hs] at hc
  simp at hc

theorem tempName_ne_lenName (pfx s : String) (n id : Nat)
    (hs : s.toList.head? = some '_') :
    toString pfx ++ toString s ++ toString n ≠ lenName pfx id := by
  intro h
  have hl := congrArg String.toList h
  simp only [toString, lenName, String.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left hl
  have hc := congrArg List.head? h1
  simp only [List.head?_append] at hc
  rw [hs] at hc
  simp at hc

private theorem localName_inj (pfx : String) {id1 id2 : Nat}
    (h : localName pfx id1 = localName pfx id2) : id1 = id2 := by
  have hl := congrArg String.toList h
  simp only [localName, String.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left (List.append_cancel_left hl)
  exact Nat.repr_inj.mp (String.toList_inj.mp h1)

private theorem arrName_inj (pfx : String) {id1 id2 : Nat}
    (h : arrName pfx id1 = arrName pfx id2) : id1 = id2 := by
  have hl := congrArg String.toList h
  simp only [arrName, String.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left (List.append_cancel_left hl)
  exact Nat.repr_inj.mp (String.toList_inj.mp h1)

private theorem lenName_inj (pfx : String) {id1 id2 : Nat}
    (h : lenName pfx id1 = lenName pfx id2) : id1 = id2 := by
  have hl := congrArg String.toList h
  simp only [lenName, String.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left (List.append_cancel_left hl)
  exact Nat.repr_inj.mp (String.toList_inj.mp h1)

theorem agrees_setScalar_local {pfx : String} {source : ArrState} {target : ZigLiteState}
    (hAgree : target.Agrees pfx source) (id v : Nat) :
    (target.setScalar (localName pfx id) v).Agrees pfx (updateEnv source.1 id v, source.2) := by
  refine ⟨?_, hAgree.2.1, ?_⟩
  · intro k
    simp only [ZigLiteState.setScalar, updateEnv]
    by_cases hk : k = id
    · subst hk; simp
    · have hne : localName pfx k ≠ localName pfx id := fun h => hk (localName_inj pfx h)
      simp [hne, hk, hAgree.1 k]
  · intro k
    simp only [ZigLiteState.setScalar]
    have hne : lenName pfx k ≠ localName pfx id := (localName_ne_lenName pfx id k).symm
    simp [hne, hAgree.2.2 k]

theorem agrees_setScalar_other {pfx name : String} {source : ArrState} {target : ZigLiteState}
    (hAgree : target.Agrees pfx source) (v : Nat)
    (hneLocal : ∀ k, name ≠ localName pfx k) (hneLen : ∀ k, name ≠ lenName pfx k) :
    (target.setScalar name v).Agrees pfx source := by
  refine ⟨?_, hAgree.2.1, ?_⟩
  · intro k
    simp only [ZigLiteState.setScalar]
    rw [ite_eq_right (hneLocal k).symm]
    exact hAgree.1 k
  · intro k
    simp only [ZigLiteState.setScalar]
    rw [ite_eq_right (hneLen k).symm]
    exact hAgree.2.2 k

private theorem agrees_setArray_and_len {pfx : String} {source : ArrState} {target : ZigLiteState}
    (hAgree : target.Agrees pfx source) (id : Nat) (av : ArrVal) :
    ((target.setArray (arrName pfx id) av).setScalar (lenName pfx id) av.len).Agrees pfx
      (source.1, updateArrEnv source.2 id av) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp only [ZigLiteState.setScalar, ZigLiteState.setArray]
    have hne : localName pfx k ≠ lenName pfx id := localName_ne_lenName pfx k id
    simp [hne, hAgree.1 k]
  · intro k
    simp only [ZigLiteState.setScalar, ZigLiteState.setArray, updateArrEnv]
    by_cases hk : k = id
    · subst hk; simp
    · have hne : arrName pfx k ≠ arrName pfx id := fun h => hk (arrName_inj pfx h)
      simp [hne, hk, hAgree.2.1 k]
  · intro k
    simp only [ZigLiteState.setScalar, ZigLiteState.setArray, updateArrEnv]
    by_cases hk : k = id
    · subst hk; simp
    · have hne : lenName pfx k ≠ lenName pfx id := fun h => hk (lenName_inj pfx h)
      simp [hne, hk, hAgree.2.2 k]

private theorem eval_updateArrEnv_unused (e : ArrExpr) (st : ArrState) (dst : Nat) (av : ArrVal)
    (hUnused : dst ∉ exprArrayIds e) :
    e.eval (st.1, updateArrEnv st.2 dst av) = e.eval st := by
  refine (ArrExpr.rec
    (motive_1 := fun t => dst ∉ termArrayIds t → t.eval (st.1, updateArrEnv st.2 dst av) = t.eval st)
    (motive_2 := fun e => dst ∉ exprArrayIds e → e.eval (st.1, updateArrEnv st.2 dst av) = e.eval st)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e hUnused)
  · intro id hid
    simp only [termArrayIds, List.mem_singleton] at hid
    simp [ArrTerm.eval, updateArrEnv, Ne.symm hid]
  · intro base idx val ihB ihI ihV h
    simp only [termArrayIds, List.mem_append, not_or] at h
    simp [ArrTerm.eval, ihB h.1.1, ihI h.1.2, ihV h.2]
  · intro base i j ihB ihI ihJ h
    simp only [termArrayIds, List.mem_append, not_or] at h
    simp [ArrTerm.eval, ihB h.1.1, ihI h.1.2, ihJ h.2]
  · intro _ _; rfl
  · intro _ _; rfl
  · intro id hid
    simp only [exprArrayIds, List.mem_singleton] at hid
    simp [ArrExpr.eval, updateArrEnv, Ne.symm hid]
  · intro arr idx ihA ihI h
    simp only [exprArrayIds, List.mem_append, not_or] at h
    simp [ArrExpr.eval, ihA h.1, ihI h.2]
  · intro a b ihA ihB h
    simp only [exprArrayIds, List.mem_append, not_or] at h
    simp [ArrExpr.eval, ihA h.1, ihB h.2]
  · intro a b ihA ihB h
    simp only [exprArrayIds, List.mem_append, not_or] at h
    simp [ArrExpr.eval, ihA h.1, ihB h.2]
  · intro c a ihA h
    simp only [exprArrayIds] at h
    simp [ArrExpr.eval, ihA h]
  · intro a b ihA ihB h
    simp only [exprArrayIds, List.mem_append, not_or] at h
    simp [ArrExpr.eval, ihA h.1, ihB h.2]
  · intro a b ihA ihB h
    simp only [exprArrayIds, List.mem_append, not_or] at h
    simp [ArrExpr.eval, ihA h.1, ihB h.2]

theorem copyArr_exec {pfx : String} {source : ArrState} {target : ZigLiteState}
    (hAgree : target.Agrees pfx source) (dst src : Nat) :
    ∃ mid, ZigLiteBlockExec target (zblock (copyArr pfx dst src)) mid .normal ∧
      mid.Agrees pfx (source.1, updateArrEnv source.2 dst (source.2 src)) := by
  refine ⟨(target.setArray (arrName pfx dst) (target.arrays (arrName pfx src))).setScalar
      (lenName pfx dst) (target.scalars (lenName pfx src)), ?_, ?_⟩
  · simp only [copyArr, assign, arrIdent, ident]
    have h1 : ZigLiteStmtExec target (.assign (.ident (arrName pfx dst)) (.ident (arrName pfx src)))
        (target.setArray (arrName pfx dst) (target.arrays (arrName pfx src))) .normal :=
      ZigLiteStmtExec.assignArray
    have h2 : ZigLiteStmtExec (target.setArray (arrName pfx dst) (target.arrays (arrName pfx src)))
        (.assign (.ident (lenName pfx dst)) (.ident (lenName pfx src)))
        ((target.setArray (arrName pfx dst) (target.arrays (arrName pfx src))).setScalar
          (lenName pfx dst) (target.scalars (lenName pfx src))) .normal := by
      simpa [evalZigLiteExpr, ZigLiteState.setArray] using
        (ZigLiteStmtExec.assignScalar
          (st := target.setArray (arrName pfx dst) (target.arrays (arrName pfx src)))
          (name := lenName pfx dst) (value := .ident (lenName pfx src)))
    exact ZigLiteBlockExec.continue h1 (ZigLiteBlockExec.continue h2 (ZigLiteBlockExec.nil _))
  · have hEq := agrees_setArray_and_len hAgree dst (source.2 src)
    simpa [hAgree.2.1 src, hAgree.2.2 src] using hEq

private theorem ArrVal.write_write_eq_swap (a : ArrVal) (iv jv : Nat) :
    ((a.write iv (a.data jv)).write jv (a.data iv)) = a.swap iv jv := by
  cases a with
  | mk len data =>
    simp only [ArrVal.write, ArrVal.swap, ArrVal.mk.injEq, true_and]
    funext k
    by_cases hk1 : k = iv <;> by_cases hk2 : k = jv <;> simp [hk1, hk2]
    all_goals intro h; subst h; rfl

private theorem sw_names_ne (pfx : String) (dst : Nat) :
    s!"{pfx}__sw_i_{dst}" ≠ s!"{pfx}__sw_j_{dst}" ∧
    s!"{pfx}__sw_i_{dst}" ≠ s!"{pfx}__sw_t_{dst}" ∧
    s!"{pfx}__sw_j_{dst}" ≠ s!"{pfx}__sw_t_{dst}" := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    have hl := congrArg String.toList h <;>
    simp only [toString, String.toList_append, List.append_assoc] at hl <;>
    have h1 := List.append_cancel_left hl <;>
    have h2 := List.append_cancel_right h1 <;>
    simp at h2

theorem arrayWrite_exec {pfx : String} {source : ArrState} {target : ZigLiteState}
    (hAgree : target.Agrees pfx source) (dst src : Nat)
    (idx val : ArrExpr) (iOut vOut : ZigExpr)
    (hi : lowerExpr pfx idx = .ok iOut) (hv : lowerExpr pfx val = .ok vOut)
    (hDisj : dst = src ∨ (dst ∉ exprArrayIds idx ∧ dst ∉ exprArrayIds val)) :
    ∃ mid, ZigLiteBlockExec target
        (zblock (copyArr pfx dst src ++ [.assign (.index (arrIdent pfx dst) iOut) vOut]))
        mid .normal ∧
      mid.Agrees pfx (source.1, updateArrEnv source.2 dst ((source.2 src).write (idx.eval source) (val.eval source))) := by
  obtain ⟨m1, hm1, hAg1⟩ := copyArr_exec hAgree dst src
  have hiEval : evalZigLiteExpr m1 iOut = idx.eval source := by
    rw [lowerExpr_correct pfx _ m1 hAg1 idx iOut hi]
    rcases hDisj with rfl | ⟨hni, _⟩
    · have hSelf : updateArrEnv source.2 dst (source.2 dst) = source.2 := by
        funext k; simp only [updateArrEnv]; split <;> simp_all
      simp [hSelf]
    · exact eval_updateArrEnv_unused idx source dst (source.2 src) hni
  have hvEval : evalZigLiteExpr m1 vOut = val.eval source := by
    rw [lowerExpr_correct pfx _ m1 hAg1 val vOut hv]
    rcases hDisj with rfl | ⟨_, hnv⟩
    · have hSelf : updateArrEnv source.2 dst (source.2 dst) = source.2 := by
        funext k; simp only [updateArrEnv]; split <;> simp_all
      simp [hSelf]
    · exact eval_updateArrEnv_unused val source dst (source.2 src) hnv
  have hAssign : ZigLiteStmtExec m1 (.assign (.index (arrIdent pfx dst) iOut) vOut)
      (m1.setArray (arrName pfx dst) ((m1.arrays (arrName pfx dst)).write (evalZigLiteExpr m1 iOut) (evalZigLiteExpr m1 vOut))) .normal :=
    ZigLiteStmtExec.assignArrayElem
  refine ⟨_, ZigLiteBlockExec.append_normal hm1 (ZigLiteBlockExec.continue hAssign (ZigLiteBlockExec.nil _)), ?_⟩
  have hArr : m1.arrays (arrName pfx dst) = source.2 src := by
    simpa [updateArrEnv] using hAg1.2.1 dst
  have hLen : ((source.2 src).write (idx.eval source) (val.eval source)).len = (source.2 src).len := rfl
  refine ⟨hAg1.1, ?_, ?_⟩
  · intro k
    simp only [ZigLiteState.setArray, updateArrEnv]
    by_cases hk : k = dst
    · subst hk; simp [hiEval, hvEval, hArr]
    · have hne : arrName pfx k ≠ arrName pfx dst := fun h => hk (arrName_inj pfx h)
      have hk1 := hAg1.2.1 k
      simp only [updateArrEnv, hk, ↓reduceIte] at hk1
      simp [hne, hk, hk1]
  · intro k
    simp only [ZigLiteState.setArray, updateArrEnv]
    by_cases hk : k = dst
    · subst hk
      have hk2 := hAg1.2.2 k
      simpa [updateArrEnv, hLen] using hk2
    · have hk2 := hAg1.2.2 k
      simpa [updateArrEnv, hk] using hk2

theorem arraySwap_exec {pfx : String} {source : ArrState} {target : ZigLiteState}
    (hAgree : target.Agrees pfx source) (dst src : Nat)
    (i j : ArrExpr) (iOut jOut : ZigExpr)
    (hi : lowerExpr pfx i = .ok iOut) (hj : lowerExpr pfx j = .ok jOut)
    (hDisj : dst = src ∨ (dst ∉ exprArrayIds i ∧ dst ∉ exprArrayIds j)) :
    let iName := s!"{pfx}__sw_i_{dst}"
    let jName := s!"{pfx}__sw_j_{dst}"
    let tName := s!"{pfx}__sw_t_{dst}"
    let array := arrIdent pfx dst
    let swapBody := zblock [
      .constDecl iName none iOut,
      .constDecl jName none jOut,
      .constDecl tName none (.index array (ident iName)),
      .assign (.index array (ident iName)) (.index array (ident jName)),
      .assign (.index array (ident jName)) (ident tName)]
    ∃ mid, ZigLiteBlockExec target (zblock (copyArr pfx dst src ++ [.block swapBody])) mid .normal ∧
      mid.Agrees pfx (source.1, updateArrEnv source.2 dst ((source.2 src).swap (i.eval source) (j.eval source))) := by
  intro iName jName tName array swapBody
  obtain ⟨m1, hm1, hAg1⟩ := copyArr_exec hAgree dst src
  have hiEval : evalZigLiteExpr m1 iOut = i.eval source := by
    rw [lowerExpr_correct pfx _ m1 hAg1 i iOut hi]
    rcases hDisj with rfl | ⟨hni, _⟩
    · have hSelf : updateArrEnv source.2 dst (source.2 dst) = source.2 := by
        funext k; simp only [updateArrEnv]; split <;> simp_all
      simp [hSelf]
    · exact eval_updateArrEnv_unused i source dst (source.2 src) hni
  have hjEval : evalZigLiteExpr m1 jOut = j.eval source := by
    rw [lowerExpr_correct pfx _ m1 hAg1 j jOut hj]
    rcases hDisj with rfl | ⟨_, hnj⟩
    · have hSelf : updateArrEnv source.2 dst (source.2 dst) = source.2 := by
        funext k; simp only [updateArrEnv]; split <;> simp_all
      simp [hSelf]
    · exact eval_updateArrEnv_unused j source dst (source.2 src) hnj
  have ⟨hij, hit, hjt⟩ := sw_names_ne pfx dst
  let iv := i.eval source
  let jv := j.eval source
  let av := source.2 src
  have hArr1 : m1.arrays (arrName pfx dst) = av := by
    simpa [updateArrEnv] using hAg1.2.1 dst
  let m2 := m1.setScalar iName iv
  let m3 := m2.setScalar jName jv
  let m4 := m3.setScalar tName (av.data iv)
  let m5 := m4.setArray (arrName pfx dst) (av.write iv (av.data jv))
  let m6 := m5.setArray (arrName pfx dst) ((av.write iv (av.data jv)).write jv (av.data iv))
  have hs1 : ZigLiteStmtExec m1 (.constDecl iName none iOut) m2 .normal := by
    simpa [m2, hiEval] using (ZigLiteStmtExec.constDecl (st := m1) (name := iName) (ty := none) (value := iOut))
  have hjEval2 : evalZigLiteExpr m2 jOut = jv := by
    have hAg2 : m2.Agrees pfx (source.1, updateArrEnv source.2 dst av) :=
      agrees_setScalar_other hAg1 iv
        (fun k => tempName_ne_localName pfx "__sw_i_" dst k rfl)
        (fun k => tempName_ne_lenName pfx "__sw_i_" dst k rfl)
    rw [lowerExpr_correct pfx _ m2 hAg2 j jOut hj]
    rcases hDisj with rfl | ⟨_, hnj⟩
    · have hSelf : updateArrEnv source.2 dst (source.2 dst) = source.2 := by
        funext k; simp only [updateArrEnv]; split <;> simp_all
      simp [jv, av, hSelf]
    · exact eval_updateArrEnv_unused j source dst av hnj
  have hs2 : ZigLiteStmtExec m2 (.constDecl jName none jOut) m3 .normal := by
    simpa [m3, hjEval2] using (ZigLiteStmtExec.constDecl (st := m2) (name := jName) (ty := none) (value := jOut))
  have hs3 : ZigLiteStmtExec m3 (.constDecl tName none (.index array (ident iName))) m4 .normal := by
    have hVal : evalZigLiteExpr m3 (.index array (ident iName)) = av.data iv := by
      simp only [evalZigLiteExpr, array, arrIdent, ident, m3, m2, ZigLiteState.setScalar, hArr1]
      rw [ite_eq_right hij]
      simp
    simpa [m4, hVal] using (ZigLiteStmtExec.constDecl (st := m3) (name := tName) (ty := none) (value := .index array (ident iName)))
  have hs4 : ZigLiteStmtExec m4 (.assign (.index array (ident iName)) (.index array (ident jName))) m5 .normal := by
    have hIdx : evalZigLiteExpr m4 (ident iName) = iv := by
      simp only [evalZigLiteExpr, ident, m4, m3, m2, ZigLiteState.setScalar]
      rw [ite_eq_right hit, ite_eq_right hij]
      simp
    have hVal : evalZigLiteExpr m4 (.index array (ident jName)) = av.data jv := by
      simp only [evalZigLiteExpr, array, arrIdent, ident, m4, m3, m2, ZigLiteState.setScalar, hArr1]
      rw [ite_eq_right hjt]
      simp
    have hArr4 : m4.arrays (arrName pfx dst) = av := hArr1
    have hs := ZigLiteStmtExec.assignArrayElem (st := m4) (name := arrName pfx dst) (idx := ident iName) (value := .index array (ident jName))
    dsimp only [array, arrIdent, ident] at hIdx hVal hs ⊢
    rw [hIdx, hVal, hArr4] at hs
    exact hs
  have hs5 : ZigLiteStmtExec m5 (.assign (.index array (ident jName)) (ident tName)) m6 .normal := by
    have hIdx : evalZigLiteExpr m5 (ident jName) = jv := by
      simp only [evalZigLiteExpr, ident, m5, m4, m3, m2, ZigLiteState.setArray, ZigLiteState.setScalar]
      rw [ite_eq_right hjt]
      simp
    have hVal : evalZigLiteExpr m5 (ident tName) = av.data iv := by
      simp [evalZigLiteExpr, ident, m5, m4, ZigLiteState.setArray, ZigLiteState.setScalar]
    have hArr5 : m5.arrays (arrName pfx dst) = av.write iv (av.data jv) := by
      simp [m5, ZigLiteState.setArray]
    have hs := ZigLiteStmtExec.assignArrayElem (st := m5) (name := arrName pfx dst) (idx := ident jName) (value := ident tName)
    dsimp only [array, arrIdent, ident] at hIdx hVal hs ⊢
    rw [hIdx, hVal, hArr5] at hs
    exact hs
  have hSwapBlock : ZigLiteBlockExec m1 swapBody m6 .normal :=
    ZigLiteBlockExec.continue hs1 (ZigLiteBlockExec.continue hs2 (ZigLiteBlockExec.continue hs3
      (ZigLiteBlockExec.continue hs4 (ZigLiteBlockExec.continue hs5 (ZigLiteBlockExec.nil _)))))
  refine ⟨m6, ZigLiteBlockExec.append_normal hm1
    (ZigLiteBlockExec.continue (ZigLiteStmtExec.block hSwapBlock) (ZigLiteBlockExec.nil _)), ?_⟩
  have hAg2 : m2.Agrees pfx (source.1, updateArrEnv source.2 dst av) :=
    agrees_setScalar_other hAg1 iv
      (fun k => tempName_ne_localName pfx "__sw_i_" dst k rfl)
      (fun k => tempName_ne_lenName pfx "__sw_i_" dst k rfl)
  have hAg3 : m3.Agrees pfx (source.1, updateArrEnv source.2 dst av) :=
    agrees_setScalar_other hAg2 jv
      (fun k => tempName_ne_localName pfx "__sw_j_" dst k rfl)
      (fun k => tempName_ne_lenName pfx "__sw_j_" dst k rfl)
  have hAg4 : m4.Agrees pfx (source.1, updateArrEnv source.2 dst av) :=
    agrees_setScalar_other hAg3 (av.data iv)
      (fun k => tempName_ne_localName pfx "__sw_t_" dst k rfl)
      (fun k => tempName_ne_lenName pfx "__sw_t_" dst k rfl)
  refine ⟨hAg4.1, ?_, ?_⟩
  · intro k
    simp only [m6, m5, ZigLiteState.setArray, updateArrEnv, ArrVal.write_write_eq_swap]
    by_cases hk : k = dst
    · subst hk; simp [iv, jv, av]
    · have hne : arrName pfx k ≠ arrName pfx dst := fun h => hk (arrName_inj pfx h)
      have hk4 := hAg4.2.1 k
      simp only [updateArrEnv, hk, ↓reduceIte] at hk4
      simp [hne, hk, hk4]
  · intro k
    have hk4 := hAg4.2.2 k
    by_cases hk : k = dst
    · subst hk; simpa [m6, m5, ZigLiteState.setArray, updateArrEnv, ArrVal.swap] using hk4
    · simpa [m6, m5, ZigLiteState.setArray, updateArrEnv, hk] using hk4

private theorem loopTmp_inj (pfx : String) {id1 id2 : Nat}
    (h : s!"{pfx}__loop_tmp_{id1}" = s!"{pfx}__loop_tmp_{id2}") : id1 = id2 := by
  have hl := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left (List.append_cancel_left hl)
  exact Nat.repr_inj.mp (String.toList_inj.mp h1)

private theorem loopArr_inj (pfx : String) {id1 id2 : Nat}
    (h : s!"{pfx}__loop_arr_{id1}" = s!"{pfx}__loop_arr_{id2}") : id1 = id2 := by
  have hl := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left (List.append_cancel_left hl)
  exact Nat.repr_inj.mp (String.toList_inj.mp h1)

private theorem loopLen_inj (pfx : String) {id1 id2 : Nat}
    (h : s!"{pfx}__loop_len_{id1}" = s!"{pfx}__loop_len_{id2}") : id1 = id2 := by
  have hl := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left (List.append_cancel_left hl)
  exact Nat.repr_inj.mp (String.toList_inj.mp h1)

private theorem loopTmp_ne_loopLen (pfx : String) (id1 id2 : Nat) :
    s!"{pfx}__loop_tmp_{id1}" ≠ s!"{pfx}__loop_len_{id2}" := by
  intro h
  have hl := congrArg String.toList h
  simp only [toString, String.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left hl
  simp at h1

private theorem scalarTemps_exec (pfx : String) (source : ArrState) (target : ZigLiteState)
    (hAgree : target.Agrees pfx source)
    (updates : List (Nat × ArrExpr)) (temps : List ZigStmt)
    (hNodup : (updates.map Prod.fst).Nodup)
    (hMap : updates.mapM (fun (id, value) => do
      return ZigStmt.constDecl s!"{pfx}__loop_tmp_{id}" none (← lowerExpr pfx value)) = .ok temps) :
    ∃ mid, ZigLiteBlockExec target (zblock temps) mid .normal ∧
      mid.Agrees pfx source ∧
      (∀ id e, (id, e) ∈ updates → mid.scalars s!"{pfx}__loop_tmp_{id}" = e.eval source) ∧
      (∀ id, id ∉ updates.map Prod.fst → mid.scalars s!"{pfx}__loop_tmp_{id}" = target.scalars s!"{pfx}__loop_tmp_{id}") := by
  induction updates generalizing target temps with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hMap
    subst temps
    refine ⟨target, ZigLiteBlockExec.nil _, hAgree, ?_, ?_⟩
    · intro _ _ h; exact nomatch h
    · intro _ _; rfl
  | cons hd tl ih =>
    obtain ⟨id, e⟩ := hd
    rw [List.mapM_cons] at hMap
    cases he : lowerExpr pfx e with
    | error _ => simp [he, bind, Except.bind] at hMap
    | ok eo =>
      cases htl : tl.mapM (fun (id, value) => do
          return ZigStmt.constDecl s!"{pfx}__loop_tmp_{id}" none (← lowerExpr pfx value)) with
      | error _ =>
        have htl' := htl
        simp only [bind, Except.bind, pure, Except.pure] at htl'
        simp only [he, bind, Except.bind, pure, Except.pure] at hMap
        rw [htl'] at hMap
        cases hMap
      | ok tlTemps =>
        have htl' := htl
        simp only [bind, Except.bind, pure, Except.pure] at htl'
        simp only [he, bind, Except.bind, pure, Except.pure] at hMap
        rw [htl'] at hMap
        injection hMap with hTemps
        subst hTemps
        rw [List.map_cons, List.nodup_cons] at hNodup
        have hVal := lowerExpr_correct pfx source target hAgree e eo he
        let m1 := target.setScalar s!"{pfx}__loop_tmp_{id}" (e.eval source)
        have hs : ZigLiteStmtExec target (.constDecl s!"{pfx}__loop_tmp_{id}" none eo) m1 .normal := by
          have hs0 := ZigLiteStmtExec.constDecl (st := target) (name := s!"{pfx}__loop_tmp_{id}") (ty := none) (value := eo)
          dsimp only [m1] at hs0 ⊢
          rw [hVal] at hs0
          exact hs0
        have hAg1 : m1.Agrees pfx source :=
          agrees_setScalar_other hAgree (e.eval source)
            (fun k => tempName_ne_localName pfx "__loop_tmp_" id k rfl)
            (fun k => tempName_ne_lenName pfx "__loop_tmp_" id k rfl)
        have htl' : tl.mapM (fun (id, value) => do
            return ZigStmt.constDecl s!"{pfx}__loop_tmp_{id}" none (← lowerExpr pfx value)) = .ok tlTemps := htl
        obtain ⟨mid, hBlock, hAgMid, hIn, hNotIn⟩ := ih m1 hAg1 tlTemps hNodup.2 htl'
        refine ⟨mid, ZigLiteBlockExec.continue hs hBlock, hAgMid, ?_, ?_⟩
        · intro id' e' hmem
          rcases List.mem_cons.mp hmem with hEq | hmem
          · cases hEq
            rw [hNotIn id hNodup.1]
            simp [m1, ZigLiteState.setScalar]
          · exact hIn id' e' hmem
        · intro id' hnot
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          rw [hNotIn id' hnot.2]
          have hne : s!"{pfx}__loop_tmp_{id'}" ≠ s!"{pfx}__loop_tmp_{id}" := fun h => hnot.1 (loopTmp_inj pfx h)
          dsimp only [m1, ZigLiteState.setScalar]
          rw [ite_eq_right hne]

private theorem arrayTemps_exec (pfx : String) (source : ArrState) (target : ZigLiteState)
    (hAgree : target.Agrees pfx source)
    (arrUpdates : List (Nat × Nat))
    (hNodup : (arrUpdates.map Prod.fst).Nodup) :
    let arrayTemps := arrUpdates.flatMap fun (dst, src) => [
      ZigStmt.constDecl s!"{pfx}__loop_arr_{dst}" none (arrIdent pfx src),
      ZigStmt.constDecl s!"{pfx}__loop_len_{dst}" none (ident (lenName pfx src))]
    ∃ mid, ZigLiteBlockExec target (zblock arrayTemps) mid .normal ∧
      mid.Agrees pfx source ∧
      (∀ (id : Nat), mid.scalars s!"{pfx}__loop_tmp_{id}" = target.scalars s!"{pfx}__loop_tmp_{id}") ∧
      (∀ dst src, (dst, src) ∈ arrUpdates →
        mid.arrays s!"{pfx}__loop_arr_{dst}" = source.2 src ∧
        mid.scalars s!"{pfx}__loop_len_{dst}" = (source.2 src).len) ∧
      (∀ dst, dst ∉ arrUpdates.map Prod.fst →
        mid.arrays s!"{pfx}__loop_arr_{dst}" = target.arrays s!"{pfx}__loop_arr_{dst}" ∧
        mid.scalars s!"{pfx}__loop_len_{dst}" = target.scalars s!"{pfx}__loop_len_{dst}") := by
  induction arrUpdates generalizing target with
  | nil =>
    refine ⟨target, ZigLiteBlockExec.nil _, hAgree, fun _ => rfl, ?_, ?_⟩
    · intro _ _ h; exact nomatch h
    · intro _ _; exact ⟨rfl, rfl⟩
  | cons hd tl ih =>
    obtain ⟨dst, src⟩ := hd
    rw [List.map_cons, List.nodup_cons] at hNodup
    let m1 := target.setArray s!"{pfx}__loop_arr_{dst}" (target.arrays (arrName pfx src))
    let m2 := m1.setScalar s!"{pfx}__loop_len_{dst}" (target.scalars (lenName pfx src))
    have hs1 : ZigLiteStmtExec target (.constDecl s!"{pfx}__loop_arr_{dst}" none (arrIdent pfx src)) m1 .normal :=
      ZigLiteStmtExec.constDeclArray
    have hs2 : ZigLiteStmtExec m1 (.constDecl s!"{pfx}__loop_len_{dst}" none (ident (lenName pfx src))) m2 .normal := by
      simpa [m2, m1, evalZigLiteExpr, ident, ZigLiteState.setArray] using
        (ZigLiteStmtExec.constDecl (st := m1) (name := s!"{pfx}__loop_len_{dst}") (ty := none) (value := ident (lenName pfx src)))
    have hAg1 : m1.Agrees pfx source := by
      refine ⟨hAgree.1, ?_, hAgree.2.2⟩
      intro k
      have hne : arrName pfx k ≠ s!"{pfx}__loop_arr_{dst}" := by
        intro h
        have hl := congrArg String.toList h
        simp only [toString, String.toList_append, List.append_assoc, arrName] at hl
        have hc := congrArg List.head? (List.append_cancel_left hl)
        simp at hc
      simp only [m1, ZigLiteState.setArray]
      rw [ite_eq_right hne]
      exact hAgree.2.1 k
    have hAg2 : m2.Agrees pfx source :=
      agrees_setScalar_other hAg1 (target.scalars (lenName pfx src))
        (fun k => tempName_ne_localName pfx "__loop_len_" dst k rfl)
        (fun k => tempName_ne_lenName pfx "__loop_len_" dst k rfl)
    obtain ⟨mid, hBlock, hAgMid, hTmp, hIn, hNotIn⟩ := ih m2 hAg2 hNodup.2
    refine ⟨mid, ZigLiteBlockExec.continue hs1 (ZigLiteBlockExec.continue hs2 hBlock), hAgMid, ?_, ?_, ?_⟩
    · intro id
      rw [hTmp id]
      have hne := loopTmp_ne_loopLen pfx id dst
      simp only [m2, m1, ZigLiteState.setScalar, ZigLiteState.setArray]
      rw [ite_eq_right hne]
    · intro d s hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hEq | hmem
      · cases hEq
        obtain ⟨hA, hL⟩ := hNotIn dst hNodup.1
        rw [hA, hL]
        simp [m2, m1, ZigLiteState.setScalar, ZigLiteState.setArray, hAgree.2.1 src, hAgree.2.2 src]
      · exact hIn d s hmem
    · intro d hnot
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      obtain ⟨hA, hL⟩ := hNotIn d hnot.2
      rw [hA, hL]
      have hneA : s!"{pfx}__loop_arr_{d}" ≠ s!"{pfx}__loop_arr_{dst}" := fun h => hnot.1 (loopArr_inj pfx h)
      have hneL : s!"{pfx}__loop_len_{d}" ≠ s!"{pfx}__loop_len_{dst}" := fun h => hnot.1 (loopLen_inj pfx h)
      simp only [m2, m1, ZigLiteState.setScalar, ZigLiteState.setArray]
      rw [ite_eq_right hneA, ite_eq_right hneL]
      exact ⟨rfl, rfl⟩

private theorem foldl_updateEnv_eq_applyArrScalarUpdates (updates : List (Nat × ArrExpr))
    (source : ArrState)
    (hNodup : (updates.map Prod.fst).Nodup) :
    updates.foldl (fun e (id, expr) => updateEnv e id (expr.eval source)) source.1 =
      applyArrScalarUpdates updates source := by
  have key : ∀ (l : List (Nat × ArrExpr)) (env : Nat → Nat), (l.map Prod.fst).Nodup →
      ∀ k, (l.foldl (fun e (id, expr) => updateEnv e id (expr.eval source)) env) k =
        match (l.map fun (id, e) => (id, e.eval source)).find? (fun p => p.1 == k) with
        | some (_, v) => v
        | none => env k := by
    intro l env hl k
    induction l generalizing env with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨id, expr⟩ := hd
      rw [List.map_cons, List.nodup_cons] at hl
      simp only [List.foldl_cons, List.map_cons, List.find?_cons]
      rw [ih (updateEnv env id (expr.eval source)) hl.2]
      by_cases hkid : id = k
      · subst hkid
        simp only [beq_self_eq_true]
        have hNone : (tl.map fun (id, e) => (id, e.eval source)).find? (fun p => p.1 == id) = none := by
          rw [List.find?_eq_none]
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          simp only [beq_iff_eq]
          intro heq
          exact hl.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        rw [hNone]
        simp [updateEnv]
      · simp only [beq_false_of_ne hkid, updateEnv, Ne.symm hkid, ↓reduceIte]
  funext k
  exact key updates source.1 hNodup k

private theorem foldl_updateArrEnv_eq_applyArrEnvUpdates (arrUpdates : List (Nat × Nat))
    (sourceAenv : ArrEnv)
    (hNodup : (arrUpdates.map Prod.fst).Nodup) :
    arrUpdates.foldl (fun ae (dst, src) => updateArrEnv ae dst (sourceAenv src)) sourceAenv =
      applyArrEnvUpdates arrUpdates sourceAenv := by
  have key : ∀ (l : List (Nat × Nat)) (aenv : ArrEnv), (l.map Prod.fst).Nodup →
      ∀ k, (l.foldl (fun ae (dst, src) => updateArrEnv ae dst (sourceAenv src)) aenv) k =
        match l.find? (fun p => p.1 == k) with
        | some (_, src) => sourceAenv src
        | none => aenv k := by
    intro l aenv hl k
    induction l generalizing aenv with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨dst, src⟩ := hd
      rw [List.map_cons, List.nodup_cons] at hl
      simp only [List.foldl_cons, List.find?_cons]
      rw [ih (updateArrEnv aenv dst (sourceAenv src)) hl.2]
      by_cases hkd : dst = k
      · subst hkd
        simp only [beq_self_eq_true]
        have hNone : tl.find? (fun p => p.1 == dst) = none := by
          rw [List.find?_eq_none]
          intro p hp
          simp only [beq_iff_eq]
          intro heq
          exact hl.1 (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        rw [hNone]
        simp [updateArrEnv]
      · simp only [beq_false_of_ne hkd, updateArrEnv, Ne.symm hkd, ↓reduceIte]
  funext k
  exact key arrUpdates sourceAenv hNodup k

private theorem scalarAssignments_exec (pfx : String) (source : ArrState)
    (env : Nat → Nat) (aenv : ArrEnv) (target : ZigLiteState)
    (hAgree : target.Agrees pfx (env, aenv))
    (updates : List (Nat × ArrExpr))
    (hVals : ∀ id e, (id, e) ∈ updates → target.scalars s!"{pfx}__loop_tmp_{id}" = e.eval source) :
    let scalarAssignments := updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__loop_tmp_{id}")
    ∃ mid, ZigLiteBlockExec target (zblock scalarAssignments) mid .normal ∧
      mid.Agrees pfx (updates.foldl (fun e (id, expr) => updateEnv e id (expr.eval source)) env, aenv) ∧
      (∀ (dst : Nat), mid.arrays s!"{pfx}__loop_arr_{dst}" = target.arrays s!"{pfx}__loop_arr_{dst}" ∧
        mid.scalars s!"{pfx}__loop_len_{dst}" = target.scalars s!"{pfx}__loop_len_{dst}") := by
  induction updates generalizing env target with
  | nil =>
    exact ⟨target, ZigLiteBlockExec.nil _, hAgree, fun _ => ⟨rfl, rfl⟩⟩
  | cons hd tl ih =>
    obtain ⟨id, e⟩ := hd
    let m1 := target.setScalar (localName pfx id) (e.eval source)
    have hVal := hVals id e (by simp)
    have hs : ZigLiteStmtExec target (assign (localName pfx id) (ident s!"{pfx}__loop_tmp_{id}")) m1 .normal := by
      have hs0 := ZigLiteStmtExec.assignScalar (st := target) (name := localName pfx id) (value := ident s!"{pfx}__loop_tmp_{id}")
      dsimp only [assign, ident, m1, evalZigLiteExpr] at hs0 ⊢
      rw [hVal] at hs0
      exact hs0
    have hAg1 : m1.Agrees pfx (updateEnv env id (e.eval source), aenv) :=
      agrees_setScalar_local hAgree id (e.eval source)
    have hVals1 : ∀ id' e', (id', e') ∈ tl → m1.scalars s!"{pfx}__loop_tmp_{id'}" = e'.eval source := by
      intro id' e' hmem
      have hne : s!"{pfx}__loop_tmp_{id'}" ≠ localName pfx id := by
        intro h
        have hl := congrArg String.toList h
        simp only [toString, String.toList_append, List.append_assoc, localName] at hl
        have hc := congrArg List.head? (List.append_cancel_left hl)
        simp at hc
      simp only [m1, ZigLiteState.setScalar]
      rw [ite_eq_right hne]
      exact hVals id' e' (by simp [hmem])
    obtain ⟨mid, hBlock, hAgMid, hArrPres⟩ := ih (updateEnv env id (e.eval source)) m1 hAg1 hVals1
    refine ⟨mid, ZigLiteBlockExec.continue hs hBlock, hAgMid, ?_⟩
    intro dst
    obtain ⟨hA, hL⟩ := hArrPres dst
    rw [hA, hL]
    have hneL : s!"{pfx}__loop_len_{dst}" ≠ localName pfx id := by
      intro h
      have hl := congrArg String.toList h
      simp only [toString, String.toList_append, List.append_assoc, localName] at hl
      have hc := congrArg List.head? (List.append_cancel_left hl)
      simp at hc
    simp only [m1, ZigLiteState.setScalar]
    rw [ite_eq_right hneL]
    exact ⟨trivial, rfl⟩

private theorem arrayAssignments_exec (pfx : String) (sourceAenv : ArrEnv)
    (env : Nat → Nat) (aenv : ArrEnv) (target : ZigLiteState)
    (hAgree : target.Agrees pfx (env, aenv))
    (arrUpdates : List (Nat × Nat))
    (hArrs : ∀ dst src, (dst, src) ∈ arrUpdates →
      target.arrays s!"{pfx}__loop_arr_{dst}" = sourceAenv src ∧
      target.scalars s!"{pfx}__loop_len_{dst}" = (sourceAenv src).len) :
    let arrayAssignments := arrUpdates.flatMap fun (dst, _) => [
      assign (arrName pfx dst) (ident s!"{pfx}__loop_arr_{dst}"),
      assign (lenName pfx dst) (ident s!"{pfx}__loop_len_{dst}")]
    ∃ mid, ZigLiteBlockExec target (zblock arrayAssignments) mid .normal ∧
      mid.Agrees pfx (env, arrUpdates.foldl (fun ae (dst, src) => updateArrEnv ae dst (sourceAenv src)) aenv) := by
  induction arrUpdates generalizing aenv target with
  | nil =>
    exact ⟨target, ZigLiteBlockExec.nil _, hAgree⟩
  | cons hd tl ih =>
    obtain ⟨dst, src⟩ := hd
    obtain ⟨hA, hL⟩ := hArrs dst src (by simp)
    let m1 := target.setArray (arrName pfx dst) (sourceAenv src)
    let m2 := m1.setScalar (lenName pfx dst) (sourceAenv src).len
    have hs1 : ZigLiteStmtExec target (assign (arrName pfx dst) (ident s!"{pfx}__loop_arr_{dst}")) m1 .normal := by
      have hs := ZigLiteStmtExec.assignArray (st := target) (dst := arrName pfx dst) (src := s!"{pfx}__loop_arr_{dst}")
      dsimp only [assign, ident, m1] at hs ⊢
      rw [hA] at hs
      exact hs
    have hs2 : ZigLiteStmtExec m1 (assign (lenName pfx dst) (ident s!"{pfx}__loop_len_{dst}")) m2 .normal := by
      have hs := ZigLiteStmtExec.assignScalar (st := m1) (name := lenName pfx dst) (value := ident s!"{pfx}__loop_len_{dst}")
      dsimp only [assign, ident, m2, m1, evalZigLiteExpr, ZigLiteState.setArray] at hs ⊢
      rw [hL] at hs
      exact hs
    have hAg2 : m2.Agrees pfx (env, updateArrEnv aenv dst (sourceAenv src)) :=
      agrees_setArray_and_len hAgree dst (sourceAenv src)
    have hArrs2 : ∀ d s, (d, s) ∈ tl →
        m2.arrays s!"{pfx}__loop_arr_{d}" = sourceAenv s ∧
        m2.scalars s!"{pfx}__loop_len_{d}" = (sourceAenv s).len := by
      intro d s hmem
      obtain ⟨hAd, hLd⟩ := hArrs d s (by simp [hmem])
      have hneA : s!"{pfx}__loop_arr_{d}" ≠ arrName pfx dst := by
        intro h
        have hl := congrArg String.toList h
        simp only [toString, String.toList_append, List.append_assoc, arrName] at hl
        have hc := congrArg List.head? (List.append_cancel_left hl)
        simp at hc
      have hneL : s!"{pfx}__loop_len_{d}" ≠ lenName pfx dst := by
        intro h
        have hl := congrArg String.toList h
        simp only [toString, String.toList_append, List.append_assoc, lenName] at hl
        have hc := congrArg List.head? (List.append_cancel_left hl)
        simp at hc
      simp only [m2, m1, ZigLiteState.setScalar, ZigLiteState.setArray]
      rw [ite_eq_right hneA, ite_eq_right hneL]
      exact ⟨hAd, hLd⟩
    obtain ⟨mid, hBlock, hAgMid⟩ := ih (updateArrEnv aenv dst (sourceAenv src)) m2 hAg2 hArrs2
    exact ⟨mid, ZigLiteBlockExec.continue hs1 (ZigLiteBlockExec.continue hs2 hBlock), hAgMid⟩

private theorem arrLoopUpdates_exec (pfx : String) (source : ArrState) (target : ZigLiteState)
    (hAgree : target.Agrees pfx source)
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (scalarTemps : List ZigStmt)
    (hNodupS : (updates.map Prod.fst).Nodup)
    (hNodupA : (arrUpdates.map Prod.fst).Nodup)
    (hMap : updates.mapM (fun (id, value) => do
      return ZigStmt.constDecl s!"{pfx}__loop_tmp_{id}" none (← lowerExpr pfx value)) = .ok scalarTemps) :
    let scalarAssignments := updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__loop_tmp_{id}")
    let arrayTemps := arrUpdates.flatMap fun (dst, src) => [
      ZigStmt.constDecl s!"{pfx}__loop_arr_{dst}" none (arrIdent pfx src),
      ZigStmt.constDecl s!"{pfx}__loop_len_{dst}" none (ident (lenName pfx src))]
    let arrayAssignments := arrUpdates.flatMap fun (dst, _) => [
      assign (arrName pfx dst) (ident s!"{pfx}__loop_arr_{dst}"),
      assign (lenName pfx dst) (ident s!"{pfx}__loop_len_{dst}")]
    ∃ mid, ZigLiteBlockExec target
        (zblock (scalarTemps ++ arrayTemps ++ scalarAssignments ++ arrayAssignments)) mid .normal ∧
      mid.Agrees pfx (applyArrScalarUpdates updates source, applyArrEnvUpdates arrUpdates source.2) := by
  intro scalarAssignments arrayTemps arrayAssignments
  obtain ⟨m1, hm1, hAg1, hScalVals, _⟩ := scalarTemps_exec pfx source target hAgree updates scalarTemps hNodupS hMap
  obtain ⟨m2, hm2, hAg2, hTmpPres, hArrVals, _⟩ := arrayTemps_exec pfx source m1 hAg1 arrUpdates hNodupA
  have hScalVals2 : ∀ id e, (id, e) ∈ updates → m2.scalars s!"{pfx}__loop_tmp_{id}" = e.eval source := by
    intro id e hmem; rw [hTmpPres id]; exact hScalVals id e hmem
  obtain ⟨m3, hm3, hAg3, hArrPres⟩ := scalarAssignments_exec pfx source source.1 source.2 m2 hAg2 updates hScalVals2
  have hArrVals3 : ∀ d s, (d, s) ∈ arrUpdates →
      m3.arrays s!"{pfx}__loop_arr_{d}" = source.2 s ∧
      m3.scalars s!"{pfx}__loop_len_{d}" = (source.2 s).len := by
    intro d s hmem
    obtain ⟨hA, hL⟩ := hArrPres d
    rw [hA, hL]
    exact hArrVals d s hmem
  obtain ⟨m4, hm4, hAg4⟩ := arrayAssignments_exec pfx source.2 _ source.2 m3 hAg3 arrUpdates hArrVals3
  have hEqS := foldl_updateEnv_eq_applyArrScalarUpdates updates source hNodupS
  have hEqA := foldl_updateArrEnv_eq_applyArrEnvUpdates arrUpdates source.2 hNodupA
  rw [hEqS, hEqA] at hAg4
  refine ⟨m4, ?_, hAg4⟩
  exact ZigLiteBlockExec.append_normal
    (ZigLiteBlockExec.append_normal (ZigLiteBlockExec.append_normal hm1 hm2) hm3) hm4

def expectedControl (returnLabel : Option String) : Option Nat → ZigLiteControl
  | none => .normal
  | some v => match returnLabel with
    | some lbl => .broken lbl v
    | none => .returned v

theorem expectedControl_ne_normal {returnLabel : Option String} {v : Nat} :
    expectedControl returnLabel (some v) ≠ .normal := by
  cases returnLabel <;> simp [expectedControl]

mutual
def WhileLowerValid (needByte : Bool) (fuel : Nat)
    (g : ArrProp) (body : ArrFlow) (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat)) :
    Nat → ArrState → Prop
  | 0, st => g.evalBool st = false
  | wfuel + 1, st =>
    g.evalBool st = true →
      ArrFlowLowerValid needByte fuel body st ∧
      ∀ st', body.runAux fuel st = some (st', none) →
        WhileLowerValid needByte fuel g body updates arrUpdates wfuel
          (applyArrScalarUpdates updates st', applyArrEnvUpdates arrUpdates st'.2)
termination_by wfuel _ => (sizeOf body, wfuel)

def ForLowerValid (needByte : Bool) (fuel : Nat) (idx : Nat) (body : ArrFlow)
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat)) :
    Nat → Nat → ArrState → Prop
  | 0, hiV, st => ¬(st.1 idx < hiV)
  | steps + 1, hiV, st =>
    st.1 idx < hiV ∧
    ArrFlowLowerValid needByte fuel body st ∧
    ∀ st', body.runAux fuel st = some (st', none) →
      st'.1 idx = st.1 idx ∧
      ForLowerValid needByte fuel idx body updates arrUpdates steps hiV
        (applyArrScalarUpdates ((idx, .add (.var idx) (.const 1)) :: updates) st',
          applyArrEnvUpdates arrUpdates st'.2)
termination_by steps _ _ => (sizeOf body, steps)

def ArrFlowLowerValid (needByte : Bool) (fuel : Nat) :
    ArrFlow → ArrState → Prop
  | .ret e, st => needByte = true → e.eval st < 256
  | .cont, _ | .unreachable, _ => True
  | .bind id e next, st =>
    ArrFlowLowerValid needByte fuel next (updateEnv st.1 id (e.eval st), st.2)
  | .branch g yes no, st =>
    (g.evalBool st = true → ArrFlowLowerValid needByte fuel yes st) ∧
    (g.evalBool st = false → ArrFlowLowerValid needByte fuel no st)
  | .ifJoin g yes no next, st =>
    (g.evalBool st = true → ArrFlowLowerValid needByte fuel yes st ∧
      ∀ st', yes.runAux fuel st = some (st', none) → ArrFlowLowerValid needByte fuel next st') ∧
    (g.evalBool st = false → ArrFlowLowerValid needByte fuel no st ∧
      ∀ st', no.runAux fuel st = some (st', none) → ArrFlowLowerValid needByte fuel next st')
  | .obligations _ next, st | .assert _ next, st =>
    ArrFlowLowerValid needByte fuel next st
  | .arrayInit id elems next, st =>
    let vals := elems.map (·.eval st)
    let av : ArrVal := { len := vals.length, data := fun k => vals[k]?.getD 0 }
    ArrFlowLowerValid needByte fuel next (st.1, updateArrEnv st.2 id av)
  | .arrayRead dst arr idx next, st =>
    idx.eval st < (st.2 arr).len →
    ArrFlowLowerValid needByte fuel next (updateEnv st.1 dst ((st.2 arr).data (idx.eval st)), st.2)
  | .arrayWrite dst src idx val next, st =>
    (dst = src ∨ (dst ∉ exprArrayIds idx ∧ dst ∉ exprArrayIds val)) ∧
    (idx.eval st < (st.2 src).len →
      ArrFlowLowerValid needByte fuel next
        (st.1, updateArrEnv st.2 dst ((st.2 src).write (idx.eval st) (val.eval st))))
  | .arraySwap dst src i j next, st =>
    (dst = src ∨ (dst ∉ exprArrayIds i ∧ dst ∉ exprArrayIds j)) ∧
    (i.eval st < (st.2 src).len ∧ j.eval st < (st.2 src).len →
      ArrFlowLowerValid needByte fuel next
        (st.1, updateArrEnv st.2 dst ((st.2 src).swap (i.eval st) (j.eval st))))
  | .arrayCopy dst src next, st =>
    ArrFlowLowerValid needByte fuel next (st.1, updateArrEnv st.2 dst (st.2 src))
  | .whileLoop g _ m body updates arrUpdates next, st =>
    (updates.map Prod.fst).Nodup ∧ (arrUpdates.map Prod.fst).Nodup ∧
    WhileLowerValid needByte fuel g body updates arrUpdates (m.eval st + 1) st ∧
    (∀ st', runArrWhile g (body.runAux fuel) updates arrUpdates (m.eval st + 1) st = some (st', none) →
      ArrFlowLowerValid needByte fuel next st')
  | .forRange idx lo hi _ body updates arrUpdates next, st =>
    (updates.map Prod.fst).Nodup ∧ (arrUpdates.map Prod.fst).Nodup ∧
    idx ∉ updates.map Prod.fst ∧
    ForLowerValid needByte fuel idx body updates arrUpdates
      (hi.eval st - lo.eval st) (hi.eval st) (updateEnv st.1 idx (lo.eval st), st.2) ∧
    (∀ st', runArrFor idx (body.runAux fuel) updates arrUpdates (hi.eval st - lo.eval st)
        (updateEnv st.1 idx (lo.eval st), st.2) = some (st', none) →
      ArrFlowLowerValid needByte fuel next st')
  | .call _ scalarArgs arrayArgs resultId outputs _ _ body next, st =>
    let callSt := arrCallInputState scalarArgs arrayArgs st
    (outputs.map Prod.fst).Nodup ∧
    ArrFlowLowerValid false fuel body callSt ∧
    (∃ r calleeSt, body.runAux fuel callSt = some (calleeSt, some r)) ∧
    (∀ r calleeSt, body.runAux fuel callSt = some (calleeSt, some r) →
      (∀ k, k ≠ resultId → calleeSt.1 k = st.1 k) ∧
      (∀ k, k ∉ outputs.map Prod.fst → calleeSt.2 k = st.2 k) ∧
      ArrFlowLowerValid needByte fuel next
        (arrCallOutputState resultId outputs r st calleeSt))
termination_by flow _ => (sizeOf flow, 0)
end

theorem arrayInit_exec (pfx : String) (source : ArrState) (target : ZigLiteState)
    (hAgree : target.Agrees pfx source) (id : Nat) (elems : List ArrExpr) (es : List ZigExpr)
    (hMap : elems.mapM (lowerExpr pfx) = .ok es) :
    let vals := elems.map (·.eval source)
    let av : ArrVal := { len := vals.length, data := fun k => vals[k]?.getD 0 }
    ∃ mid, ZigLiteStmtExec target (.arrayInitStores (arrName pfx id) (lenName pfx id) es) mid .normal ∧
      mid.Agrees pfx (source.1, updateArrEnv source.2 id av) := by
  have hLen : es.length = elems.length := by
    induction elems generalizing es with
    | nil => simp [List.mapM_nil, pure, Except.pure] at hMap; subst es; rfl
    | cons x xs ih =>
      rw [List.mapM_cons] at hMap
      cases hx : lowerExpr pfx x with
      | error _ => simp [hx, bind, Except.bind] at hMap
      | ok xo =>
        cases hxs : xs.mapM (lowerExpr pfx) with
        | error _ => simp [hx, hxs, bind, Except.bind] at hMap
        | ok xso =>
          simp only [hx, hxs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hMap
          subst es
          simp [ih xso hxs]
  have hVals : es.map (evalZigLiteExpr target) = elems.map (·.eval source) := by
    induction elems generalizing es with
    | nil => simp [List.mapM_nil, pure, Except.pure] at hMap; subst es; rfl
    | cons x xs ih =>
      rw [List.mapM_cons] at hMap
      cases hx : lowerExpr pfx x with
      | error _ => simp [hx, bind, Except.bind] at hMap
      | ok xo =>
        cases hxs : xs.mapM (lowerExpr pfx) with
        | error _ => simp [hx, hxs, bind, Except.bind] at hMap
        | ok xso =>
          simp only [hx, hxs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hMap
          subst es
          simp [lowerExpr_correct pfx source target hAgree x xo hx, ih xso hxs (by simpa using hLen)]
  refine ⟨_, ZigLiteStmtExec.arrayInitStores, ?_⟩
  have hEq := agrees_setArray_and_len hAgree id
    { len := (elems.map (·.eval source)).length, data := fun k => (elems.map (·.eval source))[k]?.getD 0 }
  simpa [ZigLiteState.initializeArray, hVals, hLen] using hEq

theorem lowerArr_while_exec (_capacity : Nat) (_castU8 : Bool) (pfx : String)
    (returnLabel : Option String) (needByte : Bool) (fuel : Nat)
    (g : ArrProp) (gOut : ZigExpr)
    (body : ArrFlow) (bodyCode : List ZigStmt)
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (scalarTemps : List ZigStmt)
    (hNodupS : (updates.map Prod.fst).Nodup)
    (hNodupA : (arrUpdates.map Prod.fst).Nodup)
    (hMap : updates.mapM (fun (id, value) => do
      return ZigStmt.constDecl s!"{pfx}__loop_tmp_{id}" none (← lowerExpr pfx value)) = .ok scalarTemps)
    (hBody : ∀ st tgt, tgt.Agrees pfx st → ArrFlowLowerValid needByte fuel body st →
      ∀ st' r, body.runAux fuel st = some (st', r) →
        ∃ tgt', ZigLiteBlockExec tgt (zblock bodyCode) tgt' (expectedControl returnLabel r) ∧
          (r = none → tgt'.Agrees pfx st'))
    (wfuel : Nat) (source source' : ArrState) (res : Option Nat) (target : ZigLiteState)
    (hAgree : target.Agrees pfx source)
    (hG : lowerProp pfx g = .ok gOut)
    (hValid : WhileLowerValid needByte fuel g body updates arrUpdates wfuel source)
    (hRun : runArrWhile g (body.runAux fuel) updates arrUpdates wfuel source = some (source', res)) :
    let scalarAssignments := updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__loop_tmp_{id}")
    let arrayTemps := arrUpdates.flatMap fun (dst, src) => [
      ZigStmt.constDecl s!"{pfx}__loop_arr_{dst}" none (arrIdent pfx src),
      ZigStmt.constDecl s!"{pfx}__loop_len_{dst}" none (ident (lenName pfx src))]
    let arrayAssignments := arrUpdates.flatMap fun (dst, _) => [
      assign (arrName pfx dst) (ident s!"{pfx}__loop_arr_{dst}"),
      assign (lenName pfx dst) (ident s!"{pfx}__loop_len_{dst}")]
    let loopStmt := ZigStmt.whileLoop gOut (zblock (bodyCode ++ scalarTemps ++ arrayTemps ++ scalarAssignments ++ arrayAssignments))
    ∃ target', ZigLiteStmtExec target loopStmt target' (expectedControl returnLabel res) ∧
      (res = none → target'.Agrees pfx source') := by
  intro scalarAssignments arrayTemps arrayAssignments loopStmt
  induction wfuel generalizing source target with
  | zero =>
    simp only [runArrWhile, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, rfl⟩
    simp only [WhileLowerValid] at hValid
    have hgFalse : g.evalBool source = false := hValid
    have hg0 : evalZigLiteExpr target gOut = 0 := by
      by_cases h0 : evalZigLiteExpr target gOut = 0
      · exact h0
      · have ht := (lowerProp_correct pfx source target hAgree g gOut hG).mp h0
        rw [hgFalse] at ht; cases ht
    exact ⟨target, ZigLiteStmtExec.whileFalse hg0, fun _ => hAgree⟩
  | succ wfuel ih =>
    by_cases hg : g.evalBool source = true
    · have hgNe : evalZigLiteExpr target gOut ≠ 0 :=
        (lowerProp_correct pfx source target hAgree g gOut hG).mpr hg
      simp only [WhileLowerValid] at hValid
      obtain ⟨hBodyValid, hNextValid⟩ := hValid hg
      simp only [runArrWhile, hg, ↓reduceIte] at hRun
      cases hB : body.runAux fuel source with
      | none => simp [hB] at hRun
      | some p =>
        rcases p with ⟨stBody, rOpt⟩
        cases rOpt with
        | some r =>
          simp only [hB, Option.some.injEq, Prod.mk.injEq] at hRun
          rcases hRun with ⟨rfl, rfl⟩
          obtain ⟨mid, hBlock, _⟩ := hBody source target hAgree hBodyValid stBody (some r) hB
          have hBlockApp : ZigLiteBlockExec target
              (zblock (bodyCode ++ scalarTemps ++ arrayTemps ++ scalarAssignments ++ arrayAssignments))
              mid (expectedControl returnLabel (some r)) := by
            simp only [List.append_assoc]
            exact ZigLiteBlockExec.append_stop hBlock expectedControl_ne_normal
          exact ⟨mid, ZigLiteStmtExec.whileExit hgNe hBlockApp expectedControl_ne_normal,
            fun h => by cases h⟩
        | none =>
          simp only [hB] at hRun
          obtain ⟨mid, hBlock, hAgMid⟩ := hBody source target hAgree hBodyValid stBody none hB
          have hAgMid' := hAgMid rfl
          obtain ⟨mid2, hm2, hAgMid2⟩ :=
            arrLoopUpdates_exec pfx stBody mid hAgMid' updates arrUpdates scalarTemps hNodupS hNodupA hMap
          have hStep := hNextValid stBody hB
          obtain ⟨target', hRec, hAgOut⟩ := ih _ mid2 hAgMid2 hStep hRun
          simp only [expectedControl] at hBlock
          have hFullBody : ZigLiteBlockExec target
              (zblock (bodyCode ++ scalarTemps ++ arrayTemps ++ scalarAssignments ++ arrayAssignments))
              mid2 .normal := by
            dsimp only [arrayTemps, scalarAssignments, arrayAssignments]
            simp only [List.append_assoc]
            exact ZigLiteBlockExec.append_normal hBlock (by simpa [List.append_assoc] using hm2)
          exact ⟨target', ZigLiteStmtExec.whileTrue hgNe hFullBody hRec, hAgOut⟩
    · have hgFalse : g.evalBool source = false := by
        cases hb : g.evalBool source <;> simp_all
      simp only [runArrWhile, hgFalse, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hRun
      rcases hRun with ⟨rfl, rfl⟩
      have hg0 : evalZigLiteExpr target gOut = 0 := by
        by_cases h0 : evalZigLiteExpr target gOut = 0
        · exact h0
        · have ht := (lowerProp_correct pfx source target hAgree g gOut hG).mp h0
          rw [hgFalse] at ht; cases ht
      exact ⟨target, ZigLiteStmtExec.whileFalse hg0, fun _ => hAgree⟩

mutual
  def stmtMayWriteScalar (name : String) : ZigStmt → Prop
    | .assign (.ident target) _ => target = name
    | .constDecl target _ _ | .varDecl target _ _ => target = name
    | .block b | .indented _ b | .whileLoop _ b => blockMayWriteScalar name b
    | .ifElse _ y n => blockMayWriteScalar name y ∨ blockMayWriteScalar name n
    | .forRange idx _ _ b => idx = name ∨ name = s!"__hi_{idx}" ∨ blockMayWriteScalar name b
    | .constLabelledBlock res _ _ b => res = name ∨ blockMayWriteScalar name b
    | .arrayInitStores _ lenName _ => lenName = name
    | _ => False
  def blockMayWriteScalar (name : String) : ZigBlock → Prop
    | ⟨stmts⟩ => stmtsMayWriteScalar name stmts
  def stmtsMayWriteScalar (name : String) : List ZigStmt → Prop
    | [] => False
    | s :: ss => stmtMayWriteScalar name s ∨ stmtsMayWriteScalar name ss
end

private theorem stmtsMayWriteScalar_iff (name : String) (stmts : List ZigStmt) :
    stmtsMayWriteScalar name stmts ↔ ∃ s ∈ stmts, stmtMayWriteScalar name s := by
  induction stmts with
  | nil => simp [stmtsMayWriteScalar]
  | cons s ss ih =>
    simp only [stmtsMayWriteScalar, ih, List.mem_cons, exists_eq_or_imp]

theorem zigLite_preserves_scalar_mutual (name : String) :
    (∀ st b mid c, ZigLiteBlockExec st b mid c → ¬blockMayWriteScalar name b → mid.scalars name = st.scalars name) ∧
    (∀ st s mid c, ZigLiteStmtExec st s mid c → ¬stmtMayWriteScalar name s → mid.scalars name = st.scalars name) := by
  constructor
  · intro st b mid c h
    refine ZigLiteBlockExec.rec
      (motive_1 := fun st b mid c _ => ¬blockMayWriteScalar name b → mid.scalars name = st.scalars name)
      (motive_2 := fun st s mid c _ => ¬stmtMayWriteScalar name s → mid.scalars name = st.scalars name)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro st _; rfl
    · intro st mid body rest c _ hne ih hnot
      exact ih (fun h => hnot (Or.inl h))
    · intro st mid out body rest c _ _ ih1 ih2 hnot
      rw [ih2 (fun h => hnot (Or.inr h))]
      exact ih1 (fun h => hnot (Or.inl h))
    · intro st tgt val hnot
      simp only [stmtMayWriteScalar] at hnot
      simp [ZigLiteState.setScalar, Ne.symm hnot]
    · intro st dst src _; rfl
    · intro st idx val arr _; rfl
    · intro st tgt ty val hnot
      simp only [stmtMayWriteScalar] at hnot
      simp [ZigLiteState.setScalar, Ne.symm hnot]
    · intro st tgt ty src _; rfl
    · intro st tgt ty val hnot
      simp only [stmtMayWriteScalar] at hnot
      simp [ZigLiteState.setScalar, Ne.symm hnot]
    · intro st _ _; rfl
    · intro st _ _; rfl
    · intro st _ _ _; rfl
    · intro st _ _ _; rfl
    · intro st b mid c _ ih hnot; exact ih hnot
    · intro st g y n out c _ _ ih hnot; exact ih (fun h => hnot (Or.inl h))
    · intro st g y n out c _ _ ih hnot; exact ih (fun h => hnot (Or.inr h))
    · intro st g b _ _; rfl
    · intro st g b mid out c _ _ _ ih1 ih2 hnot
      rw [ih2 hnot, ih1 hnot]
    · intro st g b mid c _ _ _ ih hnot; exact ih hnot
    · intro st idx lo hi b mid c _ ih hnot
      simp only [stmtMayWriteScalar, not_or] at hnot
      have h1 := ih (by
        simp only [blockMayWriteScalar, stmtsMayWriteScalar, zblock, not_or]
        refine ⟨Ne.symm hnot.2.1, ?_, fun h => absurd h id⟩
        simp only [stmtMayWriteScalar, blockMayWriteScalar]
        intro h
        rw [stmtsMayWriteScalar_iff] at h
        rcases h with ⟨s', hs', hs''⟩
        rw [List.mem_append] at hs'
        rcases hs' with hs' | hs'
        · cases b with | mk stmts => exact hnot.2.2 ((stmtsMayWriteScalar_iff name stmts).mpr ⟨s', hs', hs''⟩)
        · simp only [List.mem_singleton] at hs'
          subst hs'
          exact hnot.1 hs'')
      rw [h1]
      simp [ZigLiteState.setScalar, Ne.symm hnot.1]
    · intro st res lbl ty b mid val _ ih hnot
      simp only [stmtMayWriteScalar, not_or] at hnot
      simp [ZigLiteState.setScalar, Ne.symm hnot.1, ih hnot.2]
    · intro st res lbl ty b mid val _ ih hnot
      exact ih (fun h => hnot (Or.inr h))
    · intro st res lbl ty b mid other val _ _ ih hnot
      exact ih (fun h => hnot (Or.inr h))
    · intro st spaces b out c _ ih hnot; exact ih hnot
    · intro st arrName lenName elems hnot
      simp only [stmtMayWriteScalar] at hnot
      simp [ZigLiteState.setScalar, ZigLiteState.initializeArray, ZigLiteState.setArray, Ne.symm hnot]
  · intro st s mid c h
    refine ZigLiteStmtExec.rec
      (motive_1 := fun st b mid c _ => ¬blockMayWriteScalar name b → mid.scalars name = st.scalars name)
      (motive_2 := fun st s mid c _ => ¬stmtMayWriteScalar name s → mid.scalars name = st.scalars name)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro st _; rfl
    · intro st mid body rest c _ hne ih hnot
      exact ih (fun h => hnot (Or.inl h))
    · intro st mid out body rest c _ _ ih1 ih2 hnot
      rw [ih2 (fun h => hnot (Or.inr h))]
      exact ih1 (fun h => hnot (Or.inl h))
    · intro st tgt val hnot
      simp only [stmtMayWriteScalar] at hnot
      simp [ZigLiteState.setScalar, Ne.symm hnot]
    · intro st dst src _; rfl
    · intro st idx val arr _; rfl
    · intro st tgt ty val hnot
      simp only [stmtMayWriteScalar] at hnot
      simp [ZigLiteState.setScalar, Ne.symm hnot]
    · intro st tgt ty src _; rfl
    · intro st tgt ty val hnot
      simp only [stmtMayWriteScalar] at hnot
      simp [ZigLiteState.setScalar, Ne.symm hnot]
    · intro st _ _; rfl
    · intro st _ _; rfl
    · intro st _ _ _; rfl
    · intro st _ _ _; rfl
    · intro st b mid c _ ih hnot; exact ih hnot
    · intro st g y n out c _ _ ih hnot; exact ih (fun h => hnot (Or.inl h))
    · intro st g y n out c _ _ ih hnot; exact ih (fun h => hnot (Or.inr h))
    · intro st g b _ _; rfl
    · intro st g b mid out c _ _ _ ih1 ih2 hnot
      rw [ih2 hnot, ih1 hnot]
    · intro st g b mid c _ _ _ ih hnot; exact ih hnot
    · intro st idx lo hi b mid c _ ih hnot
      simp only [stmtMayWriteScalar, not_or] at hnot
      have h1 := ih (by
        simp only [blockMayWriteScalar, stmtsMayWriteScalar, zblock, not_or]
        refine ⟨Ne.symm hnot.2.1, ?_, fun h => absurd h id⟩
        simp only [stmtMayWriteScalar, blockMayWriteScalar]
        intro h
        rw [stmtsMayWriteScalar_iff] at h
        rcases h with ⟨s', hs', hs''⟩
        rw [List.mem_append] at hs'
        rcases hs' with hs' | hs'
        · cases b with | mk stmts => exact hnot.2.2 ((stmtsMayWriteScalar_iff name stmts).mpr ⟨s', hs', hs''⟩)
        · simp only [List.mem_singleton] at hs'
          subst hs'
          exact hnot.1 hs'')
      rw [h1]
      simp [ZigLiteState.setScalar, Ne.symm hnot.1]
    · intro st res lbl ty b mid val _ ih hnot
      simp only [stmtMayWriteScalar, not_or] at hnot
      simp [ZigLiteState.setScalar, Ne.symm hnot.1, ih hnot.2]
    · intro st res lbl ty b mid val _ ih hnot
      exact ih (fun h => hnot (Or.inr h))
    · intro st res lbl ty b mid other val _ _ ih hnot
      exact ih (fun h => hnot (Or.inr h))
    · intro st spaces b out c _ ih hnot; exact ih hnot
    · intro st arrName lenName elems hnot
      simp only [stmtMayWriteScalar] at hnot
      simp [ZigLiteState.setScalar, ZigLiteState.initializeArray, ZigLiteState.setArray, Ne.symm hnot]

private theorem scalarTemps_not_writes_hi (pfx : String) (idx : Nat)
    (updates : List (Nat × ArrExpr)) (temps : List ZigStmt)
    (hMap : updates.mapM (fun (id, value) => do
      return ZigStmt.constDecl s!"{pfx}__loop_tmp_{id}" none (← lowerExpr pfx value)) = .ok temps) :
    ∀ s ∈ temps, ¬stmtMayWriteScalar s!"{pfx}__hi_{idx}" s := by
  induction updates generalizing temps with
  | nil =>
    simp [List.mapM_nil, pure, Except.pure] at hMap; subst temps; intro _ h; exact nomatch h
  | cons hd tl ih =>
    obtain ⟨id, e⟩ := hd
    rw [List.mapM_cons] at hMap
    cases he : lowerExpr pfx e with
    | error _ => simp [he, bind, Except.bind] at hMap
    | ok eo =>
      cases htl : tl.mapM (fun (id, value) => do
          return ZigStmt.constDecl s!"{pfx}__loop_tmp_{id}" none (← lowerExpr pfx value)) with
      | error _ =>
        have htl' := htl
        simp only [bind, Except.bind, pure, Except.pure] at htl'
        simp only [he, bind, Except.bind, pure, Except.pure] at hMap
        rw [htl'] at hMap
        cases hMap
      | ok tlTemps =>
        have htl' := htl
        simp only [bind, Except.bind, pure, Except.pure] at htl'
        simp only [he, bind, Except.bind, pure, Except.pure] at hMap
        rw [htl'] at hMap
        injection hMap with hTemps
        subst hTemps
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · simp only [stmtMayWriteScalar]
          intro hEq
          have hl := congrArg String.toList hEq
          simp only [toString, String.toList_append, List.append_assoc] at hl
          have h1 := List.append_cancel_left hl
          have h2 := congrArg (List.head? ∘ List.drop 2) h1
          simp only [Function.comp_apply] at h2
          cases h2
        · exact ih tlTemps htl s hs

theorem lowerArr_for_loop_exec (pfx : String)
    (returnLabel : Option String) (needByte : Bool) (fuel : Nat)
    (idx : Nat) (hiV : Nat) (body : ArrFlow) (bodyCode : List ZigStmt)
    (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat))
    (scalarTemps : List ZigStmt)
    (hNodupS : (updates.map Prod.fst).Nodup)
    (hNodupA : (arrUpdates.map Prod.fst).Nodup)
    (hIdxNotIn : idx ∉ updates.map Prod.fst)
    (hMap : updates.mapM (fun (id, value) => do
      return ZigStmt.constDecl s!"{pfx}__loop_tmp_{id}" none (← lowerExpr pfx value)) = .ok scalarTemps)
    (hBody : ∀ st tgt, tgt.Agrees pfx st → ArrFlowLowerValid needByte fuel body st →
      ∀ st' r, body.runAux fuel st = some (st', r) →
        ∃ tgt', ZigLiteBlockExec tgt (zblock bodyCode) tgt' (expectedControl returnLabel r) ∧
          (r = none → tgt'.Agrees pfx st' ∧ tgt'.scalars s!"{pfx}__hi_{idx}" = tgt.scalars s!"{pfx}__hi_{idx}"))
    (steps : Nat) (st source' : ArrState) (res : Option Nat) (target : ZigLiteState)
    (hAgree : target.Agrees pfx st)
    (hHi : target.scalars s!"{pfx}__hi_{idx}" = hiV)
    (hValid : ForLowerValid needByte fuel idx body updates arrUpdates steps hiV st)
    (hRun : runArrFor idx (body.runAux fuel) updates arrUpdates steps st = some (source', res)) :
    let scalarAssignments := updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__loop_tmp_{id}")
    let arrayTemps := arrUpdates.flatMap fun (dst, src) => [
      ZigStmt.constDecl s!"{pfx}__loop_arr_{dst}" none (arrIdent pfx src),
      ZigStmt.constDecl s!"{pfx}__loop_len_{dst}" none (ident (lenName pfx src))]
    let arrayAssignments := arrUpdates.flatMap fun (dst, _) => [
      assign (arrName pfx dst) (ident s!"{pfx}__loop_arr_{dst}"),
      assign (lenName pfx dst) (ident s!"{pfx}__loop_len_{dst}")]
    let guard := ZigExpr.binBare .lt (localIdent pfx idx) (ident s!"{pfx}__hi_{idx}")
    let increment := assign (localName pfx idx) (.binBare .add (localIdent pfx idx) (.natural 1))
    let loopStmt := ZigStmt.whileLoop guard
      (zblock (bodyCode ++ scalarTemps ++ arrayTemps ++ scalarAssignments ++ arrayAssignments ++ [increment]))
    ∃ target', ZigLiteStmtExec target loopStmt target' (expectedControl returnLabel res) ∧
      (res = none → target'.Agrees pfx source') := by
  intro scalarAssignments arrayTemps arrayAssignments guard increment loopStmt
  induction steps generalizing st target with
  | zero =>
    simp only [runArrFor, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, rfl⟩
    simp only [ForLowerValid] at hValid
    have hNotLt : ¬(st.1 idx < hiV) := hValid
    have hg0 : evalZigLiteExpr target guard = 0 := by
      simp only [guard, evalZigLiteExpr, evalZigBin, localIdent, ident]
      rw [hAgree.1 idx, hHi]
      simp [hNotLt]
    exact ⟨target, ZigLiteStmtExec.whileFalse hg0, fun _ => hAgree⟩
  | succ steps ih =>
    simp only [ForLowerValid] at hValid
    obtain ⟨hLt, hBodyValid, hNextValid⟩ := hValid
    have hgNe : evalZigLiteExpr target guard ≠ 0 := by
      simp only [guard, evalZigLiteExpr, evalZigBin, localIdent, ident]
      rw [hAgree.1 idx, hHi]
      simp [hLt]
    simp only [runArrFor] at hRun
    cases hB : body.runAux fuel st with
    | none => simp [hB] at hRun
    | some p =>
      rcases p with ⟨stBody, rOpt⟩
      cases rOpt with
      | some r =>
        simp only [hB, Option.some.injEq, Prod.mk.injEq] at hRun
        rcases hRun with ⟨rfl, rfl⟩
        obtain ⟨mid, hBlock, _⟩ := hBody st target hAgree hBodyValid stBody (some r) hB
        have hBlockApp : ZigLiteBlockExec target
            (zblock (bodyCode ++ scalarTemps ++ arrayTemps ++ scalarAssignments ++ arrayAssignments ++ [increment]))
            mid (expectedControl returnLabel (some r)) := by
          simp only [List.append_assoc]
          exact ZigLiteBlockExec.append_stop hBlock expectedControl_ne_normal
        exact ⟨mid, ZigLiteStmtExec.whileExit hgNe hBlockApp expectedControl_ne_normal,
          fun h => by cases h⟩
      | none =>
        simp only [hB] at hRun
        obtain ⟨mid, hBlock, hAgMid⟩ := hBody st target hAgree hBodyValid stBody none hB
        obtain ⟨hAgMid', hHiMid⟩ := hAgMid rfl
        obtain ⟨hIdxEq, hStepValid⟩ := hNextValid stBody hB
        obtain ⟨mid2, hm2, hAgMid2⟩ :=
          arrLoopUpdates_exec pfx stBody mid hAgMid' updates arrUpdates scalarTemps hNodupS hNodupA hMap
        -- Note: `arrLoopUpdates_exec` doesn't touch `s!"{pfx}__hi_{idx}"`, and `increment` increments `localName pfx idx`
        let mid3 := mid2.setScalar (localName pfx idx) (stBody.1 idx + 1)
        have hInc : ZigLiteStmtExec mid2 increment mid3 .normal := by
          have hIdxVal : mid2.scalars (localName pfx idx) = stBody.1 idx := by
            rw [hAgMid2.1 idx]
            simp only [applyArrScalarUpdates]
            have hNone : (updates.map fun (id, e) => (id, e.eval stBody)).find? (fun p => p.1 == idx) = none := by
              rw [List.find?_eq_none]
              intro q hq
              obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
              simp only [beq_iff_eq]
              intro heq
              exact hIdxNotIn (heq ▸ List.mem_map.mpr ⟨q0, hq0, rfl⟩)
            rw [hNone]
          have hs := ZigLiteStmtExec.assignScalar (st := mid2) (name := localName pfx idx)
            (value := .binBare .add (localIdent pfx idx) (.natural 1))
          dsimp only [increment, assign, localIdent, evalZigLiteExpr, evalZigBin, ident, mid3] at hs ⊢
          rw [hIdxVal] at hs
          exact hs
        have hAgMid3 : mid3.Agrees pfx
            (applyArrScalarUpdates ((idx, .add (.var idx) (.const 1)) :: updates) stBody,
              applyArrEnvUpdates arrUpdates stBody.2) := by
          have h := agrees_setScalar_local hAgMid2 idx (stBody.1 idx + 1)
          have hEqEnv : updateEnv (applyArrScalarUpdates updates stBody) idx (stBody.1 idx + 1) =
              applyArrScalarUpdates ((idx, .add (.var idx) (.const 1)) :: updates) stBody := by
            funext k
            simp only [updateEnv, applyArrScalarUpdates, List.map_cons, List.find?_cons, ArrExpr.eval]
            by_cases hk : idx = k
            · subst hk; simp
            · simp [beq_false_of_ne hk, Ne.symm hk]
          simpa [mid3, hEqEnv] using h
        have hHiMid2 : mid2.scalars s!"{pfx}__hi_{idx}" = hiV := by
          have hNotWrite : ¬blockMayWriteScalar s!"{pfx}__hi_{idx}"
              (zblock (scalarTemps ++ arrayTemps ++ scalarAssignments ++ arrayAssignments)) := by
            intro hW
            simp only [blockMayWriteScalar, zblock, stmtsMayWriteScalar_iff] at hW
            rcases hW with ⟨s, hs, h⟩
            simp only [List.mem_append] at hs
            rcases hs with ((hs | hs) | hs) | hs
            · exact absurd h (scalarTemps_not_writes_hi pfx idx updates scalarTemps hMap s hs)
            · simp only [arrayTemps, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with ⟨⟨dst, src⟩, _, rfl | rfl⟩ <;>
                (simp [stmtMayWriteScalar] at h
                 have hl := congrArg String.toList h
                 simp only [toString, String.toList_append, List.append_assoc] at hl
                 have hc := congrArg (fun l => (l.drop 2).head?) (List.append_cancel_left hl)
                 simp at hc)
            · simp only [scalarAssignments, List.mem_map] at hs
              rcases hs with ⟨⟨id, _⟩, _, rfl⟩
              simp [stmtMayWriteScalar, assign] at h
              exact (tempName_ne_localName pfx "__hi_" idx id rfl).symm h
            · simp only [arrayAssignments, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with ⟨⟨dst, _⟩, _, rfl | rfl⟩
              · simp [stmtMayWriteScalar, assign, arrName] at h
                have hl := congrArg String.toList h
                simp only [toString, String.toList_append, List.append_assoc] at hl
                have hc := congrArg (fun l => (l.drop 2).head?) (List.append_cancel_left hl)
                simp at hc
              · simp [stmtMayWriteScalar, assign] at h
                exact (tempName_ne_lenName pfx "__hi_" idx dst rfl).symm h
          rw [(zigLite_preserves_scalar_mutual s!"{pfx}__hi_{idx}").1 _ _ _ _ hm2 hNotWrite, hHiMid, hHi]
        have hHiMid3 : mid3.scalars s!"{pfx}__hi_{idx}" = hiV := by
          have hne : s!"{pfx}__hi_{idx}" ≠ localName pfx idx :=
            tempName_ne_localName pfx "__hi_" idx idx rfl
          simp only [mid3, ZigLiteState.setScalar]
          rw [ite_eq_right hne]
          exact hHiMid2
        obtain ⟨target', hRec, hAgOut⟩ := ih _ mid3 hAgMid3 hHiMid3 hStepValid hRun
        have hm2' : ZigLiteBlockExec mid
            (zblock (scalarTemps ++ (arrayTemps ++ (scalarAssignments ++ (arrayAssignments ++ [increment])))))
            mid3 .normal := by
          have h1 := ZigLiteBlockExec.append_normal hm2 (ZigLiteBlockExec.continue hInc (ZigLiteBlockExec.nil _))
          simpa only [List.append_assoc] using h1
        have hFullBody : ZigLiteBlockExec target
            (zblock (bodyCode ++ scalarTemps ++ arrayTemps ++ scalarAssignments ++ arrayAssignments ++ [increment]))
            mid3 .normal := by
          have h2 := ZigLiteBlockExec.append_normal hBlock hm2'
          simpa only [List.append_assoc] using h2
        exact ⟨target', ZigLiteStmtExec.whileTrue hgNe hFullBody hRec, hAgOut⟩

/-! ## Soundness of `lowerFlow` (`lowerFlow_correct`) -/

def ZigLiteState.AgreesFlow (pfx : String) (env : Nat → Nat) (target : ZigLiteState) : Prop :=
  ∀ id, target.scalars (localName pfx id) = env id

private theorem agreesFlow_setScalar_local {pfx : String} {env : Nat → Nat} {target : ZigLiteState}
    (hAgree : target.AgreesFlow pfx env) (id v : Nat) :
    (target.setScalar (localName pfx id) v).AgreesFlow pfx (PointLaws.update env id v) := by
  intro k
  simp only [ZigLiteState.setScalar, PointLaws.update]
  by_cases hk : k = id
  · subst hk; simp
  · have hne : localName pfx k ≠ localName pfx id := fun h => hk (localName_inj pfx h)
    simp [hne, hAgree k, hk]

def FlowExprSafe (env : Nat → Nat) : LawAutoProver.LawExpr → Prop
  | .var _ | .const _ => True
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b | .shiftLeft a b | .shiftRight a b
  | .min a b | .max a b => FlowExprSafe env a ∧ FlowExprSafe env b
  | .mulConst _ e => FlowExprSafe env e
  | .wrap bits (.shiftRight lhs amount) =>
    FlowExprSafe env lhs ∧ FlowExprSafe env amount ∧
    (amount.eval env < bits ∨ lhs.eval env < 2 ^ bits)
  | .wrap bits (.sub (.add lhs (.const modulus)) rhs) =>
    FlowExprSafe env lhs ∧ FlowExprSafe env rhs ∧
    (modulus = 2 ^ bits → rhs.eval env < 2 ^ bits)
  | .wrap _ e => FlowExprSafe env e

private theorem lowerFlowExpr_min_eq_default (pfx : String) (a b : LawAutoProver.LawExpr)
    (h1 : ¬(∃ x y cap, a = .add x y ∧ b = .const cap))
    (h2 : ¬(∃ cap x y, a = .const cap ∧ b = .add x y))
    (h3 : ¬(∃ x y cap, a = .mul x y ∧ b = .const cap))
    (h4 : ¬(∃ cap x y, a = .const cap ∧ b = .mul x y)) :
    lowerFlowExpr pfx (.min a b) =
      (do let ao ← lowerFlowExpr pfx a; let bo ← lowerFlowExpr pfx b; pure (.min ao bo)) := by
  cases a <;> cases b <;> simp_all [lowerFlowExpr]

private theorem lowerFlowExpr_wrap_eq_default (pfx : String) (bits : Nat) (a : LawAutoProver.LawExpr)
    (h1 : ¬(∃ lhs amt, a = .shiftLeft lhs amt))
    (h2 : ¬(∃ lhs amt, a = .shiftRight lhs amt))
    (h3 : ¬(∃ lhs mod rhs, a = .sub (.add lhs (.const mod)) rhs))
    (h4 : ¬(∃ x y, a = .add x y))
    (h5 : ¬(∃ x y, a = .mul x y)) :
    lowerFlowExpr pfx (.wrap bits a) =
      (do let ao ← lowerFlowExpr pfx a; pure (.wrapCast bits ao)) := by
  cases a with
  | sub x rhs =>
    cases x with
    | add lhs y => cases y <;> simp_all [lowerFlowExpr]
    | _ => simp_all [lowerFlowExpr]
  | _ => simp_all [lowerFlowExpr]

private theorem lowerFlowExpr_eq_eval (pfx : String) (env : Nat → Nat) (target : ZigLiteState)
    (hAgree : target.AgreesFlow pfx env) :
    ∀ n (e : LawAutoProver.LawExpr), sizeOf e = n →
      ∀ out, lowerFlowExpr pfx e = .ok out → FlowExprSafe env e →
        evalZigLiteExpr target out = e.eval env := by
  intro n
  refine Nat.strongRecOn (motive := fun k => ∀ e : LawAutoProver.LawExpr, sizeOf e = k →
    ∀ out, lowerFlowExpr pfx e = .ok out → FlowExprSafe env e →
      evalZigLiteExpr target out = e.eval env) n ?_
  intro k ih e hk out hLower hSafe
  have ihSub : ∀ sub : LawAutoProver.LawExpr, sizeOf sub < sizeOf e →
      ∀ outS, lowerFlowExpr pfx sub = .ok outS → FlowExprSafe env sub →
        evalZigLiteExpr target outS = sub.eval env :=
    fun sub hlt outS hS hSS => ih (sizeOf sub) (hk ▸ hlt) sub rfl outS hS hSS
  cases e with
  | var id =>
    simp [lowerFlowExpr] at hLower; subst out
    simpa [evalZigLiteExpr, localIdent, ident, LawAutoProver.LawExpr.eval] using hAgree id
  | const m =>
    simp [lowerFlowExpr] at hLower; subst out; rfl
  | add a b =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihSub a (by simp +arith) ao ha hSafe.1
        have h2 := ihSub b (by simp +arith) bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawExpr.eval, h1, h2]
  | sub a b =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihSub a (by simp +arith) ao ha hSafe.1
        have h2 := ihSub b (by simp +arith) bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawExpr.eval, h1, h2]
  | mulConst c a =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
      subst out
      have h1 := ihSub a (by simp +arith) ao ha hSafe
      simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawExpr.eval, h1]
  | mul a b =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihSub a (by simp +arith) ao ha hSafe.1
        have h2 := ihSub b (by simp +arith) bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawExpr.eval, h1, h2]
  | div a b =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihSub a (by simp +arith) ao ha hSafe.1
        have h2 := ihSub b (by simp +arith) bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawExpr.eval, h1, h2]
  | mod a b =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihSub a (by simp +arith) ao ha hSafe.1
        have h2 := ihSub b (by simp +arith) bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawExpr.eval, h1, h2]
  | bitAnd a b =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihSub a (by simp +arith) ao ha hSafe.1
        have h2 := ihSub b (by simp +arith) bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawExpr.eval, h1, h2]
  | bitOr a b =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihSub a (by simp +arith) ao ha hSafe.1
        have h2 := ihSub b (by simp +arith) bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawExpr.eval, h1, h2]
  | bitXor a b =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihSub a (by simp +arith) ao ha hSafe.1
        have h2 := ihSub b (by simp +arith) bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawExpr.eval, h1, h2]
  | shiftLeft a b =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihSub a (by simp +arith) ao ha hSafe.1
        have h2 := ihSub b (by simp +arith) bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawExpr.eval, h1, h2, Nat.shiftLeft_eq]
  | shiftRight a b =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihSub a (by simp +arith) ao ha hSafe.1
        have h2 := ihSub b (by simp +arith) bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawExpr.eval, h1, h2, Nat.shiftRight_eq_div_pow]
  | wrap bits a =>
    by_cases hSL : ∃ lhs amt, a = .shiftLeft lhs amt
    · rcases hSL with ⟨lhs, amt, rfl⟩
      conv at hLower => lhs; unfold lowerFlowExpr
      cases hl : lowerFlowExpr pfx lhs with
      | error _ => simp [hl, bind, Except.bind] at hLower
      | ok lo =>
        cases ha : lowerFlowExpr pfx amt with
        | error _ => simp [hl, ha, bind, Except.bind] at hLower
        | ok ao =>
          simp only [hl, ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
          subst out
          have h1 := ihSub lhs (by simp +arith) lo hl hSafe.1
          have h2 := ihSub amt (by simp +arith) ao ha hSafe.2
          simp only [evalZigLiteExpr, LawAutoProver.LawExpr.eval, h1, h2]
          split
          · rename_i hge
            have hpow : 2 ^ bits ∣ 2 ^ amt.eval env := Nat.pow_dvd_pow 2 hge
            exact Eq.symm (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hpow (Nat.dvd_mul_left _ _)))
          · rw [Nat.shiftLeft_eq]
    · by_cases hSR : ∃ lhs amt, a = .shiftRight lhs amt
      · rcases hSR with ⟨lhs, amt, rfl⟩
        conv at hLower => lhs; unfold lowerFlowExpr
        cases hl : lowerFlowExpr pfx lhs with
        | error _ => simp [hl, bind, Except.bind] at hLower
        | ok lo =>
          cases ha : lowerFlowExpr pfx amt with
          | error _ => simp [hl, ha, bind, Except.bind] at hLower
          | ok ao =>
            simp only [hl, ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
            subst out
            have h1 := ihSub lhs (by simp +arith) lo hl hSafe.1
            have h2 := ihSub amt (by simp +arith) ao ha hSafe.2.1
            simp only [evalZigLiteExpr, LawAutoProver.LawExpr.eval, h1, h2]
            split
            · rename_i hge
              rcases hSafe.2.2 with hlt | hlt
              · omega
              · have hpow : 2 ^ bits ≤ 2 ^ amt.eval env := Nat.pow_le_pow_right (by omega) hge
                have hdiv : lhs.eval env / 2 ^ amt.eval env = 0 :=
                  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)
                rw [hdiv, Nat.zero_mod]
            · rw [Nat.shiftRight_eq_div_pow]
      · by_cases hSub : ∃ lhs mod rhs, a = .sub (.add lhs (.const mod)) rhs
        · rcases hSub with ⟨lhs, modulus, rhs, rfl⟩
          conv at hLower => lhs; unfold lowerFlowExpr
          split at hLower
          · rename_i hNe
            cases hx : lowerFlowExpr pfx (.sub (.add lhs (.const modulus)) rhs) with
            | error _ => simp [hx, bind, Except.bind] at hLower
            | ok xo =>
              simp only [hx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst out
              have h1 := ihSub (.sub (.add lhs (.const modulus)) rhs) (by simp +arith) xo hx
                ⟨⟨hSafe.1, trivial⟩, hSafe.2.1⟩
              simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, h1]
          · rename_i hEq
            have hMod : modulus = 2 ^ bits := by simpa using hEq
            cases hl : lowerFlowExpr pfx lhs with
            | error _ => simp [hl, bind, Except.bind] at hLower
            | ok lo =>
              cases hr : lowerFlowExpr pfx rhs with
              | error _ => simp [hl, hr, bind, Except.bind] at hLower
              | ok ro =>
                simp only [hl, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
                subst out
                have h1 := ihSub lhs (by simp +arith) lo hl hSafe.1
                have h2 := ihSub rhs (by simp +arith) ro hr hSafe.2.1
                have hRlt : rhs.eval env < 2 ^ bits := hSafe.2.2 hMod
                simp only [evalZigLiteExpr, LawAutoProver.LawExpr.eval, h1, h2, hMod]
                rw [Nat.mod_eq_of_lt hRlt]
                have hDiv := Nat.div_add_mod (lhs.eval env) (2 ^ bits)
                have hSubEq : lhs.eval env % 2 ^ bits + 2 ^ bits - rhs.eval env +
                    2 ^ bits * (lhs.eval env / 2 ^ bits) = lhs.eval env + 2 ^ bits - rhs.eval env := by
                  omega
                have := congrArg (· % 2 ^ bits) hSubEq
                simpa [Nat.add_mod, Nat.mul_mod_right] using this
        · by_cases hAdd : ∃ x y, a = .add x y
          · rcases hAdd with ⟨x, y, rfl⟩
            conv at hLower => lhs; unfold lowerFlowExpr
            cases hx : lowerFlowExpr pfx x with
            | error _ => simp [hx, bind, Except.bind] at hLower
            | ok xo =>
              cases hy : lowerFlowExpr pfx y with
              | error _ => simp [hx, hy, bind, Except.bind] at hLower
              | ok yo =>
                simp only [hx, hy, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
                subst out
                have h1 := ihSub x (by simp +arith) xo hx hSafe.1
                have h2 := ihSub y (by simp +arith) yo hy hSafe.2
                simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, h1, h2]
          · by_cases hMul : ∃ x y, a = .mul x y
            · rcases hMul with ⟨x, y, rfl⟩
              conv at hLower => lhs; unfold lowerFlowExpr
              cases hx : lowerFlowExpr pfx x with
              | error _ => simp [hx, bind, Except.bind] at hLower
              | ok xo =>
                cases hy : lowerFlowExpr pfx y with
                | error _ => simp [hx, hy, bind, Except.bind] at hLower
                | ok yo =>
                  simp only [hx, hy, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
                  subst out
                  have h1 := ihSub x (by simp +arith) xo hx hSafe.1
                  have h2 := ihSub y (by simp +arith) yo hy hSafe.2
                  simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, h1, h2]
            · rw [lowerFlowExpr_wrap_eq_default pfx bits a hSL hSR hSub hAdd hMul] at hLower
              cases ha : lowerFlowExpr pfx a with
              | error _ => simp [ha, bind, Except.bind] at hLower
              | ok ao =>
                simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
                subst out
                have hSafeA : FlowExprSafe env a := by
                  cases a with
                  | sub x rhs =>
                    cases x with
                    | add lhs y =>
                      cases y with
                      | const m => exact False.elim (hSub ⟨lhs, m, rhs, rfl⟩)
                      | _ => exact hSafe
                    | _ => exact hSafe
                  | shiftLeft lhs amt => exact False.elim (hSL ⟨lhs, amt, rfl⟩)
                  | shiftRight lhs amt => exact False.elim (hSR ⟨lhs, amt, rfl⟩)
                  | _ => exact hSafe
                have h1 := ihSub a (by simp +arith) ao ha hSafeA
                simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, h1]
  | min a b =>
    by_cases h1 : ∃ x y cap, a = .add x y ∧ b = .const cap
    · rcases h1 with ⟨x, y, cap, rfl, rfl⟩
      conv at hLower => lhs; unfold lowerFlowExpr
      dsimp only at hLower
      split at hLower
      · rename_i hCap
        cases hx : lowerFlowExpr pfx x with
        | error _ => simp [hx, bind, Except.bind] at hLower
        | ok xo =>
          cases hy : lowerFlowExpr pfx y with
          | error _ => simp [hx, hy, bind, Except.bind] at hLower
          | ok yo =>
            simp only [hx, hy, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
            subst out
            have hx1 := ihSub x (by simp +arith) xo hx hSafe.1.1
            have hy1 := ihSub y (by simp +arith) yo hy hSafe.1.2
            have hCap' : 2 ^ Nat.log2 (cap + 1) - 1 = cap := (beq_iff_eq.mp hCap).symm
            simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, hx1, hy1, hCap']
      · cases ha : lowerFlowExpr pfx (.add x y) with
        | error _ => simp [ha, bind, Except.bind] at hLower
        | ok ao =>
          simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
          subst out
          have ha1 := ihSub (.add x y) (by simp +arith) ao ha hSafe.1
          simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, ha1]
    · by_cases h2 : ∃ cap x y, a = .const cap ∧ b = .add x y
      · rcases h2 with ⟨cap, x, y, rfl, rfl⟩
        conv at hLower => lhs; unfold lowerFlowExpr
        dsimp only at hLower
        split at hLower
        · rename_i hCap
          cases hx : lowerFlowExpr pfx x with
          | error _ => simp [hx, bind, Except.bind] at hLower
          | ok xo =>
            cases hy : lowerFlowExpr pfx y with
            | error _ => simp [hx, hy, bind, Except.bind] at hLower
            | ok yo =>
              simp only [hx, hy, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst out
              have hx1 := ihSub x (by simp +arith) xo hx hSafe.2.1
              have hy1 := ihSub y (by simp +arith) yo hy hSafe.2.2
              have hCap' : 2 ^ Nat.log2 (cap + 1) - 1 = cap := (beq_iff_eq.mp hCap).symm
              simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, hx1, hy1, hCap', Nat.min_comm]
        · cases hb : lowerFlowExpr pfx (.add x y) with
          | error _ => simp [hb, bind, Except.bind] at hLower
          | ok bo =>
            simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
            subst out
            have hb1 := ihSub (.add x y) (by simp +arith) bo hb hSafe.2
            simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, hb1, Nat.min_comm]
      · by_cases h3 : ∃ x y cap, a = .mul x y ∧ b = .const cap
        · rcases h3 with ⟨x, y, cap, rfl, rfl⟩
          conv at hLower => lhs; unfold lowerFlowExpr
          dsimp only at hLower
          split at hLower
          · rename_i hCap
            cases hx : lowerFlowExpr pfx x with
            | error _ => simp [hx, bind, Except.bind] at hLower
            | ok xo =>
              cases hy : lowerFlowExpr pfx y with
              | error _ => simp [hx, hy, bind, Except.bind] at hLower
              | ok yo =>
                simp only [hx, hy, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
                subst out
                have hx1 := ihSub x (by simp +arith) xo hx hSafe.1.1
                have hy1 := ihSub y (by simp +arith) yo hy hSafe.1.2
                have hCap' : 2 ^ Nat.log2 (cap + 1) - 1 = cap := (beq_iff_eq.mp hCap).symm
                simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, hx1, hy1, hCap']
          · cases ha : lowerFlowExpr pfx (.mul x y) with
            | error _ => simp [ha, bind, Except.bind] at hLower
            | ok ao =>
              simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst out
              have ha1 := ihSub (.mul x y) (by simp +arith) ao ha hSafe.1
              simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, ha1]
        · by_cases h4 : ∃ cap x y, a = .const cap ∧ b = .mul x y
          · rcases h4 with ⟨cap, x, y, rfl, rfl⟩
            conv at hLower => lhs; unfold lowerFlowExpr
            dsimp only at hLower
            split at hLower
            · rename_i hCap
              cases hx : lowerFlowExpr pfx x with
              | error _ => simp [hx, bind, Except.bind] at hLower
              | ok xo =>
                cases hy : lowerFlowExpr pfx y with
                | error _ => simp [hx, hy, bind, Except.bind] at hLower
                | ok yo =>
                  simp only [hx, hy, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
                  subst out
                  have hx1 := ihSub x (by simp +arith) xo hx hSafe.2.1
                  have hy1 := ihSub y (by simp +arith) yo hy hSafe.2.2
                  have hCap' : 2 ^ Nat.log2 (cap + 1) - 1 = cap := (beq_iff_eq.mp hCap).symm
                  simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, hx1, hy1, hCap', Nat.min_comm]
            · cases hb : lowerFlowExpr pfx (.mul x y) with
              | error _ => simp [hb, bind, Except.bind] at hLower
              | ok bo =>
                simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
                subst out
                have hb1 := ihSub (.mul x y) (by simp +arith) bo hb hSafe.2
                simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, hb1, Nat.min_comm]
          · rw [lowerFlowExpr_min_eq_default pfx a b h1 h2 h3 h4] at hLower
            cases ha : lowerFlowExpr pfx a with
            | error _ => simp [ha, bind, Except.bind] at hLower
            | ok ao =>
              cases hb : lowerFlowExpr pfx b with
              | error _ => simp [ha, hb, bind, Except.bind] at hLower
              | ok bo =>
                simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
                subst out
                have ha1 := ihSub a (by simp +arith) ao ha hSafe.1
                have hb1 := ihSub b (by simp +arith) bo hb hSafe.2
                simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, ha1, hb1]
  | max a b =>
    conv at hLower => lhs; unfold lowerFlowExpr
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihSub a (by simp +arith) ao ha hSafe.1
        have h2 := ihSub b (by simp +arith) bo hb hSafe.2
        simp [evalZigLiteExpr, LawAutoProver.LawExpr.eval, h1, h2]

theorem lowerFlowExpr_correct (pfx : String) (env : Nat → Nat) (target : ZigLiteState)
    (hAgree : target.AgreesFlow pfx env) (e : LawAutoProver.LawExpr) (out : ZigExpr)
    (hLower : lowerFlowExpr pfx e = .ok out) (hSafe : FlowExprSafe env e) :
    evalZigLiteExpr target out = e.eval env :=
  lowerFlowExpr_eq_eval pfx env target hAgree (sizeOf e) e rfl out hLower hSafe

def FlowPropSafe (env : Nat → Nat) : LawAutoProver.LawProp → Prop
  | .tt | .ff => True
  | .eq a b | .ne a b | .le a b | .lt a b => FlowExprSafe env a ∧ FlowExprSafe env b
  | .not p => FlowPropSafe env p
  | .and p q | .or p q => FlowPropSafe env p ∧ FlowPropSafe env q
  | .imp _ _ => False

theorem lowerFlowProp_correct (pfx : String) (env : Nat → Nat) (target : ZigLiteState)
    (hAgree : target.AgreesFlow pfx env) (p : LawAutoProver.LawProp) (out : ZigExpr)
    (hLower : lowerFlowProp pfx p = .ok out) (hSafe : FlowPropSafe env p) :
    evalZigLiteExpr target out ≠ 0 ↔ p.evalBool env = true := by
  induction p generalizing out with
  | tt =>
    simp [lowerFlowProp] at hLower; subst out
    simp [evalZigLiteExpr, LawAutoProver.LawProp.evalBool]
  | ff =>
    simp [lowerFlowProp] at hLower; subst out
    simp [evalZigLiteExpr, LawAutoProver.LawProp.evalBool]
  | eq a b =>
    simp only [lowerFlowProp] at hLower
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := lowerFlowExpr_correct pfx env target hAgree a ao ha hSafe.1
        have h2 := lowerFlowExpr_correct pfx env target hAgree b bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawProp.evalBool, h1, h2]
  | ne a b =>
    simp only [lowerFlowProp] at hLower
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := lowerFlowExpr_correct pfx env target hAgree a ao ha hSafe.1
        have h2 := lowerFlowExpr_correct pfx env target hAgree b bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawProp.evalBool, h1, h2]
  | le a b =>
    simp only [lowerFlowProp] at hLower
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := lowerFlowExpr_correct pfx env target hAgree a ao ha hSafe.1
        have h2 := lowerFlowExpr_correct pfx env target hAgree b bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawProp.evalBool, h1, h2]
  | lt a b =>
    simp only [lowerFlowProp] at hLower
    cases ha : lowerFlowExpr pfx a with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hb : lowerFlowExpr pfx b with
      | error _ => simp [ha, hb, bind, Except.bind] at hLower
      | ok bo =>
        simp only [ha, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := lowerFlowExpr_correct pfx env target hAgree a ao ha hSafe.1
        have h2 := lowerFlowExpr_correct pfx env target hAgree b bo hb hSafe.2
        simp [evalZigLiteExpr, evalZigBin, LawAutoProver.LawProp.evalBool, h1, h2]
  | not p ih =>
    simp only [lowerFlowProp] at hLower
    cases hp : lowerFlowProp pfx p with
    | error _ => simp [hp, bind, Except.bind] at hLower
    | ok po =>
      simp only [hp, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
      subst out
      have h1 := ih po hp hSafe
      simp [evalZigLiteExpr, LawAutoProver.LawProp.evalBool, h1]
  | and p q ihp ihq =>
    simp only [lowerFlowProp] at hLower
    cases hp : lowerFlowProp pfx p with
    | error _ => simp [hp, bind, Except.bind] at hLower
    | ok po =>
      cases hq : lowerFlowProp pfx q with
      | error _ => simp [hp, hq, bind, Except.bind] at hLower
      | ok qo =>
        simp only [hp, hq, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihp po hp hSafe.1
        have h2 := ihq qo hq hSafe.2
        simp [evalZigLiteExpr, LawAutoProver.LawProp.evalBool, h1, h2]
  | or p q ihp ihq =>
    simp only [lowerFlowProp] at hLower
    cases hp : lowerFlowProp pfx p with
    | error _ => simp [hp, bind, Except.bind] at hLower
    | ok po =>
      cases hq : lowerFlowProp pfx q with
      | error _ => simp [hp, hq, bind, Except.bind] at hLower
      | ok qo =>
        simp only [hp, hq, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst out
        have h1 := ihp po hp hSafe.1
        have h2 := ihq qo hq hSafe.2
        simp only [evalZigLiteExpr, LawAutoProver.LawProp.evalBool, h1, h2]
        cases LawAutoProver.LawProp.evalBool env p <;> simp
  | imp _ _ => cases hSafe

def ZigLiteState.AgreesFnEnv (fnEnv : FnEnv) (target : ZigLiteState) : Prop :=
  ∀ callee args, target.fns s!"fn_{callee}" args = fnEnv callee args

def expectedFlowControl (returnLabel : Option String) :
    PointLaws.ExecResult PointLaws.Env → ZigLiteControl
  | .ret v => match returnLabel with | some lbl => .broken lbl v | none => .returned v
  | .cont _ => .normal

private theorem expectedFlowControl_ret_ne_normal (returnLabel : Option String) (v : Nat) :
    expectedFlowControl returnLabel (.ret v) ≠ .normal := by
  cases returnLabel <;> simp [expectedFlowControl]

def flowWrittenVars : Flow → List Nat
  | .ret _ | .cont | .unreachable _ => []
  | .bind id _ next | .castWidth id _ _ _ next | .floatBin id _ _ _ _ next
  | .callBind id _ _ next => id :: flowWrittenVars next
  | .branch _ yes no => flowWrittenVars yes ++ flowWrittenVars no
  | .ifJoin _ yes no next => flowWrittenVars yes ++ flowWrittenVars no ++ flowWrittenVars next
  | .whileLoop _ _ _ _ body updates next
  | .whileUnmeasured _ _ _ body updates next =>
    flowWrittenVars body ++ updates.map Prod.fst ++ flowWrittenVars next
  | .forRange idx _ _ _ _ body updates next =>
    idx :: (flowWrittenVars body ++ updates.map Prod.fst ++ flowWrittenVars next)
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next =>
    flowWrittenVars next

def flowForIndices : Flow → List Nat
  | .ret _ | .cont | .unreachable _ => []
  | .bind _ _ next | .castWidth _ _ _ _ next | .floatBin _ _ _ _ _ next
  | .callBind _ _ _ next => flowForIndices next
  | .branch _ yes no => flowForIndices yes ++ flowForIndices no
  | .ifJoin _ yes no next => flowForIndices yes ++ flowForIndices no ++ flowForIndices next
  | .whileLoop _ _ _ _ body _ next
  | .whileUnmeasured _ _ _ body _ next => flowForIndices body ++ flowForIndices next
  | .forRange idx _ _ _ _ body _ next => idx :: (flowForIndices body ++ flowForIndices next)
  | .obligations _ next | .assertion _ _ next | .application _ _ _ _ next =>
    flowForIndices next

def FlowUpdatesSafe (env : Nat → Nat) (updates : List (Nat × LawAutoProver.LawExpr)) : Prop :=
  ∀ p ∈ updates, FlowExprSafe env p.2

def FlowSafe (needByte : Bool) : Flow → (Nat → Nat) → Prop
  | .ret value, env => FlowExprSafe env value ∧ (needByte = true → value.eval env < 256)
  | .cont, _ => True
  | .unreachable _, _ => False
  | .bind id value next, env =>
    FlowExprSafe env value ∧ FlowSafe needByte next (PointLaws.update env id (value.eval env))
  | .castWidth id src dst value next, env =>
    FlowExprSafe env value ∧
      FlowSafe needByte next (PointLaws.update env id (PointLaws.castWidthValue src dst (value.eval env)))
  | .floatBin id kind op lhs rhs next, env =>
    FlowExprSafe env lhs ∧ FlowExprSafe env rhs ∧
      FlowSafe needByte next (PointLaws.update env id (PointLaws.floatBinValue kind op (lhs.eval env) (rhs.eval env)))
  | .callBind _ _ args next, env =>
    (∀ a ∈ args, FlowExprSafe env a) ∧ ∀ env', FlowSafe needByte next env'
  | .branch guard yes no, env =>
    FlowPropSafe env guard ∧ FlowSafe needByte yes env ∧ FlowSafe needByte no env
  | .ifJoin guard yes no next, env =>
    FlowPropSafe env guard ∧ FlowSafe needByte yes env ∧ FlowSafe needByte no env ∧
      ∀ env', FlowSafe needByte next env'
  | .whileLoop guard _ _ _ body updates next, env =>
    FlowPropSafe env guard ∧ (updates.map Prod.fst).Nodup ∧
      (∀ env', FlowPropSafe env' guard ∧ FlowSafe needByte body env' ∧
        FlowUpdatesSafe env' updates ∧ FlowSafe needByte next env')
  | .whileUnmeasured guard _ _ body updates next, env =>
    FlowPropSafe env guard ∧ (updates.map Prod.fst).Nodup ∧
      (∀ env', FlowPropSafe env' guard ∧ FlowSafe needByte body env' ∧
        FlowUpdatesSafe env' updates ∧ FlowSafe needByte next env')
  | .forRange idx lo hi _ _ body updates next, env =>
    FlowExprSafe env lo ∧ FlowExprSafe env hi ∧
      FlowExprSafe (PointLaws.update env idx (lo.eval env)) hi ∧
      hi.eval (PointLaws.update env idx (lo.eval env)) = hi.eval env ∧
      idx ∉ flowWrittenVars body ∧ idx ∉ flowForIndices body ∧
      idx ∉ updates.map Prod.fst ∧ (updates.map Prod.fst).Nodup ∧
      (∀ env', FlowSafe needByte body env' ∧ FlowUpdatesSafe env' updates ∧
        FlowSafe needByte next env')
  | .obligations _ next, env | .assertion _ _ next, env | .application _ _ _ _ next, env =>
    FlowSafe needByte next env

private theorem zigLite_preserves_fns_mutual :
    (∀ st b mid c, ZigLiteBlockExec st b mid c → mid.fns = st.fns) ∧
    (∀ st s mid c, ZigLiteStmtExec st s mid c → mid.fns = st.fns) := by
  constructor
  · intro st b mid c h
    refine ZigLiteBlockExec.rec
      (motive_1 := fun st _ mid _ _ => mid.fns = st.fns)
      (motive_2 := fun st _ mid _ _ => mid.fns = st.fns)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals intros; simp_all [ZigLiteState.setScalar, ZigLiteState.setArray, ZigLiteState.initializeArray]
  · intro st s mid c h
    refine ZigLiteStmtExec.rec
      (motive_1 := fun st _ mid _ _ => mid.fns = st.fns)
      (motive_2 := fun st _ mid _ _ => mid.fns = st.fns)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals intros; simp_all [ZigLiteState.setScalar, ZigLiteState.setArray, ZigLiteState.initializeArray]

private theorem lowerFlowTemps_not_writes_u (pfx : String) (id : Nat) :
    ∀ updates temps, id ∉ updates.map Prod.fst → lowerFlowTemps pfx updates = .ok temps →
      ∀ s ∈ temps, ¬stmtMayWriteScalar s!"{pfx}__u_{id}" s := by
  intro updates
  induction updates with
  | nil =>
    intro temps _ h _ hs
    simp [lowerFlowTemps] at h; subst temps; cases hs
  | cons r rs ih =>
    rcases r with ⟨rid, rval⟩
    intro temps hNotMem h s hs
    simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
    simp only [lowerFlowTemps] at h
    cases hr : lowerFlowExpr pfx rval with
    | error _ => simp [hr, bind, Except.bind] at h
    | ok ro =>
      cases hrs : lowerFlowTemps pfx rs with
      | error _ => simp [hr, hrs, bind, Except.bind] at h
      | ok rso =>
        simp only [hr, hrs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst temps
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · simp [stmtMayWriteScalar]
          intro hEq
          exact hNotMem.1 hEq.symm
        · exact ih rso hNotMem.2 hrs s hs

private theorem flowUpdates_temps_exec (pfx : String) (env : Nat → Nat) (target : ZigLiteState)
    (hAgree : target.AgreesFlow pfx env)
    (updates : List (Nat × LawAutoProver.LawExpr)) (temps : List ZigStmt)
    (hNodup : (updates.map Prod.fst).Nodup)
    (hSafe : FlowUpdatesSafe env updates)
    (hMap : lowerFlowTemps pfx updates = .ok temps) :
    ∃ mid, ZigLiteBlockExec target (zblock temps) mid .normal ∧
      mid.AgreesFlow pfx env ∧
      mid.fns = target.fns ∧
      (∀ p ∈ updates, mid.scalars s!"{pfx}__u_{p.1}" = p.2.eval env) := by
  induction updates generalizing target temps env with
  | nil =>
    simp [lowerFlowTemps] at hMap; subst temps
    exact ⟨target, ZigLiteBlockExec.nil target, hAgree, rfl, fun _ h => by cases h⟩
  | cons p ps ih =>
    rcases p with ⟨id, val⟩
    simp only [lowerFlowTemps] at hMap
    cases hv : lowerFlowExpr pfx val with
    | error _ => simp [hv, bind, Except.bind] at hMap
    | ok vo =>
      cases hps : lowerFlowTemps pfx ps with
      | error _ => simp [hv, hps, bind, Except.bind] at hMap
      | ok tps =>
        simp only [hv, hps, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hMap
        subst temps
        have hVal : evalZigLiteExpr target vo = val.eval env :=
          lowerFlowExpr_correct pfx env target hAgree val vo hv (hSafe (id, val) (by simp))
        let mid1 := target.setScalar s!"{pfx}__u_{id}" (val.eval env)
        have hStmt : ZigLiteStmtExec target (ZigStmt.constDecl s!"{pfx}__u_{id}" (some .u64) vo) mid1 .normal := by
          simpa [mid1, hVal] using ZigLiteStmtExec.constDecl (st := target) (name := s!"{pfx}__u_{id}")
            (ty := some .u64) (value := vo)
        have hAg1 : mid1.AgreesFlow pfx env := by
          intro k
          have hne : localName pfx k ≠ s!"{pfx}__u_{id}" :=
            (tempName_ne_localName pfx "__u_" id k rfl).symm
          dsimp only [mid1, ZigLiteState.setScalar]
          rw [ite_eq_right_iff.mpr (fun heq => absurd heq hne)]
          exact hAgree k
        have hNodup' : (ps.map Prod.fst).Nodup := (List.nodup_cons.mp hNodup).2
        have hSafe' : FlowUpdatesSafe env ps := fun q hq => hSafe q (by simp [hq])
        obtain ⟨mid, hBlock, hAgOut, hFns, hVals⟩ := ih env mid1 hAg1 tps hNodup' hSafe' hps
        refine ⟨mid, ZigLiteBlockExec.continue hStmt hBlock, hAgOut, hFns, ?_⟩
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · have hNotW : ¬blockMayWriteScalar s!"{pfx}__u_{id}" (zblock tps) := by
            intro hW
            simp only [blockMayWriteScalar, zblock, stmtsMayWriteScalar_iff] at hW
            rcases hW with ⟨s, hs, hsW⟩
            exact lowerFlowTemps_not_writes_u pfx id ps tps (List.nodup_cons.mp hNodup).1 hps s hs hsW
          have hPres := zigLite_preserves_scalar_mutual s!"{pfx}__u_{id}" |>.1 mid1 (zblock tps) mid .normal hBlock hNotW
          rw [hPres]
          simp [mid1, ZigLiteState.setScalar]
        · exact hVals q hq

private theorem flowUpdates_assigns_exec (pfx : String) (env : Nat → Nat) (target : ZigLiteState)
    (hAgree : target.AgreesFlow pfx env)
    (updates : List (Nat × Nat))
    (hNodup : (updates.map Prod.fst).Nodup)
    (hTemps : ∀ p ∈ updates, target.scalars s!"{pfx}__u_{p.1}" = p.2) :
    ∃ mid, ZigLiteBlockExec target
        (zblock (updates.map fun p => assign (localName pfx p.1) (ident s!"{pfx}__u_{p.1}")))
        mid .normal ∧
      mid.AgreesFlow pfx (fun k =>
        match updates.find? (fun p => p.1 == k) with
        | some (_, v) => v
        | none => env k) ∧
      mid.fns = target.fns := by
  induction updates generalizing target env with
  | nil =>
    simp [List.map_nil]
    exact ⟨target, ZigLiteBlockExec.nil target, hAgree, rfl⟩
  | cons p ps ih =>
    rcases p with ⟨id, v⟩
    simp only [List.map_cons]
    let mid1 := target.setScalar (localName pfx id) v
    have hStmt : ZigLiteStmtExec target (assign (localName pfx id) (ident s!"{pfx}__u_{id}")) mid1 .normal := by
      have hT : target.scalars (toString pfx ++ toString "__u_" ++ id.repr) = v := hTemps (id, v) (by simp)
      simpa [mid1, assign, ident, evalZigLiteExpr, hT] using
        ZigLiteStmtExec.assignScalar (st := target) (name := localName pfx id) (value := ident s!"{pfx}__u_{id}")
    have hAg1 : mid1.AgreesFlow pfx (PointLaws.update env id v) := by
      intro k
      by_cases hk : k = id
      · subst hk; simp [mid1, ZigLiteState.setScalar, PointLaws.update]
      · have hne : localName pfx k ≠ localName pfx id := fun h => hk (localName_inj pfx h)
        simp [mid1, ZigLiteState.setScalar, PointLaws.update, hne, hk, hAgree k]
    have hNodup' : (ps.map Prod.fst).Nodup := (List.nodup_cons.mp hNodup).2
    have hTemps' : ∀ q ∈ ps, mid1.scalars s!"{pfx}__u_{q.1}" = q.2 := by
      intro q hq
      have hne : toString pfx ++ toString "__u_" ++ q.1.repr ≠ localName pfx id :=
        tempName_ne_localName pfx "__u_" q.1 id rfl
      have hq' : mid1.scalars (toString pfx ++ toString "__u_" ++ q.1.repr) = q.2 := by
        simpa [mid1, ZigLiteState.setScalar, hne] using hTemps q (by simp [hq])
      exact hq'
    obtain ⟨mid, hBlock, hAgOut, hFns⟩ := ih (PointLaws.update env id v) mid1 hAg1 hNodup' hTemps'
    refine ⟨mid, ZigLiteBlockExec.continue hStmt hBlock, ?_, hFns⟩
    intro k
    rw [hAgOut k]
    simp only [List.find?_cons]
    by_cases hk : id = k
    · subst hk
      have hNone : ps.find? (fun p => p.1 == id) = none := by
        rw [List.find?_eq_none]
        intro q hq
        simp only [beq_iff_eq]
        intro heq
        exact (List.nodup_cons.mp hNodup).1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      simp [PointLaws.update, hNone]
    · simp [beq_false_of_ne hk, PointLaws.update, Ne.symm hk]

private theorem flowUpdates_exec (pfx : String) (env : Nat → Nat) (target : ZigLiteState)
    (hAgree : target.AgreesFlow pfx env)
    (updates : List (Nat × LawAutoProver.LawExpr)) (temps : List ZigStmt)
    (hNodup : (updates.map Prod.fst).Nodup)
    (hSafe : FlowUpdatesSafe env updates)
    (hMap : lowerFlowTemps pfx updates = .ok temps) :
    ∃ mid, ZigLiteBlockExec target
        (zblock (if updates.isEmpty then [] else
          [.block (zblock (temps ++ updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")))]))
        mid .normal ∧
      mid.AgreesFlow pfx (PointLaws.applyUpdates updates env) ∧
      mid.fns = target.fns := by
  cases updates with
  | nil =>
    simp [lowerFlowTemps] at hMap; subst temps
    exact ⟨target, ZigLiteBlockExec.nil target, hAgree, rfl⟩
  | cons p ps =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨mid1, hTemps, hAg1, hFns1, hVals⟩ :=
      flowUpdates_temps_exec pfx env target hAgree (p :: ps) temps hNodup hSafe hMap
    let vals := (p :: ps).map fun q => (q.1, q.2.eval env)
    have hNodupV : (vals.map Prod.fst).Nodup := by
      simpa [vals, List.map_map, Function.comp_def] using hNodup
    have hTempsV : ∀ q ∈ vals, mid1.scalars s!"{pfx}__u_{q.1}" = q.2 := by
      intro q hq
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
      exact hVals q0 hq0
    obtain ⟨mid, hAssigns, hAg2, hFns2⟩ := flowUpdates_assigns_exec pfx env mid1 hAg1 vals hNodupV hTempsV
    have hAssignsEq : (vals.map fun q => assign (localName pfx q.1) (ident s!"{pfx}__u_{q.1}")) =
        ((p :: ps).map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")) := by
      simp [vals, List.map_map]
    rw [hAssignsEq] at hAssigns
    have hBlock := ZigLiteBlockExec.append_normal hTemps hAssigns
    refine ⟨mid, ZigLiteBlockExec.continue (ZigLiteStmtExec.block hBlock) (ZigLiteBlockExec.nil mid), ?_, hFns2.trans hFns1⟩
    intro k
    rw [hAg2 k]
    dsimp [PointLaws.applyUpdates, PointLaws.argumentsEnv, PointLaws.updatesSubst]
    have hFindMap : ∀ xs : List (Nat × LawAutoProver.LawExpr),
        (xs.map fun q => (q.1, q.2.eval env)).find? (fun p => p.1 == k) =
          (xs.find? (fun p => p.1 == k)).map (fun q => (q.1, q.2.eval env)) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons q qs ih =>
        simp only [List.map_cons, List.find?_cons]
        by_cases hq : q.1 == k <;> simp [hq, ih]
    dsimp only [vals]
    rw [hFindMap (p :: ps)]
    cases (p :: ps).find? (fun p => p.1 == k) <;> rfl

private theorem nat_toString_count_underscore (n : Nat) :
    (toString n).toList.count '_' = 0 :=
  List.count_eq_zero.mpr (fun h => (nat_toString_no_alpha n '_' h).2.1 rfl)

private theorem hi_localName_ne_localName (pfx : String) (idx id : Nat) :
    s!"__hi_{localName pfx idx}" ≠ localName pfx id := by
  intro h
  have hc := congrArg (fun s => s.toList.count '_') h
  simp only [localName, toString, String.toList_append, List.count_append] at hc
  have h1 := nat_toString_count_underscore idx
  have h2 := nat_toString_count_underscore id
  simp only [toString] at h1 h2
  have hHiC : ("__hi_".toList.count '_') = 3 := by decide
  have hLC : ("local_".toList.count '_') = 1 := by decide
  rw [h1, h2, hHiC, hLC] at hc
  omega

private theorem hi_localName_ne_uName (pfx : String) (idx id : Nat) :
    s!"__hi_{localName pfx idx}" ≠ s!"{pfx}__u_{id}" := by
  intro h
  have hc := congrArg (fun s => s.toList.count '_') h
  simp only [localName, toString, String.toList_append, List.count_append] at hc
  have h1 := nat_toString_count_underscore idx
  have h2 := nat_toString_count_underscore id
  simp only [toString] at h1 h2
  have hHiC : ("__hi_".toList.count '_') = 3 := by decide
  have hLC : ("local_".toList.count '_') = 1 := by decide
  have hUC : ("__u_".toList.count '_') = 3 := by decide
  rw [h1, h2, hHiC, hLC, hUC] at hc
  omega

private theorem lowerFlowTemps_not_writes_hi (pfx : String) (idx : Nat) :
    ∀ updates temps, lowerFlowTemps pfx updates = .ok temps →
      ∀ s ∈ temps, ¬stmtMayWriteScalar s!"__hi_{localName pfx idx}" s := by
  intro updates
  induction updates with
  | nil =>
    intro temps h _ hs
    simp [lowerFlowTemps] at h; subst temps; cases hs
  | cons q qs ih =>
    rcases q with ⟨qid, qval⟩
    intro temps h s hs
    simp only [lowerFlowTemps] at h
    cases hq : lowerFlowExpr pfx qval with
    | error _ => simp [hq, bind, Except.bind] at h
    | ok qo =>
      cases hqs : lowerFlowTemps pfx qs with
      | error _ => simp [hq, hqs, bind, Except.bind] at h
      | ok qso =>
        simp only [hq, hqs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst temps
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · simp [stmtMayWriteScalar]
          exact (hi_localName_ne_uName pfx idx qid).symm
        · exact ih qso hqs s hs

private theorem hi_localName_inj (pfx : String) {idx1 idx2 : Nat}
    (h : s!"__hi_{localName pfx idx1}" = s!"__hi_{localName pfx idx2}") : idx1 = idx2 := by
  have hl := congrArg String.toList h
  simp only [toString, String.toList_append] at hl
  exact localName_inj pfx (String.ext (List.append_cancel_left hl))

private theorem lowerFlowM_not_writes_hi (castU8 : Bool) (pfx : String) (returnLabel : Option String)
    (idx : Nat) :
    ∀ f code, idx ∉ flowForIndices f → lowerFlowM castU8 pfx returnLabel f = .ok code →
      ¬stmtsMayWriteScalar s!"__hi_{localName pfx idx}" code := by
  intro f
  induction f with
  | ret value =>
    intro code _ hLower
    simp only [lowerFlowM] at hLower
    cases hv : lowerFlowExpr pfx value with
    | error _ => simp [hv, bind, Except.bind] at hLower
    | ok vo =>
      simp only [hv, bind, Except.bind] at hLower
      cases returnLabel with
      | some lbl =>
        simp only [pure, Except.pure, Except.ok.injEq] at hLower; subst code
        simp [stmtsMayWriteScalar, stmtMayWriteScalar]
      | none =>
        simp only [pure, Except.pure, Except.ok.injEq] at hLower; subst code
        cases castU8 <;> simp [stmtsMayWriteScalar, stmtMayWriteScalar]
  | cont =>
    intro code _ hLower
    simp [lowerFlowM] at hLower; subst code; simp [stmtsMayWriteScalar]
  | unreachable locals =>
    intro code _ hLower
    simp [lowerFlowM] at hLower; subst code; simp [stmtsMayWriteScalar, stmtMayWriteScalar]
  | bind id value next ih =>
    intro code hNot hLower
    simp only [flowForIndices] at hNot
    simp only [lowerFlowM] at hLower
    cases hv : lowerFlowExpr pfx value with
    | error _ => simp [hv, bind, Except.bind] at hLower
    | ok vo =>
      cases hn : lowerFlowM castU8 pfx returnLabel next with
      | error _ => simp [hv, hn, bind, Except.bind] at hLower
      | ok ncode =>
        simp only [hv, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst code
        simp only [stmtsMayWriteScalar, stmtMayWriteScalar, assign, not_or]
        exact ⟨(hi_localName_ne_localName pfx idx id).symm, ih ncode hNot hn⟩
  | castWidth id src dst value next ih =>
    intro code hNot hLower
    simp only [flowForIndices] at hNot
    simp only [lowerFlowM] at hLower
    cases hv : lowerFlowExpr pfx value with
    | error _ => simp [hv, bind, Except.bind] at hLower
    | ok vo =>
      cases hn : lowerFlowM castU8 pfx returnLabel next with
      | error _ => simp [hv, hn, bind, Except.bind] at hLower
      | ok ncode =>
        simp only [hv, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst code
        simp only [stmtsMayWriteScalar, stmtMayWriteScalar, assign, not_or]
        exact ⟨(hi_localName_ne_localName pfx idx id).symm, ih ncode hNot hn⟩
  | floatBin id kind op lhs rhs next ih =>
    intro code hNot hLower
    simp only [flowForIndices] at hNot
    simp only [lowerFlowM] at hLower
    cases hl : lowerFlowExpr pfx lhs with
    | error _ => simp [hl, bind, Except.bind] at hLower
    | ok lo =>
      cases hr : lowerFlowExpr pfx rhs with
      | error _ => simp [hl, hr, bind, Except.bind] at hLower
      | ok ro =>
        cases hn : lowerFlowM castU8 pfx returnLabel next with
        | error _ => simp [hl, hr, hn, bind, Except.bind] at hLower
        | ok ncode =>
          simp only [hl, hr, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
          subst code
          simp only [stmtsMayWriteScalar, stmtMayWriteScalar, assign, not_or]
          exact ⟨(hi_localName_ne_localName pfx idx id).symm, ih ncode hNot hn⟩
  | callBind id callee args next ih =>
    intro code hNot hLower
    simp only [flowForIndices] at hNot
    simp only [lowerFlowM] at hLower
    cases ha : args.mapM (lowerFlowExpr pfx) with
    | error _ => simp [ha, bind, Except.bind] at hLower
    | ok ao =>
      cases hn : lowerFlowM castU8 pfx returnLabel next with
      | error _ => simp [ha, hn, bind, Except.bind] at hLower
      | ok ncode =>
        simp only [ha, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
        subst code
        simp only [stmtsMayWriteScalar, stmtMayWriteScalar, assign, not_or]
        exact ⟨(hi_localName_ne_localName pfx idx id).symm, ih ncode hNot hn⟩
  | branch guard yes no ihYes ihNo =>
    intro code hNot hLower
    simp only [flowForIndices, List.mem_append, not_or] at hNot
    simp only [lowerFlowM] at hLower
    cases hg : lowerFlowProp pfx guard with
    | error _ => simp [hg, bind, Except.bind] at hLower
    | ok go =>
      cases hy : lowerFlowM castU8 pfx returnLabel yes with
      | error _ => simp [hg, hy, bind, Except.bind] at hLower
      | ok ycode =>
        cases hn : lowerFlowM castU8 pfx returnLabel no with
        | error _ => simp [hg, hy, hn, bind, Except.bind] at hLower
        | ok ncode =>
          simp only [hg, hy, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
          subst code
          simp only [stmtsMayWriteScalar, stmtMayWriteScalar, blockMayWriteScalar, zblock, not_or, or_false]
          exact ⟨ihYes ycode hNot.1 hy, ihNo ncode hNot.2 hn⟩
  | ifJoin guard yes no next ihYes ihNo ihNext =>
    intro code hNot hLower
    simp only [flowForIndices, List.mem_append, not_or] at hNot
    simp only [lowerFlowM] at hLower
    cases hg : lowerFlowProp pfx guard with
    | error _ => simp [hg, bind, Except.bind] at hLower
    | ok go =>
      cases hy : lowerFlowM castU8 pfx returnLabel yes with
      | error _ => simp [hg, hy, bind, Except.bind] at hLower
      | ok ycode =>
        cases hn : lowerFlowM castU8 pfx returnLabel no with
        | error _ => simp [hg, hy, hn, bind, Except.bind] at hLower
        | ok ncode =>
          cases hnx : lowerFlowM castU8 pfx returnLabel next with
          | error _ => simp [hg, hy, hn, hnx, bind, Except.bind] at hLower
          | ok nxcode =>
            simp only [hg, hy, hn, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
            subst code
            simp only [stmtsMayWriteScalar, stmtMayWriteScalar, blockMayWriteScalar, zblock, not_or]
            exact ⟨⟨ihYes ycode hNot.1.1 hy, ihNo ncode hNot.1.2 hn⟩, ihNext nxcode hNot.2 hnx⟩
  | whileLoop guard modified invariants measure body updates next ihBody ihNext =>
    intro code hNot hLower
    simp only [flowForIndices, List.mem_append, not_or] at hNot
    simp only [lowerFlowM] at hLower
    cases hg : lowerFlowProp pfx guard with
    | error _ => simp [hg, bind, Except.bind] at hLower
    | ok go =>
      cases hb : lowerFlowM castU8 pfx returnLabel body with
      | error _ => simp [hg, hb, bind, Except.bind] at hLower
      | ok bcode =>
        cases hu : lowerFlowTemps pfx updates with
        | error _ => simp [hg, hb, hu, bind, Except.bind] at hLower
        | ok temps =>
          cases hnx : lowerFlowM castU8 pfx returnLabel next with
          | error _ => simp [hg, hb, hu, hnx, bind, Except.bind] at hLower
          | ok nxcode =>
            simp only [hg, hb, hu, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
            subst code
            simp only [stmtsMayWriteScalar, stmtMayWriteScalar, blockMayWriteScalar, zblock, not_or]
            refine ⟨?_, ihNext nxcode hNot.2 hnx⟩
            rw [stmtsMayWriteScalar_iff]
            rintro ⟨s, hs, hsW⟩
            rw [List.mem_append] at hs
            rcases hs with hs | hs
            · exact ihBody bcode hNot.1 hb ((stmtsMayWriteScalar_iff _ _).mpr ⟨s, hs, hsW⟩)
            · cases updates with
              | nil => simp at hs
              | cons u us =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hs
                subst hs
                simp only [stmtMayWriteScalar, blockMayWriteScalar] at hsW
                rw [stmtsMayWriteScalar_iff] at hsW
                rcases hsW with ⟨s', hs', hs'W⟩
                rw [List.mem_append] at hs'
                rcases hs' with hs' | hs'
                · exact lowerFlowTemps_not_writes_hi pfx idx (u :: us) temps hu s' hs' hs'W
                · simp only [List.mem_map] at hs'
                  rcases hs' with ⟨⟨id, _⟩, _, rfl⟩
                  simp [stmtMayWriteScalar, assign] at hs'W
                  exact absurd hs'W.symm (hi_localName_ne_localName pfx idx id)
  | whileUnmeasured guard modified invariants body updates next ihBody ihNext =>
    intro code hNot hLower
    simp only [flowForIndices, List.mem_append, not_or] at hNot
    simp only [lowerFlowM] at hLower
    cases hg : lowerFlowProp pfx guard with
    | error _ => simp [hg, bind, Except.bind] at hLower
    | ok go =>
      cases hb : lowerFlowM castU8 pfx returnLabel body with
      | error _ => simp [hg, hb, bind, Except.bind] at hLower
      | ok bcode =>
        cases hu : lowerFlowTemps pfx updates with
        | error _ => simp [hg, hb, hu, bind, Except.bind] at hLower
        | ok temps =>
          cases hnx : lowerFlowM castU8 pfx returnLabel next with
          | error _ => simp [hg, hb, hu, hnx, bind, Except.bind] at hLower
          | ok nxcode =>
            simp only [hg, hb, hu, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
            subst code
            simp only [stmtsMayWriteScalar, stmtMayWriteScalar, blockMayWriteScalar, zblock, not_or]
            refine ⟨?_, ihNext nxcode hNot.2 hnx⟩
            rw [stmtsMayWriteScalar_iff]
            rintro ⟨s, hs, hsW⟩
            rw [List.mem_append] at hs
            rcases hs with hs | hs
            · exact ihBody bcode hNot.1 hb ((stmtsMayWriteScalar_iff _ _).mpr ⟨s, hs, hsW⟩)
            · cases updates with
              | nil => simp at hs
              | cons u us =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hs
                subst hs
                simp only [stmtMayWriteScalar, blockMayWriteScalar] at hsW
                rw [stmtsMayWriteScalar_iff] at hsW
                rcases hsW with ⟨s', hs', hs'W⟩
                rw [List.mem_append] at hs'
                rcases hs' with hs' | hs'
                · exact lowerFlowTemps_not_writes_hi pfx idx (u :: us) temps hu s' hs' hs'W
                · simp only [List.mem_map] at hs'
                  rcases hs' with ⟨⟨id, _⟩, _, rfl⟩
                  simp [stmtMayWriteScalar, assign] at hs'W
                  exact absurd hs'W.symm (hi_localName_ne_localName pfx idx id)
  | forRange idx' lo hi modified invariants body updates next ihBody ihNext =>
    intro code hNot hLower
    simp only [flowForIndices, List.mem_cons, List.mem_append, not_or] at hNot
    simp only [lowerFlowM] at hLower
    cases hlo : lowerFlowExpr pfx lo with
    | error _ => simp [hlo, bind, Except.bind] at hLower
    | ok loE =>
      cases hhi : lowerFlowExpr pfx hi with
      | error _ => simp [hlo, hhi, bind, Except.bind] at hLower
      | ok hiE =>
        cases hb : lowerFlowM castU8 pfx returnLabel body with
        | error _ => simp [hlo, hhi, hb, bind, Except.bind] at hLower
        | ok bcode =>
          cases hu : lowerFlowTemps pfx updates with
          | error _ => simp [hlo, hhi, hb, hu, bind, Except.bind] at hLower
          | ok temps =>
            cases hnx : lowerFlowM castU8 pfx returnLabel next with
            | error _ => simp [hlo, hhi, hb, hu, hnx, bind, Except.bind] at hLower
            | ok nxcode =>
              simp only [hlo, hhi, hb, hu, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst code
              simp only [List.singleton_append, stmtsMayWriteScalar, stmtMayWriteScalar, blockMayWriteScalar, zblock, not_or]
              refine ⟨⟨(hi_localName_ne_localName pfx idx idx').symm,
                  fun h => hNot.1 (hi_localName_inj pfx h), ?_⟩, ihNext nxcode hNot.2.2 hnx⟩
              rw [stmtsMayWriteScalar_iff]
              rintro ⟨s, hs, hsW⟩
              rw [List.mem_append] at hs
              rcases hs with hs | hs
              · exact ihBody bcode hNot.2.1 hb ((stmtsMayWriteScalar_iff _ _).mpr ⟨s, hs, hsW⟩)
              · cases updates with
                | nil => simp at hs
                | cons u us =>
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hs
                  subst hs
                  simp only [stmtMayWriteScalar, blockMayWriteScalar] at hsW
                  rw [stmtsMayWriteScalar_iff] at hsW
                  rcases hsW with ⟨s', hs', hs'W⟩
                  rw [List.mem_append] at hs'
                  rcases hs' with hs' | hs'
                  · exact lowerFlowTemps_not_writes_hi pfx idx (u :: us) temps hu s' hs' hs'W
                  · simp only [List.mem_map] at hs'
                    rcases hs' with ⟨⟨id, _⟩, _, rfl⟩
                    simp [stmtMayWriteScalar, assign] at hs'W
                    exact absurd hs'W.symm (hi_localName_ne_localName pfx idx id)
  | obligations _ next ih | assertion _ _ next ih | application _ _ _ _ next ih =>
    intro code hNot hLower
    simp only [lowerFlowM] at hLower
    exact ih code hNot hLower

private theorem flow_preserves_unwritten (fnEnv : FnEnv) (x : Nat)
    (f : Flow) (env : PointLaws.Env) (res : PointLaws.ExecResult PointLaws.Env)
    (h : Flow.Evaluates fnEnv f env res) (hNot : x ∉ flowWrittenVars f) :
    ∀ env', res = .cont env' → env' x = env x := by
  refine Flow.Evaluates.rec
    (motive_1 := fun f env res _ => x ∉ flowWrittenVars f → ∀ env', res = .cont env' → env' x = env x)
    (motive_2 := fun idx body updates steps env res _ =>
      x ≠ idx → x ∉ flowWrittenVars body → x ∉ updates.map Prod.fst →
      ∀ env', res = .cont env' → env' x = env x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hNot
  · intro _ _ _ _ hC; cases hC
  · intro _ _ _ hC; cases hC; rfl
  · intro _ _ _ _ hC; cases hC
  · intro env id val next res _ ih hNot env' hC
    simp only [flowWrittenVars, List.mem_cons, not_or] at hNot
    rw [ih hNot.2 env' hC]
    simp [PointLaws.update, hNot.1]
  · intro env id src dst val next res _ ih hNot env' hC
    simp only [flowWrittenVars, List.mem_cons, not_or] at hNot
    rw [ih hNot.2 env' hC]
    simp [PointLaws.update, hNot.1]
  · intro env id kind op lhs rhs next res _ ih hNot env' hC
    simp only [flowWrittenVars, List.mem_cons, not_or] at hNot
    rw [ih hNot.2 env' hC]
    simp [PointLaws.update, hNot.1]
  · intro env id callee args next res _ ih hNot env' hC
    simp only [flowWrittenVars, List.mem_cons, not_or] at hNot
    rw [ih hNot.2 env' hC]
    simp [PointLaws.update, hNot.1]
  · intro _ _ _ _ _ _ _ ih hNot env' hC
    simp only [flowWrittenVars, List.mem_append, not_or] at hNot
    exact ih hNot.1 env' hC
  · intro _ _ _ _ _ _ _ ih hNot env' hC
    simp only [flowWrittenVars, List.mem_append, not_or] at hNot
    exact ih hNot.2 env' hC
  · intros; contradiction
  · intros; contradiction
  · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 hNot env' hC
    simp only [flowWrittenVars, List.mem_append, not_or] at hNot
    rw [ih2 hNot.2 env' hC, ih1 hNot.1.1 _ rfl]
  · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 hNot env' hC
    simp only [flowWrittenVars, List.mem_append, not_or] at hNot
    rw [ih2 hNot.2 env' hC, ih1 hNot.1.2 _ rfl]
  · intro _ _ _ _ _ _ _ _ _ _ _ ih hNot env' hC
    simp only [flowWrittenVars, List.mem_append, not_or] at hNot
    exact ih hNot.2 env' hC
  · intros; contradiction
  · intro _ _ _ _ _ _ _ updates _ _ _ _ _ ihB ihW hNot env' hC
    have hNotW := hNot
    simp only [flowWrittenVars, List.mem_append, not_or] at hNot
    rw [ihW hNotW env' hC, PointLaws.applyUpdates_eq_of_not_mem _ _ _ hNot.1.2, ihB hNot.1.1 _ rfl]
  · intro _ _ _ _ _ _ _ _ _ _ ih hNot env' hC
    simp only [flowWrittenVars, List.mem_append, not_or] at hNot
    exact ih hNot.2 env' hC
  · intros; contradiction
  · intro _ _ _ _ _ _ updates _ _ _ _ _ ihB ihW hNot env' hC
    have hNotW := hNot
    simp only [flowWrittenVars, List.mem_append, not_or] at hNot
    rw [ihW hNotW env' hC, PointLaws.applyUpdates_eq_of_not_mem _ _ _ hNot.1.2, ihB hNot.1.1 _ rfl]
  · intros; contradiction
  · intro env idx lo hi _ _ body updates next env' res _ _ ihF ihN hNot env'' hC
    simp only [flowWrittenVars, List.mem_cons, List.mem_append, not_or] at hNot
    rw [ihN hNot.2.2 env'' hC, ihF hNot.1 hNot.2.1.1 hNot.2.1.2 env' rfl]
    simp [PointLaws.update, hNot.1]
  · intro _ _ _ _ _ ih hNot env' hC; exact ih hNot env' hC
  · intro _ _ _ _ _ _ ih hNot env' hC; exact ih hNot env' hC
  · intro _ _ _ _ _ _ _ _ ih hNot env' hC; exact ih hNot env' hC
  · intro _ _ _ _ _ _ _ _ hC; cases hC; rfl
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hC; cases hC
  · intro idx body updates steps env env1 res _ _ ihB ihF hNe hBody hUpd env' hC
    have hNotIn : x ∉ ((idx, LawAutoProver.LawExpr.add (.var idx) (.const 1)) :: updates).map Prod.fst := by
      simp [hNe, hUpd]
    rw [ihF hNe hBody hUpd env' hC, PointLaws.applyUpdates_eq_of_not_mem _ _ _ hNotIn, ihB hBody _ rfl]

theorem lowerFlowM_correct (castU8 : Bool) (pfx : String) (returnLabel : Option String)
    (fnEnv : FnEnv) (f : Flow) (env : PointLaws.Env)
    (res : PointLaws.ExecResult PointLaws.Env) (target : ZigLiteState)
    (hAgree : target.AgreesFlow pfx env) (hFn : target.AgreesFnEnv fnEnv)
    (hSafe : FlowSafe (castU8 && returnLabel.isNone) f env)
    (hEval : Flow.Evaluates fnEnv f env res)
    (code : List ZigStmt) (hLower : lowerFlowM castU8 pfx returnLabel f = .ok code) :
    ∃ target', ZigLiteBlockExec target (zblock code) target' (expectedFlowControl returnLabel res) ∧
      target'.AgreesFnEnv fnEnv ∧
      (∀ env', res = .cont env' → target'.AgreesFlow pfx env') := by
  revert target hAgree hFn hSafe code hLower
  · refine Flow.Evaluates.rec
      (motive_1 := fun f env res _ =>
        ∀ target, target.AgreesFlow pfx env → target.AgreesFnEnv fnEnv →
          FlowSafe (castU8 && returnLabel.isNone) f env →
          ∀ code, lowerFlowM castU8 pfx returnLabel f = .ok code →
            ∃ target', ZigLiteBlockExec target (zblock code) target' (expectedFlowControl returnLabel res) ∧
              target'.AgreesFnEnv fnEnv ∧
              (∀ env', res = .cont env' → target'.AgreesFlow pfx env'))
      (motive_2 := fun idx body updates steps env res _ =>
        ∀ target hiVal bodyCode temps,
          target.AgreesFlow pfx env → target.AgreesFnEnv fnEnv →
          target.scalars s!"__hi_{localName pfx idx}" = hiVal →
          hiVal - env idx = steps →
          idx ∉ flowWrittenVars body → idx ∉ flowForIndices body →
          idx ∉ updates.map Prod.fst → (updates.map Prod.fst).Nodup →
          lowerFlowM castU8 pfx returnLabel body = .ok bodyCode →
          lowerFlowTemps pfx updates = .ok temps →
          (∀ env', FlowSafe (castU8 && returnLabel.isNone) body env' ∧ FlowUpdatesSafe env' updates) →
          let updStmts := if updates.isEmpty then [] else
            [.block (zblock (temps ++ updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")))]
          ∃ target', ZigLiteStmtExec target
              (.whileLoop (.binBare .lt (.ident (localName pfx idx)) (.ident s!"__hi_{localName pfx idx}"))
                (zblock ((bodyCode ++ updStmts) ++
                  [.assign (.ident (localName pfx idx)) (.binBare .add (.ident (localName pfx idx)) (.natural 1))])))
              target' (expectedFlowControl returnLabel res) ∧
            target'.AgreesFnEnv fnEnv ∧
            (∀ env', res = .cont env' → target'.AgreesFlow pfx env'))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hEval
    · -- ret
      intro env val target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hv : lowerFlowExpr pfx val with
      | error _ => simp [hv, bind, Except.bind] at hLower
      | ok vo =>
        simp only [hv, bind, Except.bind] at hLower
        have hVal : evalZigLiteExpr target vo = val.eval env :=
          lowerFlowExpr_correct pfx env target hAgree val vo hv hSafe.1
        cases returnLabel with
        | some lbl =>
          simp only [pure, Except.pure, Except.ok.injEq] at hLower; subst code
          refine ⟨target, ZigLiteBlockExec.stop (by
            simpa [expectedFlowControl, hVal] using
              ZigLiteStmtExec.breakLabel (st := target) (label := lbl) (value := vo))
            (expectedFlowControl_ret_ne_normal (some lbl) _), hFn, fun _ h => by cases h⟩
        | none =>
          simp only [pure, Except.pure, Except.ok.injEq] at hLower; subst code
          cases castU8 with
          | false =>
            refine ⟨target, ZigLiteBlockExec.stop (by
              simpa [expectedFlowControl, hVal] using
                ZigLiteStmtExec.returnValue (st := target) (value := vo))
              (expectedFlowControl_ret_ne_normal none _), hFn, fun _ h => by cases h⟩
          | true =>
            have hByte : evalZigLiteExpr target vo < 256 := by
              rw [hVal]; exact hSafe.2 rfl
            refine ⟨target, ZigLiteBlockExec.stop (by
              simpa [expectedFlowControl, hVal] using
                ZigLiteStmtExec.returnU8 (st := target) (value := vo) hByte)
              (expectedFlowControl_ret_ne_normal none _), hFn, fun _ h => by cases h⟩
    · -- cont
      intro env target hAgree hFn _ code hLower
      simp [lowerFlowM] at hLower; subst code
      exact ⟨target, ZigLiteBlockExec.nil target, hFn, fun _ h => by cases h; exact hAgree⟩
    · -- unreachable
      intro _ _ _ _ _ hSafe; cases hSafe
    · -- bind
      intro env id val next res _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hv : lowerFlowExpr pfx val with
      | error _ => simp [hv, bind, Except.bind] at hLower
      | ok vo =>
        cases hn : lowerFlowM castU8 pfx returnLabel next with
        | error _ => simp [hv, hn, bind, Except.bind] at hLower
        | ok ncode =>
          simp only [hv, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
          subst code
          have hVal := lowerFlowExpr_correct pfx env target hAgree val vo hv hSafe.1
          let mid := target.setScalar (localName pfx id) (val.eval env)
          have hStmt : ZigLiteStmtExec target (assign (localName pfx id) vo) mid .normal := by
            simpa [mid, assign, hVal] using ZigLiteStmtExec.assignScalar (st := target) (name := localName pfx id) (value := vo)
          have hAgMid : mid.AgreesFlow pfx (PointLaws.update env id (val.eval env)) :=
            agreesFlow_setScalar_local hAgree id (val.eval env)
          have hFnMid : mid.AgreesFnEnv fnEnv := hFn
          obtain ⟨target', hBlock, hFnOut, hAgOut⟩ := ih mid hAgMid hFnMid hSafe.2 ncode hn
          exact ⟨target', ZigLiteBlockExec.continue hStmt hBlock, hFnOut, hAgOut⟩
    · -- castWidth
      intro env id src dst val next res _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hv : lowerFlowExpr pfx val with
      | error _ => simp [hv, bind, Except.bind] at hLower
      | ok vo =>
        cases hn : lowerFlowM castU8 pfx returnLabel next with
        | error _ => simp [hv, hn, bind, Except.bind] at hLower
        | ok ncode =>
          simp only [hv, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
          subst code
          have hVal := lowerFlowExpr_correct pfx env target hAgree val vo hv hSafe.1
          let mid := target.setScalar (localName pfx id) (PointLaws.castWidthValue src dst (val.eval env))
          have hStmt : ZigLiteStmtExec target (assign (localName pfx id) (.castWidth src dst vo)) mid .normal := by
            simpa [mid, assign, evalZigLiteExpr, hVal] using
              ZigLiteStmtExec.assignScalar (st := target) (name := localName pfx id) (value := .castWidth src dst vo)
          have hAgMid : mid.AgreesFlow pfx (PointLaws.update env id (PointLaws.castWidthValue src dst (val.eval env))) :=
            agreesFlow_setScalar_local hAgree id _
          obtain ⟨target', hBlock, hFnOut, hAgOut⟩ := ih mid hAgMid hFn hSafe.2 ncode hn
          exact ⟨target', ZigLiteBlockExec.continue hStmt hBlock, hFnOut, hAgOut⟩
    · -- floatBin
      intro env id kind op lhs rhs next res _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hl : lowerFlowExpr pfx lhs with
      | error _ => simp [hl, bind, Except.bind] at hLower
      | ok lo =>
        cases hr : lowerFlowExpr pfx rhs with
        | error _ => simp [hl, hr, bind, Except.bind] at hLower
        | ok ro =>
          cases hn : lowerFlowM castU8 pfx returnLabel next with
          | error _ => simp [hl, hr, hn, bind, Except.bind] at hLower
          | ok ncode =>
            simp only [hl, hr, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
            subst code
            have hL := lowerFlowExpr_correct pfx env target hAgree lhs lo hl hSafe.1
            have hR := lowerFlowExpr_correct pfx env target hAgree rhs ro hr hSafe.2.1
            let mid := target.setScalar (localName pfx id) (PointLaws.floatBinValue kind op (lhs.eval env) (rhs.eval env))
            have hStmt : ZigLiteStmtExec target (assign (localName pfx id) (.floatBin kind op lo ro)) mid .normal := by
              simpa [mid, assign, evalZigLiteExpr, hL, hR] using
                ZigLiteStmtExec.assignScalar (st := target) (name := localName pfx id) (value := .floatBin kind op lo ro)
            have hAgMid : mid.AgreesFlow pfx (PointLaws.update env id (PointLaws.floatBinValue kind op (lhs.eval env) (rhs.eval env))) :=
              agreesFlow_setScalar_local hAgree id _
            obtain ⟨target', hBlock, hFnOut, hAgOut⟩ := ih mid hAgMid hFn hSafe.2.2 ncode hn
            exact ⟨target', ZigLiteBlockExec.continue hStmt hBlock, hFnOut, hAgOut⟩
    · -- callBind
      intro env id callee args next res _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases ha : args.mapM (lowerFlowExpr pfx) with
      | error _ => simp [ha, bind, Except.bind] at hLower
      | ok argExprs =>
        cases hn : lowerFlowM castU8 pfx returnLabel next with
        | error _ => simp [ha, hn, bind, Except.bind] at hLower
        | ok ncode =>
          simp only [ha, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
          subst code
          have hArgValsAux : ∀ (args' : List LawAutoProver.LawExpr) (argExprs' : List ZigExpr),
              (∀ a ∈ args', FlowExprSafe env a) →
              args'.mapM (lowerFlowExpr pfx) = .ok argExprs' →
              evalZigLiteExpr.evalZigLiteExprList target argExprs' = args'.map (·.eval env) := by
            intro args'
            induction args' with
            | nil =>
              intro argExprs' _ ha'
              simp [List.mapM_nil, pure, Except.pure] at ha'; subst argExprs'; rfl
            | cons a as iha =>
              intro argExprs' hS ha'
              rw [List.mapM_cons] at ha'
              cases ha1 : lowerFlowExpr pfx a with
              | error _ => simp [ha1, bind, Except.bind] at ha'
              | ok ao =>
                cases has : as.mapM (lowerFlowExpr pfx) with
                | error _ => simp [ha1, has, bind, Except.bind] at ha'
                | ok aso =>
                  simp only [ha1, has, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ha'
                  subst argExprs'
                  simp [evalZigLiteExpr.evalZigLiteExprList,
                    lowerFlowExpr_correct pfx env target hAgree a ao ha1 (hS a (by simp)),
                    iha aso (fun q hq => hS q (by simp [hq])) has]
          have hArgVals := hArgValsAux args argExprs hSafe.1 ha
          let mid := target.setScalar (localName pfx id) (fnEnv callee (args.map (·.eval env)))
          have hStmt : ZigLiteStmtExec target (assign (localName pfx id) (.call s!"fn_{callee}" argExprs)) mid .normal := by
            simpa [mid, assign, evalZigLiteExpr, hArgVals, hFn callee] using
              ZigLiteStmtExec.assignScalar (st := target) (name := localName pfx id)
                (value := .call s!"fn_{callee}" argExprs)
          have hAgMid : mid.AgreesFlow pfx (PointLaws.update env id (fnEnv callee (args.map (·.eval env)))) :=
            agreesFlow_setScalar_local hAgree id _
          obtain ⟨target', hBlock, hFnOut, hAgOut⟩ := ih mid hAgMid hFn (hSafe.2 _) ncode hn
          exact ⟨target', ZigLiteBlockExec.continue hStmt hBlock, hFnOut, hAgOut⟩
    · -- branch_true
      intro env guard yes no res hGuard _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hy : lowerFlowM castU8 pfx returnLabel yes with
        | error _ => simp [hg, hy, bind, Except.bind] at hLower
        | ok ycode =>
          cases hn : lowerFlowM castU8 pfx returnLabel no with
          | error _ => simp [hg, hy, hn, bind, Except.bind] at hLower
          | ok ncode =>
            simp only [hg, hy, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
            subst code
            have hG : evalZigLiteExpr target go ≠ 0 :=
              (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mpr hGuard
            obtain ⟨target', hBlock, hFnOut, hAgOut⟩ := ih target hAgree hFn hSafe.2.1 ycode hy
            cases res with
            | ret v =>
              exact ⟨target', ZigLiteBlockExec.stop (ZigLiteStmtExec.ifYes hG hBlock)
                (expectedFlowControl_ret_ne_normal returnLabel v), hFnOut, fun _ h => by cases h⟩
            | cont env' =>
              exact ⟨target', ZigLiteBlockExec.continue (ZigLiteStmtExec.ifYes hG hBlock) (ZigLiteBlockExec.nil target'),
                hFnOut, hAgOut⟩
    · -- branch_false
      intro env guard yes no res hGuard _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hy : lowerFlowM castU8 pfx returnLabel yes with
        | error _ => simp [hg, hy, bind, Except.bind] at hLower
        | ok ycode =>
          cases hn : lowerFlowM castU8 pfx returnLabel no with
          | error _ => simp [hg, hy, hn, bind, Except.bind] at hLower
          | ok ncode =>
            simp only [hg, hy, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
            subst code
            have hG : evalZigLiteExpr target go = 0 := by
              by_cases hG : evalZigLiteExpr target go = 0
              · exact hG
              · have ht := (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mp hG
                rw [hGuard] at ht; cases ht
            obtain ⟨target', hBlock, hFnOut, hAgOut⟩ := ih target hAgree hFn hSafe.2.2 ncode hn
            cases res with
            | ret v =>
              exact ⟨target', ZigLiteBlockExec.stop (ZigLiteStmtExec.ifNo hG hBlock)
                (expectedFlowControl_ret_ne_normal returnLabel v), hFnOut, fun _ h => by cases h⟩
            | cont env' =>
              exact ⟨target', ZigLiteBlockExec.continue (ZigLiteStmtExec.ifNo hG hBlock) (ZigLiteBlockExec.nil target'),
                hFnOut, hAgOut⟩
    · -- ifJoin_true_ret
      intro env guard yes no next v hGuard _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hy : lowerFlowM castU8 pfx returnLabel yes with
        | error _ => simp [hg, hy, bind, Except.bind] at hLower
        | ok ycode =>
          cases hn : lowerFlowM castU8 pfx returnLabel no with
          | error _ => simp [hg, hy, hn, bind, Except.bind] at hLower
          | ok ncode =>
            cases hnx : lowerFlowM castU8 pfx returnLabel next with
            | error _ => simp [hg, hy, hn, hnx, bind, Except.bind] at hLower
            | ok nxcode =>
              simp only [hg, hy, hn, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst code
              have hG := (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mpr hGuard
              obtain ⟨target', hBlock, hFnOut, _⟩ := ih target hAgree hFn hSafe.2.1 ycode hy
              exact ⟨target', ZigLiteBlockExec.stop (ZigLiteStmtExec.ifYes hG hBlock)
                (expectedFlowControl_ret_ne_normal returnLabel v), hFnOut, fun _ h => by cases h⟩
    · -- ifJoin_false_ret
      intro env guard yes no next v hGuard _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hy : lowerFlowM castU8 pfx returnLabel yes with
        | error _ => simp [hg, hy, bind, Except.bind] at hLower
        | ok ycode =>
          cases hn : lowerFlowM castU8 pfx returnLabel no with
          | error _ => simp [hg, hy, hn, bind, Except.bind] at hLower
          | ok ncode =>
            cases hnx : lowerFlowM castU8 pfx returnLabel next with
            | error _ => simp [hg, hy, hn, hnx, bind, Except.bind] at hLower
            | ok nxcode =>
              simp only [hg, hy, hn, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst code
              have hG : evalZigLiteExpr target go = 0 := by
                by_cases hG : evalZigLiteExpr target go = 0
                · exact hG
                · have ht := (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mp hG
                  rw [hGuard] at ht; cases ht
              obtain ⟨target', hBlock, hFnOut, _⟩ := ih target hAgree hFn hSafe.2.2.1 ncode hn
              exact ⟨target', ZigLiteBlockExec.stop (ZigLiteStmtExec.ifNo hG hBlock)
                (expectedFlowControl_ret_ne_normal returnLabel v), hFnOut, fun _ h => by cases h⟩
    · -- ifJoin_true_cont
      intro env guard yes no next env' res hGuard _ _ ih1 ih2 target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hy : lowerFlowM castU8 pfx returnLabel yes with
        | error _ => simp [hg, hy, bind, Except.bind] at hLower
        | ok ycode =>
          cases hn : lowerFlowM castU8 pfx returnLabel no with
          | error _ => simp [hg, hy, hn, bind, Except.bind] at hLower
          | ok ncode =>
            cases hnx : lowerFlowM castU8 pfx returnLabel next with
            | error _ => simp [hg, hy, hn, hnx, bind, Except.bind] at hLower
            | ok nxcode =>
              simp only [hg, hy, hn, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst code
              have hG := (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mpr hGuard
              obtain ⟨mid, hBlock1, hFnMid, hAgMid⟩ := ih1 target hAgree hFn hSafe.2.1 ycode hy
              obtain ⟨target', hBlock2, hFnOut, hAgOut⟩ := ih2 mid (hAgMid env' rfl) hFnMid (hSafe.2.2.2 env') nxcode hnx
              exact ⟨target', ZigLiteBlockExec.continue (ZigLiteStmtExec.ifYes hG hBlock1) hBlock2, hFnOut, hAgOut⟩
    · -- ifJoin_false_cont
      intro env guard yes no next env' res hGuard _ _ ih1 ih2 target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hy : lowerFlowM castU8 pfx returnLabel yes with
        | error _ => simp [hg, hy, bind, Except.bind] at hLower
        | ok ycode =>
          cases hn : lowerFlowM castU8 pfx returnLabel no with
          | error _ => simp [hg, hy, hn, bind, Except.bind] at hLower
          | ok ncode =>
            cases hnx : lowerFlowM castU8 pfx returnLabel next with
            | error _ => simp [hg, hy, hn, hnx, bind, Except.bind] at hLower
            | ok nxcode =>
              simp only [hg, hy, hn, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst code
              have hG : evalZigLiteExpr target go = 0 := by
                by_cases hG : evalZigLiteExpr target go = 0
                · exact hG
                · have ht := (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mp hG
                  rw [hGuard] at ht; cases ht
              obtain ⟨mid, hBlock1, hFnMid, hAgMid⟩ := ih1 target hAgree hFn hSafe.2.2.1 ncode hn
              obtain ⟨target', hBlock2, hFnOut, hAgOut⟩ := ih2 mid (hAgMid env' rfl) hFnMid (hSafe.2.2.2 env') nxcode hnx
              exact ⟨target', ZigLiteBlockExec.continue (ZigLiteStmtExec.ifNo hG hBlock1) hBlock2, hFnOut, hAgOut⟩
    · -- whileLoop_false
      intro env guard modified invariants measure body updates next res hGuard _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hb : lowerFlowM castU8 pfx returnLabel body with
        | error _ => simp [hg, hb, bind, Except.bind] at hLower
        | ok bcode =>
          cases hu : lowerFlowTemps pfx updates with
          | error _ => simp [hg, hb, hu, bind, Except.bind] at hLower
          | ok temps =>
            cases hnx : lowerFlowM castU8 pfx returnLabel next with
            | error _ => simp [hg, hb, hu, hnx, bind, Except.bind] at hLower
            | ok nxcode =>
              simp only [hg, hb, hu, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst code
              have hG : evalZigLiteExpr target go = 0 := by
                by_cases hG : evalZigLiteExpr target go = 0
                · exact hG
                · have ht := (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mp hG
                  rw [hGuard] at ht; cases ht
              obtain ⟨target', hBlock, hFnOut, hAgOut⟩ := ih target hAgree hFn (hSafe.2.2 env).2.2.2 nxcode hnx
              exact ⟨target', ZigLiteBlockExec.continue (ZigLiteStmtExec.whileFalse hG) hBlock, hFnOut, hAgOut⟩
    · -- whileLoop_step_ret
      intro env guard modified invariants measure body updates next v hGuard _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hb : lowerFlowM castU8 pfx returnLabel body with
        | error _ => simp [hg, hb, bind, Except.bind] at hLower
        | ok bcode =>
          cases hu : lowerFlowTemps pfx updates with
          | error _ => simp [hg, hb, hu, bind, Except.bind] at hLower
          | ok temps =>
            cases hnx : lowerFlowM castU8 pfx returnLabel next with
            | error _ => simp [hg, hb, hu, hnx, bind, Except.bind] at hLower
            | ok nxcode =>
              simp only [hg, hb, hu, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst code
              have hG := (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mpr hGuard
              obtain ⟨target', hBlock, hFnOut, _⟩ := ih target hAgree hFn (hSafe.2.2 env).2.1 bcode hb
              have hBlockApp := ZigLiteBlockExec.append_stop
                (b := if updates.isEmpty then [] else
                  [.block (zblock (temps ++ updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")))])
                hBlock (expectedFlowControl_ret_ne_normal returnLabel v)
              exact ⟨target', ZigLiteBlockExec.stop
                (ZigLiteStmtExec.whileExit hG hBlockApp (expectedFlowControl_ret_ne_normal returnLabel v))
                (expectedFlowControl_ret_ne_normal returnLabel v), hFnOut, fun _ h => by cases h⟩
    · -- whileLoop_step_cont
      intro env guard modified invariants measure body updates next env1 res hGuard _ _ ihB ihW target hAgree hFn hSafe code hLower
      have hLowerCopy := hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hb : lowerFlowM castU8 pfx returnLabel body with
        | error _ => simp [hg, hb, bind, Except.bind] at hLower
        | ok bcode =>
          cases hu : lowerFlowTemps pfx updates with
          | error _ => simp [hg, hb, hu, bind, Except.bind] at hLower
          | ok temps =>
            cases hnx : lowerFlowM castU8 pfx returnLabel next with
            | error _ => simp [hg, hb, hu, hnx, bind, Except.bind] at hLower
            | ok nxcode =>
              simp only [hg, hb, hu, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst code
              have hG := (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mpr hGuard
              obtain ⟨mid1, hBlock1, hFn1, hAg1⟩ := ihB target hAgree hFn (hSafe.2.2 env).2.1 bcode hb
              obtain ⟨mid2, hUpd, hAg2, hFns2⟩ :=
                flowUpdates_exec pfx env1 mid1 (hAg1 env1 rfl) updates temps hSafe.2.1 (hSafe.2.2 env1).2.2.1 hu
              have hFn2 : mid2.AgreesFnEnv fnEnv := fun c a => (congrFun (congrFun hFns2 s!"fn_{c}") a).trans (hFn1 c a)
              have hSafeNext : FlowSafe (castU8 && returnLabel.isNone)
                  (.whileLoop guard modified invariants measure body updates next) (PointLaws.applyUpdates updates env1) :=
                ⟨(hSafe.2.2 _).1, hSafe.2.1, hSafe.2.2⟩
              obtain ⟨target', hWhile, hFnOut, hAgOut⟩ := ihW mid2 hAg2 hFn2 hSafeNext _ hLowerCopy
              cases hWhile with
              | stop hw hne =>
                have hFull := ZigLiteBlockExec.append_normal hBlock1 hUpd
                exact ⟨target', ZigLiteBlockExec.stop (ZigLiteStmtExec.whileTrue hG hFull hw) hne, hFnOut, hAgOut⟩
              | «continue» hw hRest =>
                have hFull := ZigLiteBlockExec.append_normal hBlock1 hUpd
                exact ⟨target', ZigLiteBlockExec.continue (ZigLiteStmtExec.whileTrue hG hFull hw) hRest, hFnOut, hAgOut⟩
    · -- whileUnmeasured_false
      intro env guard modified invariants body updates next res hGuard _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hb : lowerFlowM castU8 pfx returnLabel body with
        | error _ => simp [hg, hb, bind, Except.bind] at hLower
        | ok bcode =>
          cases hu : lowerFlowTemps pfx updates with
          | error _ => simp [hg, hb, hu, bind, Except.bind] at hLower
          | ok temps =>
            cases hnx : lowerFlowM castU8 pfx returnLabel next with
            | error _ => simp [hg, hb, hu, hnx, bind, Except.bind] at hLower
            | ok nxcode =>
              simp only [hg, hb, hu, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst code
              have hG : evalZigLiteExpr target go = 0 := by
                by_cases hG : evalZigLiteExpr target go = 0
                · exact hG
                · have ht := (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mp hG
                  rw [hGuard] at ht; cases ht
              obtain ⟨target', hBlock, hFnOut, hAgOut⟩ := ih target hAgree hFn (hSafe.2.2 env).2.2.2 nxcode hnx
              exact ⟨target', ZigLiteBlockExec.continue (ZigLiteStmtExec.whileFalse hG) hBlock, hFnOut, hAgOut⟩
    · -- whileUnmeasured_step_ret
      intro env guard modified invariants body updates next v hGuard _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hb : lowerFlowM castU8 pfx returnLabel body with
        | error _ => simp [hg, hb, bind, Except.bind] at hLower
        | ok bcode =>
          cases hu : lowerFlowTemps pfx updates with
          | error _ => simp [hg, hb, hu, bind, Except.bind] at hLower
          | ok temps =>
            cases hnx : lowerFlowM castU8 pfx returnLabel next with
            | error _ => simp [hg, hb, hu, hnx, bind, Except.bind] at hLower
            | ok nxcode =>
              simp only [hg, hb, hu, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst code
              have hG := (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mpr hGuard
              obtain ⟨target', hBlock, hFnOut, _⟩ := ih target hAgree hFn (hSafe.2.2 env).2.1 bcode hb
              have hBlockApp := ZigLiteBlockExec.append_stop
                (b := if updates.isEmpty then [] else
                  [.block (zblock (temps ++ updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")))])
                hBlock (expectedFlowControl_ret_ne_normal returnLabel v)
              exact ⟨target', ZigLiteBlockExec.stop
                (ZigLiteStmtExec.whileExit hG hBlockApp (expectedFlowControl_ret_ne_normal returnLabel v))
                (expectedFlowControl_ret_ne_normal returnLabel v), hFnOut, fun _ h => by cases h⟩
    · -- whileUnmeasured_step_cont
      intro env guard modified invariants body updates next env1 res hGuard _ _ ihB ihW target hAgree hFn hSafe code hLower
      have hLowerCopy := hLower
      simp only [lowerFlowM] at hLower
      cases hg : lowerFlowProp pfx guard with
      | error _ => simp [hg, bind, Except.bind] at hLower
      | ok go =>
        cases hb : lowerFlowM castU8 pfx returnLabel body with
        | error _ => simp [hg, hb, bind, Except.bind] at hLower
        | ok bcode =>
          cases hu : lowerFlowTemps pfx updates with
          | error _ => simp [hg, hb, hu, bind, Except.bind] at hLower
          | ok temps =>
            cases hnx : lowerFlowM castU8 pfx returnLabel next with
            | error _ => simp [hg, hb, hu, hnx, bind, Except.bind] at hLower
            | ok nxcode =>
              simp only [hg, hb, hu, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
              subst code
              have hG := (lowerFlowProp_correct pfx env target hAgree guard go hg hSafe.1).mpr hGuard
              obtain ⟨mid1, hBlock1, hFn1, hAg1⟩ := ihB target hAgree hFn (hSafe.2.2 env).2.1 bcode hb
              obtain ⟨mid2, hUpd, hAg2, hFns2⟩ :=
                flowUpdates_exec pfx env1 mid1 (hAg1 env1 rfl) updates temps hSafe.2.1 (hSafe.2.2 env1).2.2.1 hu
              have hFn2 : mid2.AgreesFnEnv fnEnv := fun c a => (congrFun (congrFun hFns2 s!"fn_{c}") a).trans (hFn1 c a)
              have hSafeNext : FlowSafe (castU8 && returnLabel.isNone)
                  (.whileUnmeasured guard modified invariants body updates next) (PointLaws.applyUpdates updates env1) :=
                ⟨(hSafe.2.2 _).1, hSafe.2.1, hSafe.2.2⟩
              obtain ⟨target', hWhile, hFnOut, hAgOut⟩ := ihW mid2 hAg2 hFn2 hSafeNext _ hLowerCopy
              cases hWhile with
              | stop hw hne =>
                have hFull := ZigLiteBlockExec.append_normal hBlock1 hUpd
                exact ⟨target', ZigLiteBlockExec.stop (ZigLiteStmtExec.whileTrue hG hFull hw) hne, hFnOut, hAgOut⟩
              | «continue» hw hRest =>
                have hFull := ZigLiteBlockExec.append_normal hBlock1 hUpd
                exact ⟨target', ZigLiteBlockExec.continue (ZigLiteStmtExec.whileTrue hG hFull hw) hRest, hFnOut, hAgOut⟩
    · -- forRange_ret
      intro env idx lo hi modified invariants body updates next v _ ihF target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hlo : lowerFlowExpr pfx lo with
      | error _ => simp [hlo, bind, Except.bind] at hLower
      | ok loE =>
        cases hhi : lowerFlowExpr pfx hi with
        | error _ => simp [hlo, hhi, bind, Except.bind] at hLower
        | ok hiE =>
          cases hb : lowerFlowM castU8 pfx returnLabel body with
          | error _ => simp [hlo, hhi, hb, bind, Except.bind] at hLower
          | ok bcode =>
            cases hu : lowerFlowTemps pfx updates with
            | error _ => simp [hlo, hhi, hb, hu, bind, Except.bind] at hLower
            | ok temps =>
              cases hnx : lowerFlowM castU8 pfx returnLabel next with
              | error _ => simp [hlo, hhi, hb, hu, hnx, bind, Except.bind] at hLower
              | ok nxcode =>
                simp only [hlo, hhi, hb, hu, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq, List.singleton_append] at hLower
                subst code
                have hLo := lowerFlowExpr_correct pfx env target hAgree lo loE hlo hSafe.1
                let mid0 := target.setScalar (localName pfx idx) (lo.eval env)
                have hAg0 : mid0.AgreesFlow pfx (PointLaws.update env idx (lo.eval env)) :=
                  agreesFlow_setScalar_local hAgree idx (lo.eval env)
                have hHi : evalZigLiteExpr mid0 hiE = hi.eval env := by
                  have h1 := lowerFlowExpr_correct pfx (PointLaws.update env idx (lo.eval env)) mid0 hAg0 hi hiE hhi hSafe.2.2.1
                  simpa [hSafe.2.2.2.1] using h1
                let mid1 := mid0.setScalar s!"__hi_{localName pfx idx}" (hi.eval env)
                have hConst : ZigLiteStmtExec mid0 (.constDecl s!"__hi_{localName pfx idx}" none hiE) mid1 .normal := by
                  simpa [mid1, hHi] using
                    ZigLiteStmtExec.constDecl (st := mid0) (name := s!"__hi_{localName pfx idx}") (ty := none) (value := hiE)
                have hAg1 : mid1.AgreesFlow pfx (PointLaws.update env idx (lo.eval env)) := by
                  intro k
                  have hne := hi_localName_ne_localName pfx idx k
                  simp [mid1, ZigLiteState.setScalar, hne.symm, hAg0 k]
                have hHiVal : mid1.scalars s!"__hi_{localName pfx idx}" = hi.eval env := by
                  simp [mid1, ZigLiteState.setScalar]
                have hSteps : hi.eval env - PointLaws.update env idx (lo.eval env) idx = hi.eval env - lo.eval env := by
                  simp [PointLaws.update]
                obtain ⟨target', hWhile, hFnOut, _⟩ := ihF mid1 (hi.eval env) bcode temps hAg1 hFn hHiVal hSteps
                  hSafe.2.2.2.2.1 hSafe.2.2.2.2.2.1 hSafe.2.2.2.2.2.2.1 hSafe.2.2.2.2.2.2.2.1 hb hu
                  (fun e' => ⟨(hSafe.2.2.2.2.2.2.2.2 e').1, (hSafe.2.2.2.2.2.2.2.2 e').2.1⟩)
                let updStmts : List ZigStmt := if updates.isEmpty then [] else
                  [ZigStmt.block (zblock (temps ++ updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")))]
                have hForBlock : ZigLiteBlockExec mid0
                    (zblock [.constDecl s!"__hi_{localName pfx idx}" none hiE,
                      .whileLoop (.binBare .lt (.ident (localName pfx idx)) (.ident s!"__hi_{localName pfx idx}"))
                        (zblock ((bcode ++ updStmts) ++
                          [.assign (.ident (localName pfx idx)) (.binBare .add (.ident (localName pfx idx)) (.natural 1))]))])
                    target' (expectedFlowControl returnLabel (.ret v)) :=
                  ZigLiteBlockExec.continue hConst
                    (ZigLiteBlockExec.stop hWhile (expectedFlowControl_ret_ne_normal returnLabel v))
                have hFor : ZigLiteStmtExec target (.forRange (localName pfx idx) loE hiE (zblock (bcode ++ updStmts)))
                    target' (expectedFlowControl returnLabel (.ret v)) := by
                  dsimp only [mid0] at hForBlock
                  rw [← hLo] at hForBlock
                  exact ZigLiteStmtExec.forRange hForBlock
                exact ⟨target', ZigLiteBlockExec.stop hFor (expectedFlowControl_ret_ne_normal returnLabel v),
                  hFnOut, fun _ h => by cases h⟩
    · -- forRange_cont
      intro env idx lo hi modified invariants body updates next env' res _ _ ihF ihN target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      cases hlo : lowerFlowExpr pfx lo with
      | error _ => simp [hlo, bind, Except.bind] at hLower
      | ok loE =>
        cases hhi : lowerFlowExpr pfx hi with
        | error _ => simp [hlo, hhi, bind, Except.bind] at hLower
        | ok hiE =>
          cases hb : lowerFlowM castU8 pfx returnLabel body with
          | error _ => simp [hlo, hhi, hb, bind, Except.bind] at hLower
          | ok bcode =>
            cases hu : lowerFlowTemps pfx updates with
            | error _ => simp [hlo, hhi, hb, hu, bind, Except.bind] at hLower
            | ok temps =>
              cases hnx : lowerFlowM castU8 pfx returnLabel next with
              | error _ => simp [hlo, hhi, hb, hu, hnx, bind, Except.bind] at hLower
              | ok nxcode =>
                simp only [hlo, hhi, hb, hu, hnx, bind, Except.bind, pure, Except.pure, Except.ok.injEq, List.singleton_append] at hLower
                subst code
                have hLo := lowerFlowExpr_correct pfx env target hAgree lo loE hlo hSafe.1
                let mid0 := target.setScalar (localName pfx idx) (lo.eval env)
                have hAg0 : mid0.AgreesFlow pfx (PointLaws.update env idx (lo.eval env)) :=
                  agreesFlow_setScalar_local hAgree idx (lo.eval env)
                have hHi : evalZigLiteExpr mid0 hiE = hi.eval env := by
                  have h1 := lowerFlowExpr_correct pfx (PointLaws.update env idx (lo.eval env)) mid0 hAg0 hi hiE hhi hSafe.2.2.1
                  simpa [hSafe.2.2.2.1] using h1
                let mid1 := mid0.setScalar s!"__hi_{localName pfx idx}" (hi.eval env)
                have hConst : ZigLiteStmtExec mid0 (.constDecl s!"__hi_{localName pfx idx}" none hiE) mid1 .normal := by
                  simpa [mid1, hHi] using
                    ZigLiteStmtExec.constDecl (st := mid0) (name := s!"__hi_{localName pfx idx}") (ty := none) (value := hiE)
                have hAg1 : mid1.AgreesFlow pfx (PointLaws.update env idx (lo.eval env)) := by
                  intro k
                  have hne := hi_localName_ne_localName pfx idx k
                  simp [mid1, ZigLiteState.setScalar, hne.symm, hAg0 k]
                have hHiVal : mid1.scalars s!"__hi_{localName pfx idx}" = hi.eval env := by
                  simp [mid1, ZigLiteState.setScalar]
                have hSteps : hi.eval env - PointLaws.update env idx (lo.eval env) idx = hi.eval env - lo.eval env := by
                  simp [PointLaws.update]
                obtain ⟨mid2, hWhile, hFn2, hAg2⟩ := ihF mid1 (hi.eval env) bcode temps hAg1 hFn hHiVal hSteps
                  hSafe.2.2.2.2.1 hSafe.2.2.2.2.2.1 hSafe.2.2.2.2.2.2.1 hSafe.2.2.2.2.2.2.2.1 hb hu
                  (fun e' => ⟨(hSafe.2.2.2.2.2.2.2.2 e').1, (hSafe.2.2.2.2.2.2.2.2 e').2.1⟩)
                let updStmts : List ZigStmt := if updates.isEmpty then [] else
                  [ZigStmt.block (zblock (temps ++ updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")))]
                have hForBlock : ZigLiteBlockExec mid0
                    (zblock [.constDecl s!"__hi_{localName pfx idx}" none hiE,
                      .whileLoop (.binBare .lt (.ident (localName pfx idx)) (.ident s!"__hi_{localName pfx idx}"))
                        (zblock ((bcode ++ updStmts) ++
                          [.assign (.ident (localName pfx idx)) (.binBare .add (.ident (localName pfx idx)) (.natural 1))]))])
                    mid2 .normal :=
                  ZigLiteBlockExec.continue hConst (ZigLiteBlockExec.continue hWhile (ZigLiteBlockExec.nil mid2))
                have hFor : ZigLiteStmtExec target (.forRange (localName pfx idx) loE hiE (zblock (bcode ++ updStmts)))
                    mid2 .normal := by
                  dsimp only [mid0] at hForBlock
                  rw [← hLo] at hForBlock
                  exact ZigLiteStmtExec.forRange hForBlock
                obtain ⟨target', hNext, hFnOut, hAgOut⟩ :=
                  ihN mid2 (hAg2 env' rfl) hFn2 (hSafe.2.2.2.2.2.2.2.2 env').2.2 nxcode hnx
                exact ⟨target', ZigLiteBlockExec.continue hFor hNext, hFnOut, hAgOut⟩
    · -- obligations
      intro env goals next res _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      exact ih target hAgree hFn hSafe code hLower
    · -- assertion
      intro env locals clauses next res _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      exact ih target hAgree hFn hSafe code hLower
    · -- application
      intro env caller qualifier name args next res _ ih target hAgree hFn hSafe code hLower
      simp only [lowerFlowM] at hLower
      exact ih target hAgree hFn hSafe code hLower
    · -- ForEvaluates.zero
      intro idx body updates env target hiVal bodyCode temps hAgree hFn hHi hSteps _ _ _ _ _ _ _
      have hg0 : evalZigLiteExpr target (.binBare .lt (.ident (localName pfx idx)) (.ident s!"__hi_{localName pfx idx}")) = 0 := by
        simp only [evalZigLiteExpr, evalZigBin, hAgree idx, hHi]
        have : ¬(env idx < hiVal) := by omega
        simp [this]
      exact ⟨target, ZigLiteStmtExec.whileFalse hg0, hFn, fun _ h => by cases h; exact hAgree⟩
    · -- ForEvaluates.step_ret
      intro idx body updates steps env v _ ihB target hiVal bodyCode temps hAgree hFn hHi hSteps _ _ _ _ hb _ hSafeAll
      have hgNe : evalZigLiteExpr target (.binBare .lt (.ident (localName pfx idx)) (.ident s!"__hi_{localName pfx idx}")) ≠ 0 := by
        simp only [evalZigLiteExpr, evalZigBin, hAgree idx, hHi]
        have : env idx < hiVal := by omega
        simp [this]
      obtain ⟨target', hBlock, hFnOut, _⟩ := ihB target hAgree hFn (hSafeAll env).1 bodyCode hb
      let updStmts : List ZigStmt := if updates.isEmpty then [] else
        [ZigStmt.block (zblock (temps ++ updates.map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")))]
      have hApp := ZigLiteBlockExec.append_stop
        (b := updStmts ++ [.assign (.ident (localName pfx idx)) (.binBare .add (.ident (localName pfx idx)) (.natural 1))])
        hBlock (expectedFlowControl_ret_ne_normal returnLabel v)
      simp only [← List.append_assoc] at hApp
      exact ⟨target', ZigLiteStmtExec.whileExit hgNe hApp (expectedFlowControl_ret_ne_normal returnLabel v),
        hFnOut, fun _ h => by cases h⟩
    · -- ForEvaluates.step_cont
      intro idx body updates steps env env1 res hB _ ihB ihF target hiVal bodyCode temps hAgree hFn hHi hSteps hNotW hNotF hIdxNot hNodup hb hu hSafeAll
      have hgNe : evalZigLiteExpr target (.binBare .lt (.ident (localName pfx idx)) (.ident s!"__hi_{localName pfx idx}")) ≠ 0 := by
        simp only [evalZigLiteExpr, evalZigBin, hAgree idx, hHi]
        have : env idx < hiVal := by omega
        simp [this]
      obtain ⟨mid1, hBlock1, hFn1, hAg1⟩ := ihB target hAgree hFn (hSafeAll env).1 bodyCode hb
      have hHi1 : mid1.scalars s!"__hi_{localName pfx idx}" = hiVal := by
        have hNotW1 : ¬blockMayWriteScalar s!"__hi_{localName pfx idx}" (zblock bodyCode) := by
          simp only [blockMayWriteScalar, zblock]
          exact lowerFlowM_not_writes_hi castU8 pfx returnLabel idx body bodyCode hNotF hb
        rw [zigLite_preserves_scalar_mutual s!"__hi_{localName pfx idx}" |>.1 target (zblock bodyCode) mid1 .normal hBlock1 hNotW1, hHi]
      obtain ⟨mid2, hUpd, hAg2, hFns2⟩ :=
        flowUpdates_exec pfx env1 mid1 (hAg1 env1 rfl) updates temps hNodup (hSafeAll env1).2 hu
      have hHi2 : mid2.scalars s!"__hi_{localName pfx idx}" = hiVal := by
        cases updates with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte] at hUpd
          cases hUpd; exact hHi1
        | cons u us =>
          have hNotW2 : ¬blockMayWriteScalar s!"__hi_{localName pfx idx}"
              (zblock (if (u :: us).isEmpty then [] else [.block (zblock (temps ++ (u :: us).map fun (id, _) => assign (localName pfx id) (ident s!"{pfx}__u_{id}")))])) := by
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, blockMayWriteScalar, zblock, stmtsMayWriteScalar, stmtMayWriteScalar, or_false]
            rw [stmtsMayWriteScalar_iff]
            rintro ⟨s', hs', hs'W⟩
            rw [List.mem_append] at hs'
            rcases hs' with hs' | hs'
            · exact lowerFlowTemps_not_writes_hi pfx idx (u :: us) temps hu s' hs' hs'W
            · simp only [List.mem_map] at hs'
              rcases hs' with ⟨⟨id, _⟩, _, rfl⟩
              simp [stmtMayWriteScalar, assign] at hs'W
              exact absurd hs'W.symm (hi_localName_ne_localName pfx idx id)
          rw [zigLite_preserves_scalar_mutual s!"__hi_{localName pfx idx}" |>.1 mid1 _ mid2 .normal hUpd hNotW2, hHi1]
      have hEnv1Idx : env1 idx = env idx := flow_preserves_unwritten fnEnv idx body env (.cont env1) hB hNotW env1 rfl
      have hIdx2 : mid2.scalars (localName pfx idx) = env idx := by
        rw [hAg2 idx, PointLaws.applyUpdates_eq_of_not_mem _ _ _ hIdxNot, hEnv1Idx]
      let mid3 := mid2.setScalar (localName pfx idx) (env idx + 1)
      have hInc : ZigLiteStmtExec mid2 (.assign (.ident (localName pfx idx)) (.binBare .add (.ident (localName pfx idx)) (.natural 1))) mid3 .normal := by
        simpa [mid3, evalZigLiteExpr, evalZigBin, hIdx2] using
          ZigLiteStmtExec.assignScalar (st := mid2) (name := localName pfx idx)
            (value := .binBare .add (.ident (localName pfx idx)) (.natural 1))
      have hAg3 : mid3.AgreesFlow pfx (PointLaws.applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env1) := by
        have h := agreesFlow_setScalar_local hAg2 idx (env idx + 1)
        have hEqEnv : PointLaws.update (PointLaws.applyUpdates updates env1) idx (env idx + 1) =
            PointLaws.applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env1 := by
          funext k
          dsimp [PointLaws.update, PointLaws.applyUpdates, PointLaws.argumentsEnv, PointLaws.updatesSubst]
          by_cases hk : idx = k
          · subst hk; simp [LawAutoProver.LawExpr.eval, hEnv1Idx]
          · simp [beq_false_of_ne hk, Ne.symm hk]
        simpa [mid3, hEqEnv] using h
      have hHi3 : mid3.scalars s!"__hi_{localName pfx idx}" = hiVal := by
        dsimp only [mid3, ZigLiteState.setScalar]
        simp [hi_localName_ne_localName pfx idx idx, hHi2]
      have hSteps3 : hiVal - PointLaws.applyUpdates ((idx, .add (.var idx) (.const 1)) :: updates) env1 idx = steps := by
        dsimp [PointLaws.applyUpdates, PointLaws.argumentsEnv, PointLaws.updatesSubst]
        simp [LawAutoProver.LawExpr.eval, hEnv1Idx]
        omega
      have hFn3 : mid3.AgreesFnEnv fnEnv := fun c a => (congrFun (congrFun hFns2 s!"fn_{c}") a).trans (hFn1 c a)
      obtain ⟨target', hRec, hFnOut, hAgOut⟩ :=
        ihF mid3 hiVal bodyCode temps hAg3 hFn3 hHi3 hSteps3 hNotW hNotF hIdxNot hNodup hb hu hSafeAll
      have hFull := ZigLiteBlockExec.append_normal (ZigLiteBlockExec.append_normal hBlock1 hUpd)
        (ZigLiteBlockExec.continue hInc (ZigLiteBlockExec.nil mid3))
      exact ⟨target', ZigLiteStmtExec.whileTrue hgNe hFull hRec, hFnOut, hAgOut⟩
theorem lowerFlow_correct (castU8 : Bool) (pfx : String) (returnLabel : Option String)
    (fnEnv : FnEnv) (f : Flow) (env : PointLaws.Env)
    (res : PointLaws.ExecResult PointLaws.Env) (target : ZigLiteState)
    (hAgree : target.AgreesFlow pfx env) (hFn : target.AgreesFnEnv fnEnv)
    (hSafe : FlowSafe (castU8 && returnLabel.isNone) f env)
    (hEval : Flow.Evaluates fnEnv f env res)
    (blk : ZigBlock) (hLower : lowerFlow castU8 pfx returnLabel f = .ok blk) :
    ∃ target', ZigLiteBlockExec target blk target' (expectedFlowControl returnLabel res) ∧
      target'.AgreesFnEnv fnEnv ∧
      (∀ env', res = .cont env' → target'.AgreesFlow pfx env') := by
  simp only [lowerFlow] at hLower
  cases hc : lowerFlowM castU8 pfx returnLabel f with
  | error _ => simp [hc, bind, Except.bind] at hLower
  | ok code =>
    simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLower
    subst blk
    exact lowerFlowM_correct castU8 pfx returnLabel fnEnv f env res target hAgree hFn hSafe hEval code hc

end Aethel.PointPackage

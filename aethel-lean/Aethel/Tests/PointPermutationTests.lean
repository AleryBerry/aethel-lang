import Aethel.Laws.PointPermutation

namespace Aethel.PointCollections

open LawAutoProver PointLaws CacheLayout Core

private def contradictoryArrEvidence : ArrEvidenceProvider := fun facts _goal =>
  if hFalse : ArrProp.ff ∈ facts then
    some ⟨fun _ hValid => False.elim (hValid .ff hFalse)⟩
  else none

private def semanticOnlyPosts (_ : ArrExpr) : List ArrProp := [.perm 0 1]

#guard proveArrPoint [.ff] (.perm 0 1) == false

#guard match ArrFlow.checkBlockWithEvidence [] [] [] semanticOnlyPosts
    contradictoryArrEvidence [.ff] (ArrFlow.ret (.const 0)) with
  | .ok _ => true
  | .error _ => false

#guard match ArrFlow.checkBlockWith [] [] [] semanticOnlyPosts [.ff]
    (ArrFlow.ret (.const 0)) with
  | .ok _ => false
  | .error _ => true

namespace CollSource

#guard match parseExpr {} (tokenize "10 - 3 - 2") with
  | .ok (.sub (.sub (.const 10) (.const 3)) (.const 2), [.eof]) => true
  | _ => false

#guard match parseExpr {} (tokenize "1 + 2 + 3") with
  | .ok (.add (.add (.const 1) (.const 2)) (.const 3), [.eof]) => true
  | _ => false

#guard match parseExpr {} (tokenize "min(8 * 2, max(5, 3))") with
  | .ok (.min (.mulConst 2 (.const 8)) (.max (.const 5) (.const 3)), [.eof]) => true
  | _ => false

private def scalarOriginCtx : Ctx :=
  let (_, ctx₁) := Ctx.bindScalar {} "x" 32
  let (_, _, ctx₂) := Ctx.updateScalar ctx₁ "x"
  ctx₂

#guard match parseExpr scalarOriginCtx (tokenize "old(x)") with
  | .ok (.var 0, [.eof]) => true
  | _ => false

private def arrayOriginCtx : Ctx :=
  let (_, ctx₁) := Ctx.bindArr {} "arr"
  let (_, _, ctx₂) := Ctx.updateArr ctx₁ "arr"
  let (_, ctx₃) := Ctx.bindScalar ctx₂ "i"
  ctx₃

#guard match parseExpr arrayOriginCtx (tokenize "old(arr)[i]") with
  | .ok (.select (.var 0) (.var 0), [.eof]) => true
  | _ => false

#guard match parseBlock scalarOriginCtx [] (tokenize "x = x; }") with
  | .ok (.obligations [_] (.bind 2 (.var 1) .cont), ctx, [.eof]) =>
    ctx.lookupScalar "x" == some 2 && ctx.lookupScalarOrig "x" == some 0
  | _ => false

#guard match parseBlock scalarOriginCtx []
    (tokenize "if x > 0 { x = 1; } else { x = 2; } x = 3; }") with
  | .ok (.ifJoin _ _ _ _, ctx, [.eof]) =>
    ctx.lookupScalar "x" == some 5 && ctx.lookupScalarOrig "x" == some 0 &&
      (4, 2) ∈ ctx.scalarCopies && (4, 3) ∈ ctx.scalarCopies &&
      ctx.scalarWidths.contains (2, 32) && ctx.scalarWidths.contains (3, 32) &&
      ctx.scalarWidths.contains (4, 32)
  | _ => false

#guard match parseBlock scalarOriginCtx []
    (tokenize "for i in 0..3 invariant { always x <= i; } { x = 1; } x = 2; }") with
  | .ok (_, ctx, [.eof]) =>
    ctx.lookupScalar "x" == some 5 && ctx.lookupScalarOrig "x" == some 0
  | _ => false

#guard match parseBlock scalarOriginCtx []
    (tokenize "while x > 0 invariant { always x <= old(x); } decreases x { x = x - 1; } x = 2; }") with
  | .ok (_, ctx, [.eof]) =>
    ctx.lookupScalar "x" == some 4 && ctx.lookupScalarOrig "x" == some 0
  | _ => false

#guard match parseFunctions (tokenize "fn inc(x: u8) -> u8 law { when x > 0; always result > 0; } { return x; }") with
  | .ok [fn] => fn.preconditions.length == 1 && fn.postconditions.length == 1
  | _ => false

private partial def flowHasCall : ArrFlow → Bool
  | .call _ _ _ _ _ _ _ _ _ => true
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next
  | .arrayCopy _ _ next => flowHasCall next
  | .branch _ yes no => flowHasCall yes || flowHasCall no
  | .ifJoin _ yes no next => flowHasCall yes || flowHasCall no || flowHasCall next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    flowHasCall body || flowHasCall next

#guard match parseFunctions (tokenize
    "fn id(x: u8) -> u8 { return x; } fn main() -> u8 { let y = id(4); return y; }") with
  | .ok [_, main] => flowHasCall main.flow
  | _ => false


#guard arrWidthEntriesAgree [(0, 8), (1, 16), (0, 8)] == true
#guard arrWidthEntriesAgree [(0, 8), (1, 16), (0, 16)] == false
#guard match mergeWidthEntryLists [(0, 8), (0, 16)] [] with
  | .error msg => msg == "conflicting scalar widths for a shared SSA ID"
  | .ok _ => false
#guard match mergeWidthEntryLists [] [(0, 8), (0, 16)] with
  | .error msg => msg == "conflicting array widths for a shared SSA ID"
  | .ok _ => false
#guard match mergeWidthEntryLists [(0, 8), (0, 8)] [(0, 16), (0, 16)] with
  | .ok artifact =>
    artifact.toCtx.scalarBits 0 == some 8 &&
      artifact.toCtx.arrayBits 0 == some 16
  | .error _ => false
#guard match mergeWidthEntryLists [(0, 8)] [] with
  | .ok artifact =>
    let badFn : ArrFn := {
      name := "unknown_width_copy"
      params := []
      resultBits := 8
      resultId := 0
      nextVar := 1
      nextArr := 0
      arrayParamResults := []
      flow := .ret (.const 0)
      preconditions := []
      postconditions := []
      widths := artifact.toCtx
      scalarCopies := [(0, 7)]
      scalarWidthEntries := [(0, 8)]
    }
    !(widthMetadataSupported artifact badFn)
  | .error _ => false


private def callArrayOutputs (callee : String) : ArrFlow → List (Nat × Nat)
  | .ret _ | .cont | .unreachable => []
  | .call name _ _ _ outputs _ _ body next =>
    (if name == callee then outputs else []) ++
      callArrayOutputs callee body ++ callArrayOutputs callee next
  | .bind _ _ next | .arrayInit _ _ next | .arrayRead _ _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next
  | .obligations _ next | .assert _ next => callArrayOutputs callee next
  | .branch _ yes no => callArrayOutputs callee yes ++ callArrayOutputs callee no
  | .ifJoin _ yes no next =>
    callArrayOutputs callee yes ++ callArrayOutputs callee no ++ callArrayOutputs callee next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    callArrayOutputs callee body ++ callArrayOutputs callee next

private def flowHasLoopCallCopyBack (isFor : Bool) (callee : String)
    (finalParamId callerCarrierId : Nat) : ArrFlow → Bool
  | .ret _ | .cont | .unreachable => false
  | .whileLoop _ _ _ body _ updates next =>
    ((!isFor) && (callArrayOutputs callee body).any fun (dst, src) =>
      src == finalParamId &&
        updates.any (fun (carrier, updated) => carrier == callerCarrierId && updated == dst)) ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId body ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId next
  | .forRange _ _ _ _ body _ updates next =>
    (isFor && (callArrayOutputs callee body).any fun (dst, src) =>
      src == finalParamId &&
        updates.any (fun (carrier, updated) => carrier == callerCarrierId && updated == dst)) ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId body ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId next
  | .bind _ _ next | .arrayInit _ _ next | .arrayRead _ _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next
  | .obligations _ next | .assert _ next =>
    flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId next
  | .call _ _ _ _ _ _ _ body next =>
    flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId body ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId next
  | .branch _ yes no =>
    flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId yes ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId no
  | .ifJoin _ yes no next =>
    flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId yes ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId no ||
      flowHasLoopCallCopyBack isFor callee finalParamId callerCarrierId next

private def flowHasForArrayCarriers (carrierIds : List Nat) : ArrFlow → Bool
  | .ret _ | .cont | .unreachable => false
  | .forRange _ _ _ _ body _ updates next =>
    carrierIds.all (fun carrierId => updates.any (fun (dst, _) => dst == carrierId)) ||
      flowHasForArrayCarriers carrierIds body ||
      flowHasForArrayCarriers carrierIds next
  | .whileLoop _ _ _ body _ _ next =>
    flowHasForArrayCarriers carrierIds body || flowHasForArrayCarriers carrierIds next
  | .bind _ _ next | .arrayInit _ _ next | .arrayRead _ _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next
  | .obligations _ next | .assert _ next =>
    flowHasForArrayCarriers carrierIds next
  | .call _ _ _ _ _ _ _ body next =>
    flowHasForArrayCarriers carrierIds body || flowHasForArrayCarriers carrierIds next
  | .branch _ yes no =>
    flowHasForArrayCarriers carrierIds yes || flowHasForArrayCarriers carrierIds no
  | .ifJoin _ yes no next =>
    flowHasForArrayCarriers carrierIds yes || flowHasForArrayCarriers carrierIds no ||
      flowHasForArrayCarriers carrierIds next

private def loopArrayUpdateCount : ArrFlow → Nat
  | .ret _ | .cont | .unreachable => 0
  | .whileLoop _ _ _ body _ updates next =>
    updates.length + loopArrayUpdateCount body + loopArrayUpdateCount next
  | .forRange _ _ _ _ body _ updates next =>
    updates.length + loopArrayUpdateCount body + loopArrayUpdateCount next
  | .bind _ _ next | .arrayInit _ _ next | .arrayRead _ _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next
  | .obligations _ next | .assert _ next =>
    loopArrayUpdateCount next
  | .call _ _ _ _ _ _ _ body next =>
    loopArrayUpdateCount body + loopArrayUpdateCount next
  | .branch _ yes no => loopArrayUpdateCount yes + loopArrayUpdateCount no
  | .ifJoin _ yes no next =>
    loopArrayUpdateCount yes + loopArrayUpdateCount no + loopArrayUpdateCount next

private def flowHasArrayWriteFrom (arrayId : Nat) : ArrFlow → Bool
  | .arrayWrite _ src _ _ next =>
    src == arrayId || flowHasArrayWriteFrom arrayId next
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .arrayInit _ _ next | .arrayRead _ _ _ next
  | .arraySwap _ _ _ _ next | .arrayCopy _ _ next | .obligations _ next | .assert _ next =>
    flowHasArrayWriteFrom arrayId next
  | .call _ _ _ _ _ _ _ body next =>
    flowHasArrayWriteFrom arrayId body || flowHasArrayWriteFrom arrayId next
  | .branch _ yes no =>
    flowHasArrayWriteFrom arrayId yes || flowHasArrayWriteFrom arrayId no
  | .ifJoin _ yes no next =>
    flowHasArrayWriteFrom arrayId yes || flowHasArrayWriteFrom arrayId no ||
      flowHasArrayWriteFrom arrayId next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    flowHasArrayWriteFrom arrayId body || flowHasArrayWriteFrom arrayId next

private partial def flowHasReturningBranchArrayWriteFrom (arrayId : Nat) : ArrFlow → Bool
  | .branch _ yes no =>
    (flowHasArrayWriteFrom arrayId yes && arrFlowAlwaysReturns yes) ||
      (flowHasArrayWriteFrom arrayId no && arrFlowAlwaysReturns no) ||
      flowHasReturningBranchArrayWriteFrom arrayId yes ||
      flowHasReturningBranchArrayWriteFrom arrayId no
  | .ifJoin _ yes no next =>
    (flowHasArrayWriteFrom arrayId yes && arrFlowAlwaysReturns yes) ||
      (flowHasArrayWriteFrom arrayId no && arrFlowAlwaysReturns no) ||
      flowHasReturningBranchArrayWriteFrom arrayId yes ||
      flowHasReturningBranchArrayWriteFrom arrayId no ||
      flowHasReturningBranchArrayWriteFrom arrayId next
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next
  | .arrayCopy _ _ next =>
    flowHasReturningBranchArrayWriteFrom arrayId next
  | .call _ _ _ _ _ _ _ body next =>
    flowHasReturningBranchArrayWriteFrom arrayId body ||
      flowHasReturningBranchArrayWriteFrom arrayId next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    flowHasReturningBranchArrayWriteFrom arrayId body ||
      flowHasReturningBranchArrayWriteFrom arrayId next

private partial def flowHasArrayCopy (dst src : Nat) : ArrFlow → Bool
  | .arrayCopy d s next => (d == dst && s == src) || flowHasArrayCopy dst src next
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next =>
    flowHasArrayCopy dst src next
  | .call _ _ _ _ outputs _ _ body next =>
    (outputs.any fun (d, s) => d == dst && s == src) ||
      flowHasArrayCopy dst src body || flowHasArrayCopy dst src next
  | .branch _ yes no => flowHasArrayCopy dst src yes || flowHasArrayCopy dst src no
  | .ifJoin _ yes no next =>
    flowHasArrayCopy dst src yes || flowHasArrayCopy dst src no || flowHasArrayCopy dst src next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    flowHasArrayCopy dst src body || flowHasArrayCopy dst src next

#guard match parseFunctions (tokenize
    "fn inc(x: u8) -> u8 law { when x > 0; always result > 0; } { return x; } fn main() -> u8 { let r = inc(1); return r; }") with
  | .ok [_, main] =>
    flowHasProp (.lt (.const 0) (.const 1)) main.flow &&
      flowHasProp (.lt (.const 0) (.var 3)) main.flow
  | _ => false

#guard match parseFunctions (tokenize
    "fn inc(x: u8) -> u8 law { when x > 0; always result > 0; } { return x; } fn main() -> u8 { let r = inc(1); return r; }") with
  | .ok [_, main] =>
    !(flowHasProp (.lt (.const 0) (.const 0)) main.flow)
  | _ => false

#guard match parseFunctions (tokenize
    "fn inc(x: u8) -> u8 law { when x > 0; always result > 0; } { return x; } fn main() -> u8 { let r = inc(0); return r; }") with
  | .ok [_, main] =>
    flowHasProp (.lt (.const 0) (.const 0)) main.flow
  | _ => false

#guard match parseFunctions (tokenize
    "fn read_only_for(arr: [u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { if arr[i] == 0 { return i; } } arr.len }") with
  | .ok _ => !(checkParsedSource
      "fn read_only_for(arr: [u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { if arr[i] == 0 { return i; } } arr.len }").isOk
  | .error _ => false

#guard !(checkParsedSource
    "fn find_index(arr: [u8]) -> u32 { for i in 0..arr.len { if arr[i] == 0 { return i; } } return 0; }").isOk

-- The same loop-index and not-found returns are admissible with a checked
-- bound that makes both values fit the declared u32 result.
#guard (checkParsedSource
    "fn find_index(arr: [u8]) -> u32 law { when arr.len < 4294967296; } { for i in 0..arr.len { if arr[i] == 0 { return i; } } return arr.len; }").isOk

-- A known u16 value cannot be returned through a narrower u8 result.
#guard !(checkParsedSource "fn narrow(x: u16) -> u8 { return x; }").isOk

-- A scalar local with an unsupported inferred range must not be silently
-- assigned sentinel width zero and admitted without a fit obligation.
#guard !(checkParsedSource
  "fn unknown_len(arr: [u8]) -> u8 { let n = arr.len; return 0; }").isOk

-- A solver-visible precondition can justify an arithmetic value at an array
-- write boundary even when conservative operand-width inference cannot.
#guard (checkParsedSource
    "fn add_fit(x: u8) -> u8 law { when x < 255; } { let mut data = [128]; data[0] = x + 1; return data[0]; }").isOk

-- Branch facts must remain available at a checked arithmetic write boundary.
#guard (checkParsedSource
    "fn branch_fit(x: u8) -> u8 { let mut data = [128]; if x < 255 { data[0] = x + 1; } return data[0]; }").isOk

-- Loop-carried array versions must retain their element-width contract.
#guard (checkParsedSource
    "fn loop_fit(x: u8) -> u8 law { when x < 255; } { let mut data = [128]; for i in 0..1 { data[0] = x + 1; } return 0; }").isOk

-- Scalar call inputs are checked under the caller's facts, not by heuristic
-- width estimates alone, and the callee's result-width postcondition reaches
-- a fixed-width caller binding.
#guard (checkParsedSource
    "fn identity(x: u8) -> u8 { return x; } fn call_fit(x: u8) -> u8 law { when x < 255; } { let y = identity(x + 1); let mut data = [128]; data[0] = y; return 0; }").isOk

#guard match parseFunctions (tokenize
    "fn read_only_while(arr: [u8]) -> u32 law { always result <= arr.len } { while arr.len > 0 invariant { always 0 <= arr.len } decreases arr.len { if arr[0] == 0 { return 0; } } arr.len }") with
  | .ok _ => !(checkParsedSource
      "fn read_only_while(arr: [u8]) -> u32 law { always result <= arr.len } { while arr.len > 0 invariant { always 0 <= arr.len } decreases arr.len { if arr[0] == 0 { return 0; } } arr.len }").isOk
  | .error _ => false

#guard match parseFunctions (tokenize
    "fn write_for(arr: [mut u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { arr[i] = 1; } return 0; }") with
  | .ok [fn] => fn.arrayParamResults.length == 1 &&
      fn.arrayParamResults.any (fun (paramId, finalId) => paramId != finalId)
  | _ => false

#guard match parseFunctions (tokenize
    "fn write_while(arr: [mut u8]) -> u32 law { always result <= arr.len } { while arr.len > 0 invariant { always 0 <= arr.len } decreases arr.len { arr[0] = 1; } return 0; }") with
  | .ok [fn] => fn.arrayParamResults.length == 1 &&
      fn.arrayParamResults.any (fun (paramId, finalId) => paramId != finalId)
  | _ => false

#guard match parseFunctions (tokenize
    "fn swap_in_for(arr: [mut u8], i: u32, j: u32) -> u32 law { always perm(arr, old(arr)) } { for k in 0..arr.len { swap(arr, i, j); } return 0; }") with
  | .ok [fn] => fn.arrayParamResults.length == 1 &&
      fn.arrayParamResults.any (fun (paramId, finalId) => paramId != finalId)
  | _ => false

#guard match parseFunctions (tokenize
    "fn multi_write(arr: [mut u8], other: [mut u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { arr[i] = 1; other[i] = 2; } return 0; }") with
  | .ok [fn] =>
    fn.arrayParamResults.length == 2 &&
      fn.arrayParamResults.all (fun (paramId, finalId) => paramId != finalId) &&
      (fn.arrayParamResults.map Prod.snd).eraseDups.length == 2 &&
      flowHasForArrayCarriers (fn.arrayParamResults.map Prod.snd) fn.flow
  | _ => false

#guard match parseFunctions (tokenize
    "fn nested_outer(arr: [mut u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { for j in 0..i { arr[j] = 0; } } return 0; }") with
  | .ok [fn] => fn.arrayParamResults.length == 1 &&
      fn.arrayParamResults.any (fun (paramId, finalId) => paramId != finalId)
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(values: [mut u8]) -> u8 { values[0] = 1; return 0; } fn caller(data: [mut u8]) -> u8 { for n in 0..data.len { set_first(data); } return 0; }") with
  | .ok [helper, caller] =>
    match helper.arrayParamResults, caller.arrayParamResults with
    | [(paramId, finalId)], [(callerParamId, carrierId)] =>
      paramId != finalId && callerParamId != carrierId &&
        flowHasLoopCallCopyBack true helper.name finalId carrierId caller.flow
    | _, _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(values: [mut u8]) -> u8 { values[0] = 1; return 0; } fn caller(data: [mut u8]) -> u8 { while data.len > 0 invariant { always 0 <= data.len } decreases data.len { set_first(data); } return 0; }") with
  | .ok [helper, caller] =>
    match helper.arrayParamResults, caller.arrayParamResults with
    | [(paramId, finalId)], [(callerParamId, carrierId)] =>
      paramId != finalId && callerParamId != carrierId &&
        flowHasLoopCallCopyBack false helper.name finalId carrierId caller.flow
    | _, _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn branch_return_write(arr: [mut u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { if arr[i] == 0 { arr[i] = 1; return 0; } } return 0; }") with
  | .ok [fn] =>
    match fn.arrayParamResults with
    | [(paramId, carrierId)] =>
      paramId != carrierId && flowHasReturningBranchArrayWriteFrom carrierId fn.flow
    | _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn branch_return_write_while(arr: [mut u8]) -> u32 law { always result <= arr.len } { while arr.len > 0 invariant { always 0 <= arr.len } decreases arr.len { if arr[0] == 0 { arr[0] = 1; return 0; } } return 0; }") with
  | .ok [fn] =>
    match fn.arrayParamResults with
    | [(paramId, carrierId)] =>
      paramId != carrierId && flowHasReturningBranchArrayWriteFrom carrierId fn.flow
    | _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(values: [mut u8]) -> u8 { values[0] = 1; return 0; } fn direct_and_helper(data: [mut u8]) -> u8 { for n in 0..data.len { data[n] = 2; set_first(data); } return 0; }") with
  | .ok [helper, caller] =>
    match helper.arrayParamResults, caller.arrayParamResults with
    | [(paramId, finalId)], [(callerParamId, carrierId)] =>
      paramId != finalId && callerParamId != carrierId &&
        loopArrayUpdateCount caller.flow == 1 &&
        flowHasArrayWriteFrom carrierId caller.flow &&
        flowHasLoopCallCopyBack true helper.name finalId carrierId caller.flow &&
        flowHasArrayCopy carrierId callerParamId caller.flow
    | _, _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(values: [mut u8]) -> u8 { values[0] = 1; return 0; } fn direct_and_helper_while(data: [mut u8]) -> u8 { while data.len > 0 invariant { always 0 <= data.len } decreases data.len { data[0] = 2; set_first(data); } return 0; }") with
  | .ok [helper, caller] =>
    match helper.arrayParamResults, caller.arrayParamResults with
    | [(paramId, finalId)], [(callerParamId, carrierId)] =>
      paramId != finalId && callerParamId != carrierId &&
        loopArrayUpdateCount caller.flow == 1 &&
        flowHasArrayWriteFrom carrierId caller.flow &&
        flowHasLoopCallCopyBack false helper.name finalId carrierId caller.flow &&
        flowHasArrayCopy carrierId callerParamId caller.flow
    | _, _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn repeated_write(arr: [mut u8]) -> u32 law { always result <= arr.len } { for i in 0..arr.len { arr[i] = 1; arr[i] = 2; } return 0; }") with
  | .ok [fn] =>
    match fn.arrayParamResults with
    | [(paramId, carrierId)] =>
      paramId != carrierId && loopArrayUpdateCount fn.flow == 1
    | _ => false
  | _ => false

private partial def flowHasArrayRead (dst arr : Nat) : ArrFlow → Bool
  | .arrayRead d a _ next => (d == dst && a == arr) || flowHasArrayRead dst arr next
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next | .arrayCopy _ _ next =>
    flowHasArrayRead dst arr next
  | .call _ _ _ _ _ _ _ body next => flowHasArrayRead dst arr body || flowHasArrayRead dst arr next
  | .branch _ yes no => flowHasArrayRead dst arr yes || flowHasArrayRead dst arr no
  | .ifJoin _ yes no next =>
    flowHasArrayRead dst arr yes || flowHasArrayRead dst arr no || flowHasArrayRead dst arr next
  | .whileLoop _ _ _ body _ _ next | .forRange _ _ _ _ body _ _ next =>
    flowHasArrayRead dst arr body || flowHasArrayRead dst arr next

private partial def flowHasArrayUpdate (dst src : Nat) : ArrFlow → Bool
  | .whileLoop _ _ _ body _ updates next =>
    (dst, src) ∈ updates || flowHasArrayUpdate dst src body || flowHasArrayUpdate dst src next
  | .forRange _ _ _ _ body _ updates next =>
    (dst, src) ∈ updates || flowHasArrayUpdate dst src body || flowHasArrayUpdate dst src next
  | .ret _ | .cont | .unreachable => false
  | .bind _ _ next | .obligations _ next | .assert _ next | .arrayInit _ _ next
  | .arrayRead _ _ _ next | .arrayWrite _ _ _ _ next | .arraySwap _ _ _ _ next
  | .arrayCopy _ _ next => flowHasArrayUpdate dst src next
  | .call _ _ _ _ _ _ _ body next => flowHasArrayUpdate dst src body || flowHasArrayUpdate dst src next
  | .branch _ yes no => flowHasArrayUpdate dst src yes || flowHasArrayUpdate dst src no
  | .ifJoin _ yes no next =>
    flowHasArrayUpdate dst src yes || flowHasArrayUpdate dst src no || flowHasArrayUpdate dst src next

#guard match parseFunctions (tokenize
    "fn mutate(arr: [mut u8]) -> u8 { for i in 0..arr.len { arr[i] = 1; } return 0; }") with
  | .ok [fn] => flowHasArrayCopy 1 0 fn.flow && flowHasArrayUpdate 1 2 fn.flow
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(arr: [mut u8]) -> u8 law { when arr.len > 0; always arr[0] == 7; } { arr[0] = 7; return 0; } fn main() -> u8 { let mut data = [128]; set_first(data); let value = data[0]; return value; }") with
  | .ok [_, main] => flowHasArrayCopy 3 1 main.flow && flowHasArrayRead 3 3 main.flow
  | _ => false

#guard match parseFunctions (tokenize
    "fn set_first(arr: [mut u8]) -> u8 law { when arr.len > 0; always arr[0] == 7; } { arr[0] = 7; return 0; } fn main() -> u8 { let mut data = [128]; set_first(data); let value = data[0]; return value; }") with
  | .ok [_, main] =>
    flowHasProp (.lt (.const 0) (.arrLen 2)) main.flow
  | _ => false

-- Regression: the first literal fixes u8 width, and later fitting values remain accepted.
#guard (parseFunctions (tokenize "fn main() -> u8 { let data = [128, 255]; return 0; }")).isOk
-- Regression: the first value 1 has minimum unsigned width u1, not u8.
#guard (parseFunctions (tokenize "fn main() -> u8 { let data = [1, 1]; return 0; }")).isOk
-- Regression: a later literal cannot silently widen the inferred local array.
#guard match parseFunctions (tokenize "fn main() -> u8 { let data = [1, 256]; return 0; }") with
  | .ok _ => !(checkParsedSource "fn main() -> u8 { let data = [1, 256]; return 0; }").isOk
  | _ => false
-- Regression: empty literals have no first element from which to infer a width.
#guard match parseFunctions (tokenize "fn main() -> u8 { let data = []; return 0; }") with
  | .error _ => true
  | _ => false
-- Regression: writes must fit the current array element width.
#guard match parseFunctions (tokenize "fn main() -> u8 { let data = [1]; data[0] = 256; return 0; }") with
  | .ok _ => !(checkParsedSource "fn main() -> u8 { let data = [1]; data[0] = 256; return 0; }").isOk
  | _ => false
-- Regression: helper array inputs require exactly matching element widths.
#guard match parseFunctions (tokenize
    "fn take(data: [u16]) -> u8 { return 0; } fn main() -> u8 { let data = [1]; take(data); return 0; }") with
  | .error _ => true
  | _ => false
-- Regression: typed scalar values cannot be narrowed through an array write.
#guard match parseFunctions (tokenize
    "fn main() -> u8 { let data = [1]; let wide: u32 = 300; data[0] = wide; return 0; }") with
  | .ok _ => !(checkParsedSource
      "fn main() -> u8 { let data = [1]; let wide: u32 = 300; data[0] = wide; return 0; }").isOk
  | _ => false
-- Regression: the result width, not just operand widths, must fit a u8 write.
#guard match parseFunctions (tokenize
    "fn main(x: u8) -> u8 { let mut data = [128]; data[0] = x + 1; return 0; }") with
  | .ok _ => !(checkParsedSource
      "fn main(x: u8) -> u8 { let mut data = [128]; data[0] = x + 1; return 0; }").isOk
  | _ => false
-- Regression: constant multiplication accounts for the product's result range.
#guard match parseFunctions (tokenize
    "fn main(x: u8) -> u8 { let mut data = [128]; data[0] = x * 2; return 0; }") with
  | .ok _ => !(checkParsedSource
      "fn main(x: u8) -> u8 { let mut data = [128]; data[0] = x * 2; return 0; }").isOk
  | _ => false
-- Regression: a provably small constant sum remains admissible in a u8 write.
#guard (parseFunctions (tokenize
    "fn main() -> u8 { let mut data = [128]; data[0] = 1 + 1; return 0; }")).isOk
#guard (parseFunctions (tokenize
    "fn main() -> u8 { let mut data = [128]; data[0] = 1 * 2; return 0; }")).isOk
-- Regression: an untyped loop index cannot silently flow into an array write.
#guard match parseFunctions (tokenize
    "fn main() -> u8 { let mut data = [128]; for i in 0..257 { data[0] = i; } return 0; }") with
  | .ok _ => !(checkParsedSource
      "fn main() -> u8 { let mut data = [128]; for i in 0..257 { data[0] = i; } return 0; }").isOk
  | _ => false
-- Regression: the first literal's minimum unsigned width is u1.
#guard inferLiteralWidth {} [.const 1] == some 8
-- Regression: known typed scalar parameters are valid literal elements when they fit.
#guard (parseFunctions (tokenize
    "fn make(x: u8) -> u8 { let copy = x; let data = [copy, 1]; let y = data[0]; data[1] = y; return 0; }")).isOk
#guard match parseFunctions (tokenize
    "fn make(x: u8) -> u8 { let data = [x, 1]; return 0; }") with
  | .ok [fn] =>
    fn.widths.scalarBits 0 == some 8 &&
      fn.widths.arrayBits 0 == some 8 &&
      fn.widths.arrayBits 1 == none
  | _ => false
#guard match parseFunctions (tokenize
    "fn make(x: u8) -> u8 { let data = [x]; data[0] = x; return 0; }") with
  | .ok [fn] =>
    fn.widths.arrayBits 0 == some 8 &&
      fn.widths.arrayBits 1 == some 8 &&
      (1, 0) ∈ fn.arrayCopies
  | _ => false

-- Width metadata is retained as finite entries alongside its lookup view.
#guard match parseFunctions (tokenize
    "fn first(x: u8) -> u8 { return x; } fn second(y: u16) -> u16 { return y; }") with
  | .ok [first, second] =>
    (0, 8) ∈ first.scalarWidthEntries &&
      (1, 8) ∈ first.scalarWidthEntries &&
      (2, 16) ∈ second.scalarWidthEntries &&
      (3, 16) ∈ second.scalarWidthEntries &&
      match first.params, second.params with
      | [firstParam], [secondParam] =>
        firstParam.id < first.nextVar &&
          first.nextVar ≤ secondParam.id &&
          secondParam.id < second.nextVar &&
          match CollSource.mergeArrFnWidths [first, second] with
          | .ok artifact =>
            artifact.toCtx.scalarBits 0 == some 8 &&
              artifact.toCtx.scalarBits 2 == some 16 &&
              (1, 8) ∈ artifact.scalarEntries &&
              (3, 16) ∈ artifact.scalarEntries
          | .error _ => false
      | _, _ => false
  | _ => false

#guard match parseFunctions (tokenize
    "fn first(arr: [u8]) -> u8 { return 0; } fn second(values: [u16]) -> u16 { return 0; }") with
  | .ok [first, second] =>
    (0, 8) ∈ first.arrayWidthEntries &&
      (1, 16) ∈ second.arrayWidthEntries &&
      match first.params, second.params with
      | [firstParam], [secondParam] =>
        firstParam.id < first.nextArr &&
          first.nextArr ≤ secondParam.id &&
          secondParam.id < second.nextArr
      | _, _ => false
  | _ => false

#guard match admitCollectionProofSource (task3TestPackage
    "fn find_index(arr: [u8]) -> u32 law { when arr.len < 4294967296; } { for i in 0..arr.len { if arr[i] == 0 { return i; } } return arr.len; }") with
  | .ok adm => adm.certificates.length == 1 &&
      (adm.certificates.head?.map (·.name) == some "find_index")
  | .error _ => false

#guard match admitCollectionProofSource (task3TestPackage
    "fn find_index(arr: [u8]) -> u32 { for i in 0..arr.len { if arr[i] == 0 { return i; } } return 0; }") with
  | .ok _ => false
  | .error _ => true

#guard match admitCollectionProofSource (task3TestPackage
    "fn set_first(values: [mut u8]) -> u8 law { when values.len > 0; } { values[0] = 7; return 0; } fn main(data: [mut u8]) -> u8 law { when data.len > 0; } { set_first(data); return 0; }") with
  | .ok adm => adm.certificates.length == 2 &&
      (adm.certificates.head?.map (·.name) == some "set_first")
  | .error _ => false

/- Task 5 regression: a call after an array write whose precondition is
provable only from the write's disjoint fact (`dst[1] == src[1]` after
`dst[0] = 7`). The checker accepts; exact fact threading in `buildExact`
admits it (the framed `FlowOKs` threading drops the disjoint fact). -/
#guard match admitCollectionProofSource (task3TestPackage
    "fn probe(a: [u8], b: [u8]) -> u8 law { when a[1] == b[1]; } { return 0; } fn main() -> u8 { let mut dst = [128, 129]; let mut src = [128, 129]; dst[0] = 7; let r = probe(dst, src); return r; }") with
  | .ok adm => adm.certificates.length == 2 &&
      (adm.certificates.head?.map (·.name) == some "probe")
  | .error _ => false



end CollSource

end Aethel.PointCollections

# Two-Agent Plan: Minimum Viable End-to-End Law System

This plan extends the working slice/array law engine (`PointCollections.lean`, `PointPermutation.lean`, `PointMIR.lean`) with the **5 missing pieces** needed to verify, refute, build, and run real algorithms end-to-end:

1. **Mutable scalars + mutable arrays across `if`, `for`, and `while` loops** (with `invariant` and `decreases` termination).
2. **Quantifier preservation across out-of-range writes** (writing `arr[i] = v` preserves `forall k in 0..i => P(arr[k])`, unlocking prefix-invariant array loops).
3. **Multi-function calls checked by `law` contract** (verifying each function standalone against its `when`/`always` clauses, checking `when` obligations at call sites, and splicing the verified callee flow so callers inherit `always` facts without threading a `FnEnv` through 2,700 lines of proofs).
4. **Concrete array-element counterexamples** (printing `arr_0[0] = 31` and skolemizing failed `forall` goals in diagnostics — zero proof overhead).
5. **Validated native `aethel build` & `aethel run`** (lowering `for`/`while`/arrays to Zig and wiring the compiler gate so verified array algorithms compile and run natively).

---

## Global Rules Both Agents Must Follow

1. **Zero proof shortcuts (`AGENTS.md` + `scripts/audit_proofs.py`):**
   - Never write `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` anywhere in `aethel-lean/`.
   - **Trap alert:** `scripts/audit_proofs.py` regex-bans `\badmit\b` even as a variable or function name! Name functions `verify...` or `admitCollection...`, never `admit`.
   - Zero Lean compiler warnings (`unusedSimpArgs`, unused variables, etc.).
2. **No giant inline proofs:** Never add >10 lines directly inside `ArrAccepted.safe_and_cont` in `aethel-lean/Aethel/Laws/PointCollections.lean` (it will hit `maxHeartbeats`). Prove standalone `private theorem ...` helpers above it and call them in 3 lines.
3. **Explicit environment args on framing lemmas:** Whenever calling `filterArrAvoidsArrs_holds` or `filterArrAvoidsVars_holds`, **always** pass `(env := ...) (ae1 := ...) (ae2 := ...)` and `(env1 := ...) (env2 := ...) (aenv := ...)` explicitly so Lean never leaves `?m` metavariables.
4. **Strict File Ownership (Zero Overlap):**
   - **Agent 1 touches ONLY:**
     - `aethel-lean/Aethel/Laws/PointCollections.lean`
     - `aethel-lean/Aethel/Laws/PointPermutation.lean`
     - `aethel-lean/Audit.lean`
   - **Agent 2 touches ONLY:**
     - `aethel-lean/Aethel/Laws/PointMIR.lean`
     - `aethel-zig/src/verify/point_mir.zig`
     - `aethel-zig/src/main.zig`
     - `scripts/test_point_laws.py`
     - `docs/VERIFICATION_STATUS.md`

> **Execution order:** Either apply the 10-line **Step 0** below first and run Agent 1 and Agent 2 **in parallel** in separate git worktrees, or let **Agent 1 finish first** and then run **Agent 2**.

---

## Step 0: Frozen `ArrFlow` Interface Contract (Shared Boundary)

In `aethel-lean/Aethel/Laws/PointCollections.lean`:
1. Change `arrUpdates : List Nat` on `ArrFlow.whileLoop` and `ArrFlow.forRange` to `arrUpdates : List (Nat × Nat)` (pairs `(loopArrId, bodyEndArrId)` copied back at the end of each loop iteration).
2. Add one constructor to `ArrFlow`:
   ```lean
   | arrayCopy (dstArrId srcArrId : Nat) (next : ArrFlow)
   ```
3. In `aethel-lean/Aethel/Laws/PointMIR.lean`, serialize it in `arrFlowJson` as:
   ```lean
   | .arrayCopy dst src next => node "arrayCopy" [toJson dst, toJson src, arrFlowJson next]
   ```
   and include `updates` / `arrUpdates` in `arrFlowJson` for `.whileLoop` and `.forRange`.

---

## Agent 1 Plan: Lean Proof Core & Collection Verifier

**Owned files:** `aethel-lean/Aethel/Laws/PointCollections.lean`, `aethel-lean/Aethel/Laws/PointPermutation.lean`, `aethel-lean/Audit.lean`.

### Task 1A: Concrete Array-Element & `forall` Counterexamples (Zero Proof Changes)
In `findArrCounterexample` (`aethel-lean/Aethel/Laws/PointCollections.lean`):
1. If `failedGoal` is `.forallRange k lo hi body`, skolemize its negation using a fresh scalar ID `skId := base0 + 1`: replace `.not failedGoal` in `allFacts` with `[.le lo (.var skId), .lt (.var skId) hi, .not (substArrPropVar k (.var skId) body)]`.
2. In `keyParts`, replace `| .sel _ _ => none` with:
   ```lean
   | .sel (.var a) i =>
     match absExpr keys base i with
     | some li => some s!"arr_{a}[{li.eval env}] = {env (base + idx)}"
     | none => none
   | .sel _ _ => none
   ```
   *(Note: `findArrCounterexample` is diagnostic-only; no theorem unfolds it.)*

### Task 1B: `arrayCopy`, Stronger `joinArrFacts`, and `writePreservesForall`
In `aethel-lean/Aethel/Laws/PointCollections.lean`:
1. **`arrayCopy` semantics & proof:**
   - `ArrFlow.runAux`: `| .arrayCopy dst src next => next.runAux fuel (st.1, updateArrEnv st.2 dst (st.2 src))`.
   - Write `substArrId (src dst : Nat)` on `ArrTerm` / `ArrExpr` / `ArrProp` and prove `substArrId_holds` (`st.2 dst = st.2 src → ((substArrId src dst p).Holds st ↔ p.Holds st)`).
   - Add `ArrAccepted.arrayCopy` (requiring `dst ≠ src`): adds `.perm dst src :: .eq (.arrLen dst) (.arrLen src) :: (facts.map (substArrId src dst)) ++ filterArrAvoidsArrs [dst] facts`.
2. **Richer `ifJoin` fact merging (`joinArrFacts`):**
   - When `outY = some fy` and `outN = some fn`, keep:
     - `fy.filter (fun p => proveArrPoint fn p)` (shared `forall`, `perm`, `.arrLen` facts),
     - `fn.filter (fun p => proveArrPoint fy p)` (negated-guard bounds like `arr[i] <= limit` after clamping in `yes`),
     - `.or (conjOf (fy.take 4)) (conjOf (fn.take 4))` (so `PointLaws.provePointSplit` splits scalar updates like `(count == c0 + 1) || (count == c0)` across branches!),
     - plus the existing `filterArrAvoidsArrs ... (filterArrAvoidsVars ... facts)`.
   - Prove a standalone `private theorem joinArrFacts_holds` (`Or.inl` / `Or.inr` + `proveArrPoint_sound`).
3. **Out-of-range `forall` preservation on `arrayWrite` (`writePreservesForall`):**
   - Define `writePreservesForall (dst src : Nat) (idx : ArrExpr) (facts : List ArrProp) : List ArrProp`: for each `.forallRange k lo hi body ∈ facts` where `idx.avoidsVar k` and `proveArrScalar (.le lo (.var k) :: .lt (.var k) hi :: facts) (.ne (.var k) idx) = true`, emit `.forallRange k lo hi (substArrId src dst body)`.
   - Prove standalone `writePreservesForall_holds` (for any `v ∈ [lo, hi)`, `v ≠ idx.eval st`, so `((st.2 src).write (idx.eval st) _).data v = (st.2 src).data v`) and append it to `ArrAccepted.arrayWrite`'s `facts'`.

### Task 1C: Mutating `forRange` and `whileLoop` in `PointCollections.lean`
1. Define `applyArrEnvUpdates (arrUpdates : List (Nat × Nat)) (aenv : ArrEnv) : ArrEnv` (parallel copy of `aenv src` into `dst`, mirroring `applyArrScalarUpdates`).
2. Wire `applyArrEnvUpdates arrUpdates st'.2` into `runArrWhile` and `runArrFor`, and update `runArrWhile_preserves` / `runArrFor_preserves` (`arrUpdates.map Prod.fst`).
3. **Critical termination fix:** In `ArrFlow.runAux` for `.whileLoop g _ m body updates arrUpdates next`, pass `(m.eval st + 1)` as the step count to `runArrWhile` (instead of `fuel`, matching `PointFlow.lean`).
4. Define simultaneous substitution `substLoopUpdates (updates : List (Nat × ArrExpr)) (arrUpdates : List (Nat × Nat)) : ArrProp → ArrProp` (with `safeLoopSubst` binder-capture check) and prove standalone `substLoopUpdates_holds`.
5. Upgrade `ArrAccepted.forRange` to accept arbitrary `updates` and `arrUpdates`, and add `ArrAccepted.whileLoop` checking:
   - `guard.isDecidable = true`,
   - `invs` hold on entry,
   - On `outBody = some outB`: every `inv ∈ invs` holds after `substLoopUpdates`, **and** for `whileLoop` `proveArrPoint outB (.lt nextMeasure measure) = true` (decreasing `Nat` measure).
   - `next` is checked with `.not guard :: invs ++ frameFacts` (for `whileLoop`) or `.eq (.var idx) hi :: invs ++ frameFacts` (for `forRange`).
6. Prove `private theorem whileLoop_safe_and_cont` (strong induction on `steps := measure.eval st + 1` with `measure.eval stCur < steps`, so `steps = 0` is impossible by `omega` and exit guarantees `(.not guard).Holds stEnd`) and `private theorem forRange_safe_and_cont` outside `ArrAccepted.safe_and_cont`.

### Task 1D: Upgrade `CollSource` Parser & Multi-Function Calls in `PointPermutation.lean`
In `aethel-lean/Aethel/Laws/PointPermutation.lean`:
1. **SSA Scalars & Expressions:**
   - Change `Ctx.scalars` to `List (String × Nat × Nat)` (`(name, curId, origId)`), adding `Ctx.updateScalar`.
   - Support `old(x)` -> `.var origId` and `old(arr)[idx]` -> `.select (.var origId) idx`.
   - Make `+`, `+|`, `-`, `-|` left-associative in `parseExpr`, and add `* const`, `min(a, b)`, `max(a, b)`.
   - Support scalar reassignment `x = expr;` -> `Ctx.updateScalar` + `.bind newId expr next`.
2. **Unified `if` Joins & Mutating Loops:**
   - At `if`/`else` with continuation: if either branch updated scalars or arrays, emit `.bind joinVar (.var branchVar)` / `.arrayCopy joinArr branchArr` at the `.cont` leaves of `yesFlow` and `noFlow` so both arms merge into one `Ctx` via `.ifJoin` (always advancing `ctx.nextVar := max ctxY.nextVar ctxN.nextVar` and `ctx.nextArr := max ctxY.nextArr ctxN.nextArr`!).
   - Parse `while cond invariant { ... } decreases expr { ... }` and mutating `for i in lo..hi invariant { ... } { ... }`:
     - Before the loop, allocate fresh loop-carrier IDs (`loopVar` via `.bind`, `loopArr` via `.arrayCopy`) for variables/arrays mutated in the body so `origId` (`old(...)`) is never overwritten.
     - Compute `updates : List (Nat × ArrExpr)` and `arrUpdates : List (Nat × Nat)` from `(loopCarrierId, bodyEndId)`.
     - **Trap alert:** Always advance `nextVar` and `nextArr` past `ctxBody` when parsing `nextFlow` after a loop so `result` never collides with loop-internal IDs!
3. **Multi-Function Contract Calls (`let r = callee(args...);` or `callee(args...);`):**
   - Parse `when` and `always` clauses into `ArrFn.preconditions` and `ArrFn.postconditions` for every `fn` in the file, and verify every `fn` standalone in `admitCollectionProofSource`.
   - When parsing a call to an already-parsed earlier `ArrFn`:
     1. Emit `.obligations instantiatedPres` (checking `callee`'s `when` preconditions at the call site).
     2. Alpha-rename `callee.flow` to fresh scalar/array IDs (`offsetVar := ctx.nextVar`, `offsetArr := ctx.nextArr`), binding arguments, replacing `.ret e` with `.bind dstId e .cont`, and copying any `[mut u8]` output array to a fresh caller array version.
     3. Advance `ctx.nextVar` and `ctx.nextArr` past all IDs used in the spliced flow.
4. Register `#print axioms` for `substArrId_holds`, `writePreservesForall_holds`, `substLoopUpdates_holds`, and `ArrAccepted.bounds_and_asserts_safe` in `aethel-lean/Audit.lean`.

### Agent 1 Verification Gate
```bash
cd /home/aleryberry/Projects/aethel-lang
python3 scripts/audit_proofs.py   # Note: ignore unrelated untracked ContainerTrace.lean if still present; 0 hits in Laws/
cd aethel-lean && lake build && lake exe aethel-check
lake env lean Audit.lean | python3 ../scripts/audit_proofs.py --axioms
```

---

## Agent 2 Plan: Compiler Bridge, Validated Native Lowering & Real-Algorithm Suite

**Owned files:** `aethel-lean/Aethel/Laws/PointMIR.lean`, `aethel-zig/src/verify/point_mir.zig`, `aethel-zig/src/main.zig`, `scripts/test_point_laws.py`, `docs/VERIFICATION_STATUS.md`.

### Task 2A: Complete `zigArrCode` Lowering in `PointMIR.lean`
In `aethel-lean/Aethel/Laws/PointMIR.lean`:
1. In `zigArrExpr`, add `.mulConst c e => return s!"(@as(u64, {c}) * {← zigArrExpr e})"`.
2. Pre-declare mutable scalar locals (`var local_{id}: u64 = 0;`) and array slots at the top of `fn run() u8` (collecting all bound/assigned scalar IDs and array IDs in `fn.flow`) so SSA reassignments inside loops and branches (`local_{id} = ...;`, `arr_{dst} = arr_{src};`) compile cleanly in Zig without redeclaration or scope-shadowing errors!
3. Add the missing `zigArrCode` cases:
   - `| .arrayCopy dst src next` -> copy elements `arr_{dst} = arr_{src};` and continue.
   - `| .whileLoop g _ _ body updates arrUpdates next` -> emit `while (<zigArrProp g>) { <body code> <parallel temp copies for updates and arrUpdates> }` followed by `next`.
   - `| .forRange idx lo hi _ body updates arrUpdates next` -> emit:
     ```zig
     local_<idx> = <lo>;
     const __hi_<idx> = <hi>;
     while (local_<idx> < __hi_<idx>) {
         <body code>
         <parallel temp copies for updates and arrUpdates>
         local_<idx> = local_<idx> + 1;
     }
     ```
     followed by `next`.

### Task 2B: Wire `aethel build` & `aethel run` for Collection Proof Programs in Zig
1. In `aethel-zig/src/verify/point_mir.zig`:
   - Add `error.CollectionProofSource` to `point_mir.Error` and return `error.CollectionProofSource` (instead of `error.UnsupportedProofSource`) when `isCollectionSource(entry.source)` is true (and broaden `isCollectionSource` if needed so multi-function files where a helper uses `[` / `swap(` / `perm(` / `forall ` are recognized).
2. In `lowerPointPackage` / `emitPointMIR` (`aethel-zig/src/main.zig`):
   - Mirror the existing `--emit-packed-mir` pattern: when `candidate_path == null` and `point_mir.encode` returns `error.CollectionProofSource`, invoke `aethel-check --emit-proof-mir <snapshot_path>` to obtain the canonical collection MIR, write `proof.mir`, and proceed to `aethel-check --lower-proof-mir <snapshot_path> <mir_path>`.
   - When `--validated-mir <file.mir>` **is** supplied (`candidate_path != null`), keep reading `<file.mir>` directly so tampered MIR files are still rejected by `--lower-proof-mir`!

### Task 2C: End-to-End Real-Algorithm & Bug-Refutation Test Suite
In `scripts/test_point_laws.py`, add **5 real algorithms**, each tested for:
- **(i) Positive `aethel verify`**,
- **(ii) Buggy mutation rejected by `aethel verify` with concrete `counterexample:` (or `unproved`)**, and
- **(iii) End-to-end native `aethel run`** via a `fn main() -> u8` driver that runs the verified algorithm on concrete arrays and returns `0` (plus a tampered `--validated-mir` rejection test):

1. **`clamp_all` (In-place array map + `forall` postcondition):**
   - Loops `for i in 0..arr.len`, clamps `arr[i] > limit` to `limit`, proves `always forall k in 0..arr.len => arr[k] <= limit`.
   - *Bug refutation:* Clamping to `limit + 1` or skipping an element fails with an array counterexample.
2. **`count_above` (Stateful scalar accumulator over slice):**
   - `let mut count: u32 = 0; for i in 0..arr.len invariant { always count <= i } { if arr[i] > threshold { count = count + 1; } }`, proves `always result <= arr.len`.
   - *Bug refutation:* `count = count + 2` fails invariant preservation with a counterexample.
3. **`two_pointer_scan` / `bounded_search` (`while` loop + `decreases` termination over slice):**
   - `while lo < hi invariant { always lo <= hi && hi <= arr.len } decreases hi - lo { ... }` searching/shrinking window from both ends with proved in-bounds reads and termination.
   - *Bug refutation:* Omitting `lo = lo + 1` / `hi = hi - 1` fails the `decreases` termination obligation; reading `arr[hi]` instead of `arr[hi - 1]` fails bounds with a counterexample.
4. **`bubble_pass` (In-place mutating `swap` loop + `perm(arr, old(arr))`):**
   - `for i in 0..(arr.len - 1) invariant { always perm(arr, old(arr)) } { if arr[i] > arr[i + 1] { swap(arr, i, i + 1); } }`, proves `always perm(arr, old(arr))`.
   - *Bug refutation:* Replacing `swap(arr, i, i + 1)` with `arr[i] = arr[i + 1]` fails `perm(arr, old(arr))`.
5. **Multi-function `law` composition + native `aethel run`:**
   - Verified helpers (`clamp_all`, `bubble_pass`, `find_index`) called from `fn main() -> u8` on `let mut data = [40, 10, 25];`, asserting post-call laws, building, and executing natively via `aethel run` (exit code `0`), plus verifying that calling a helper whose `when` precondition is violated fails at the call site.

### Task 2D: Update Documentation & Run All 5 Verification Suites
Update `docs/VERIFICATION_STATUS.md` accurately and run all 5 gates (all must exit 0):
```bash
cd /home/aleryberry/Projects/aethel-lang/aethel-lean && lake build && lake exe aethel-check
cd /home/aleryberry/Projects/aethel-lang/aethel-lean && lake env lean Audit.lean | python3 ../scripts/audit_proofs.py --axioms
cd /home/aleryberry/Projects/aethel-lang/aethel-zig && zig build && zig build test
cd /home/aleryberry/Projects/aethel-lang && python3 scripts/test_point_laws.py aethel-zig/zig-out/bin/aethel aethel-lean/.lake/build/bin/aethel-check
cd /home/aleryberry/Projects/aethel-lang && python3 scripts/verify_litmus_source.py && python3 scripts/test_source_verification.py aethel-lean/.lake/build/bin/aethel-check --validated-native aethel-zig/zig-out/bin/aethel
```

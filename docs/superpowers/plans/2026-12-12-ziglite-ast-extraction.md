# ZigLite AST Extraction Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task.

**Goal:** Extract the existing collection-flow Zig string emitter into a small typed AST and renderer without changing the generated UTF-8 bytes.

**Architecture:** Add `Aethel.PointPackage.ZigLite` with a minimal Zig expression/statement AST, `lowerArr` from `ArrFlow` to AST, and a deterministic renderer. Keep package admission, MIR validation, identifier collection for declarations, and outer Zig function wrappers in `PointMIR.lean`; its current `zigArrCode` call becomes `lowerArr` followed by rendering.

**Tech Stack:** Lean 4.35.0, existing `ArrFlow`, `#guard` characterization tests, Zig source strings.

**Spec:** `docs/superpowers/specs/2026-12-12-ziglite-ast-design.md`

## Global Constraints

- Modify only `aethel-lean/Aethel/Laws/PointMIR.lean` and `aethel-lean/Aethel/Laws/ZigLite.lean`.
- Preserve `--lower-proof-mir` output byte-for-byte, including whitespace, indentation, and final newlines.
- Keep MIR validation and source admission in `PointMIR.lean`; do not change `ArrFlow`, its meaning, or the generated Zig semantics.
- Do not add `sorry`, `admit`, project `axiom`, `native_decide`, `unsafe`, warning suppressions, or weakened theorem statements.
- Use the pinned Lean 4.35.0; require zero errors and warnings.
- Golden comparison proves output identity only, not semantic correctness; task 2.5 owns the separate correctness proof.
- Do not invoke opencode-swarm or its critic; do not commit.

## Review Focus

- **Expression coverage:** `select`, saturating subtraction, multiplication, min/max, casts, and unsupported expressions retain the same output/error behavior. Pin in expression goldens.
- **Flow coverage:** returns, labelled breaks, unreachable, branches, joins, `while`, and range loops retain exact formatting. Pin in control-flow goldens.
- **Mutation and loop updates:** array init/read/write/swap/copy and parallel scalar/array loop updates retain order and bytes. Pin in mutation and loop goldens.
- **Helper calls:** argument setup, local/array declarations, labelled return, and copy-back retain exact bytes. Pin in the call golden.
- **Unsupported forms:** an unsupported expression or control-flow form returns the same `Except.error`, rather than partial or silently changed output. Pin with an error guard.

---

### Task 1: Capture baseline Zig output

**Files:**
- Modify: `aethel-lean/Aethel/Laws/PointMIR.lean`

**Interfaces:**
- Consumes: the existing private `zigArrCode` and `ArrFlow`.
- Produces: fixed expected UTF-8 output strings for the characterization fixtures.

- [ ] **Step 1: Add characterization guards before refactoring**

Add named `#guard` fixtures for:

1. array initialization, read, write, swap, and copy;
2. nested branch/join plus `while` and range-loop scalar/array updates;
3. helper call setup, output copy-back, and labelled return;
4. an unsupported expression/control-flow case checking its exact `Except.error`.

For each successful fixture, compare `String.toUTF8` of the existing `zigArrCode` result against a literal byte baseline. Derive each literal by evaluating the existing implementation before moving it; never compute the expected value by calling the new renderer.

- [ ] **Step 2: Run the characterization build**

Run: `cd aethel-lean && lake build Aethel.Laws.PointMIR`

Expected: all new guards pass against the pre-refactor emitter with zero warnings.

### Task 2: Extract the typed AST and preserve output

**Files:**
- Create: `aethel-lean/Aethel/Laws/ZigLite.lean`
- Modify: `aethel-lean/Aethel/Laws/PointMIR.lean`

**Interfaces:**
- `ZigLite.lean` imports `Aethel.Laws.PointCollections` and defines the AST, conversion, and renderer in namespace `Aethel.PointPackage`.
- `lowerArr (capacity : Nat) (castU8 : Bool) (prefix : String) (returnLabel : Option String) (flow : ArrFlow) : Except String ZigBlock`
- `renderZigBlock (indent : String) (block : ZigBlock) : String`
- `PointMIR.lean` imports `ZigLite`, calls `lowerArr` and `renderZigBlock`, and retains admission, MIR matching, local/array ID collection, capacity calculation, declarations, and outer wrappers.

- [ ] **Step 1: Define the minimal Zig AST**

Define typed expression and statement constructors for every syntax form emitted by the current array lowerer: identifiers/literals, indexing, supported operators and built-ins, declarations, assignments, return/break/unreachable, blocks, conditionals, loops, and labelled call blocks. Do not store opaque generated source strings as AST nodes.

- [ ] **Step 2: Implement `lowerArr` from the existing cases**

Move the current `zigArrExpr`, `zigArrProp`, and `zigArrCode` behavior into AST construction. Preserve temporary names, operation order, array copy-back order, and all current error messages.

- [ ] **Step 3: Implement deterministic rendering**

Render the AST with the existing indentation and newline rules. Keep expected bytes from Task 1 as fixed literals and move the guards to `ZigLite.lean`.

- [ ] **Step 4: Switch `PointMIR.lean` to `lowerArr`**

Replace the `zigArrCode` call with `lowerArr` and `renderZigBlock`. Remove only the moved string-emitter helpers; retain collectors and wrapper generation.

- [ ] **Step 5: Run targeted builds and byte goldens**

Run: `cd aethel-lean && lake build Aethel.Laws.ZigLite Aethel.Laws.PointMIR`

Expected: all exact-byte goldens pass; the module builds with zero warnings.

### Task 3: Verify package behavior

**Files:** no additional source files.

- [ ] **Step 1: Run the checker regressions**

Run: `cd aethel-lean && lake exe aethel-check`

Expected: all existing regressions and 250+ Lean litmus fixtures pass.

- [ ] **Step 2: Run the full project gate**

Run: `cd <repo-root> && bash scripts/verify.sh`

Expected: exit code 0; Lean build, regressions, source audit, and theorem dependency audit all pass with zero warnings.

- [ ] **Step 3: Check the scoped diff**

Run: `git diff --check -- aethel-lean/Aethel/Laws/PointMIR.lean aethel-lean/Aethel/Laws/ZigLite.lean`

Expected: no whitespace errors; no files outside the two planned paths changed by this task.

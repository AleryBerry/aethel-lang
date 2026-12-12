# ZigLite AST extraction — design

## Intent

Extract the existing collection-flow Zig emitter from `PointMIR.lean` into a
small, typed ZigLite AST module, while preserving the exact generated Zig bytes.
This is a refactor of an existing lowerer, not a change to its accepted
programs or semantics.

## Approaches

- **Purpose-built AST and exact renderer (chosen):** translate the existing
  `ArrFlow` cases into a small syntax tree, then render the same whitespace,
  statement order, names, and final newlines. This gives the extracted boundary
  structure while honoring the byte-identical requirement.
- **Keep string concatenation:** lowest immediate effort, but does not provide
  the planned AST abstraction.
- **General Zig AST:** broader than the lowerer needs and risks changing
  formatting or behavior during this extraction.

## Module and interface

Add `aethel-lean/Aethel/Laws/ZigLite.lean`, in namespace
`Aethel.PointPackage`, importing `Aethel.Laws.PointCollections` for `ArrFlow`.
`PointMIR.lean` imports `ZigLite.lean`; `ZigLite.lean` must not import
`PointMIR.lean`.

The module defines a minimal typed expression/statement AST for the syntax
currently emitted by `zigArrCode`: identifiers and literals; array indexing;
the existing arithmetic, comparison, boolean, cast, `@min`, and `@max`
expressions; declarations and assignments; return, labelled break, and
unreachable statements; blocks, conditionals, loops, and labelled call blocks.
Array operations and call setup/copy-back are represented with those nodes,
not opaque source strings.

The public lowering boundary is:

```text
lowerArr
  (capacity : Nat)
  (castU8 : Bool)
  (prefix : String)
  (returnLabel : Option String)
  (flow : ArrFlow)
  : Except String ZigBlock
```

`renderZigBlock (indent : String) (block : ZigBlock) : String` serializes the
AST. `PointMIR.lean` keeps `maxArrInitLength`, local/array ID collection,
function declarations, MIR validation, capacity calculation, and the outer
`run`/`main` wrappers. It replaces the existing `zigArrCode` call with
`lowerArr` followed by `renderZigBlock`.

No `lakefile.toml` module list change is expected: the `Aethel` library uses
its default module discovery.

## Byte-identity requirement

Before moving the emitter, capture fixed expected UTF-8 output from the current
`zigArrCode`. Keep golden `#guard` fixtures in `ZigLite.lean` so the planned
file scope remains `PointMIR.lean` and `ZigLite.lean`. Compare raw UTF-8 bytes;
do not parse, normalize whitespace/newlines, or generate expected bytes by
calling the implementation under test.

Use fixtures that collectively cover initialization, read, write, swap, copy,
branch/join, `for` and `while` with parallel scalar/array updates, calls with
arguments and copy-back, labelled returns, `continue`, and `unreachable`.
Existing end-to-end build/run tests remain in place.

## Non-goals and limits

- Do not change `ArrFlow`, MIR format, source admission, bounds obligations,
  or Zig semantics.
- Do not claim that byte identity proves semantic correctness.
- Do not add `lowerArr_correct`; that is task 2.5 and requires a separate
  formal statement.
- Preserve the distinct assurance boundaries in `VERIFICATION_STATUS.md`:
  scalar-slot proof, byte-level refinement, machine safety, and compiler
  assurance.

## Verification

Run the new module's `#guard` goldens during `lake build`, then run:

```text
cd aethel-lean && lake build Aethel.Laws.ZigLite Aethel.Laws.PointMIR
cd aethel-lean && lake exe aethel-check
bash scripts/verify.sh
```

The golden tests establish output preservation only; semantic correctness
remains a separate obligation.

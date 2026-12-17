# Verification status

## Recent updates (audited in `Audit.lean` & `scripts/verify.sh`)

- **Newly gated Lean modules & theorems**: `Aethel.Native.FixedRuntimeArm` (`check_sound`), `Aethel.Native.CollectionTrace` (`admitted_collectionTrace`), `Aethel.Entities.Pool.Layout` (`metadata_valid`, `column_valid`, `zigOrder_perm`, `zigOrder_sorted`, `zigOrder_ordered`, `place_checkCache`, `place_bounds` for descending-alignment 64-byte-padded column order), `Aethel.Entities.PoolAllocation` (exact `requested_capacity` grant without `extraRows`), `Aethel.Entities.PoolRuntimeImage` (`Image.Valid`, `step_preserves_valid`, `trace_preserves_valid`), `Aethel.Entities.PoolByteCodecs` (`SlotWord` 64-bit little-endian codec round-trip/bounds), `Aethel.Entities.PoolByteRefinement` (`Backing.check_sound`, `Trace.preserves_representation`, `spawn_index_lt`, `despawn_len_pos`), `Aethel.Native.FixedKernel`, and `Aethel.Source.EntityMIR` (`PoolOp`, `PoolStep`, `PoolTrace`, `poolStep_preserves_valid`, `poolTrace_preserves_valid`, `checkStaticAdmit_iff_spec`, `checkStaticAdmit_sound_pool_valid`).
- **Additional component models**: `Aethel.Laws.ModularDescent` (`checkOne_sound`, `checkDomain_sound`) and `Aethel.Laws.TypedValues` (`validateFuel_sound`, typed projection and bounds theorems). `Aethel.StrictFloat.evalNat` now supplies the point-flow semantics for the `floatBin` operation.
- **Modularized `PointPermutation`**: Split into `WidthExamples`, `PermCore`, `CollParser`, `ExactBuilder`, `Admit`, and `Aethel.Tests.PointPermutationTests` (all gated by `scripts/verify.sh`).
- **Zig runtime cache/alignment upgrade**: `aethel-zig/src/runtime/pool.zig` now uses an 8-byte `packed struct(u64)` `Slot`, 64-byte-aligned `slots` and `dense_to_slot` arrays, and explicit 64-byte-aligned SoA column storage (verified by `aethel-zig/src/runtime/pool_layout_test.zig`), and `aethel-zig/src/codegen/collections.zig` lowers `.ids` and `.as_collection`.
- The point-law suite passed with `--extended`, including collection drivers, composition, negative checks, MIR and linked-entry tampering, and finite descent.

The sequential formal gate is closed for the Lean reference checker. For each admitted sequential reference program, Lean proves a finite, safe byte-machine run that agrees with the checked source semantics. The mixed record-return and packed continuation is also covered.

The production compiler submits versioned MIR to Lean before native lowering by default. This validation is an implemented compiler gate. The opt-in direct LLVM profile also checks the final executable for a narrow class of closed byte-record programs.

## What Lean checks

`Aethel.SequentialGate.sequential_source_execution` connects admission through `checkReferenceSource` to a finite byte-machine run. Every reachable point in that run preserves the modeled resource invariants and can continue to the specified result. The admitted paths include byte records, returned views, pure functions, measured byte recursion, collections, ownership transfer, and borrowed Rust calls. Rust calls require a supplied model satisfying the foreign contract.

`Aethel.SequentialGate.mixed_source_execution` covers the record-return and packed continuation as one trace. It includes the returned byte, packed initialization and operations, and cleanup. `MixedSource.Verified.packed_prefix` relates the packed image to the typed model during execution. `MixedSource.Verified.packedOperands_correct` connects reconstructed physical byte accesses to the checked kernel program.

These results apply to the admitted reference fragments. General source programs, arbitrary dynamic call graphs, unrestricted recursion, and general interprocedural borrow inference require further work. Scoped fork and scheduling models have separate theorems under their stated assumptions. They do not establish native OS-thread behavior.

## Models and their boundaries

The Lean library contains executable checkers and independent mathematical specifications for several layers.

- **Scalar slots.** Record and collection models establish read agreement, addressing properties, and preservation under modeled writes. Their stores and addresses are mathematical objects.
- **Byte representation.** Packed records, integer codecs, tagged values, and collection layouts have representation and frame results. Access checks cover bounds, alignment, permissions, and overlapping packed bytes under their model assumptions.
- **Machine safety.** The byte resource kernel checks ownership and views against an independent step relation. Accepted traces preserve live references, valid owners, and compatible views. Writes frame unrelated locations.
- **Language and laws.** Pure expressions, structured operations, selected loops, scoped views, returned origins, and ownership transfers have soundness or execution results for their respective fragments. Law checking includes symbolic and finite checks with explicit coverage limits. The standalone natural-number model in `Aethel.PointLaws` proves that accepted inline assertions and named law applications hold on the executed path and erase without changing the result. It checks application premises in the caller’s context. The scalar model proves that the symbolic interpretation of unsigned saturation, checked addition, and comparisons agrees with fixed-width evaluation for 8, 16, and 32 bits. Production source, imports, and MIR are outside this model.
- **Recursive logical values and typed declarations.** `Aethel.Laws.TypedValues` defines an independent `HasType` judgment for raw booleans, bounded integers, strict-float encodings, heterogeneous records, options, results, arrays, and slices. The fuel-bounded `validateFuel` checker is sound with respect to that judgment. Successful record, array, and slice projections are in bounds and preserve the declared field or element type. `Source.typedDeclarations` independently reads named record and function declarations into these logical types, including nested `Option`/`Result`, `Array(T)`, and `[T]`/`[mut T]` slice signatures; unknown or unsupported type forms are rejected. This declaration reader is a supported-syntax component, not production source elaboration, and does not establish memory representation or signature/body type checking.
- **Typed expression laws.** `Aethel.Laws.TypedExpression` retains executable body and law as independently parsed typed expressions. A reflected reference check proves that every expression variable names a declared parameter with the same type; `Expr.EnvironmentValid_of_usesOnlyParameters` lifts validated signature inputs to expression-valid environments. Every admitted function carries a kernel proof that its evaluators agree for signature-valid environments, and `AdmittedFunction.law_holds` combines that equality with the evaluator's totality theorem. Identical canonical expressions are admitted directly. Other well-typed pairs are exposed as `TypedLawGoal` obligations and can be consumed only with a proof term. The evaluator has a proved boolean double-negation law available to companion proofs. This small fragment does not yet verify arbitrary arithmetic or recursive source laws, and it establishes no memory representation or compiler assurance.
- **Typed-value byte codec.** `Aethel.Laws.TypedValuesABI` encodes booleans, bounded integers, heterogeneous records, options, and results as recursively concatenated bytes, with integer payloads in little-endian order and zero padding above non-byte-aligned widths. The named regressions cover 128-bit unsigned and 256-bit signed integer round trips, seven-bit padding rejection, and nested records/options. These are codec component checks: strict floats, arrays, slices, physical layout, a platform ABI, and machine-code correspondence are not covered.
- **Strict floating-point operations.** `Aethel.StrictFloat` specifies arithmetic over Lean's binary32/binary64 models using raw IEEE encodings, with one rounding per operation, canonical arithmetic NaNs, and no contraction between operations. Point-flow `floatBin` evaluates through this model, and its environment width invariant is preserved. Point-source admission recognizes same-width f32/f64 `+`, `-`, `*`, and `/` expressions in local bindings and returns, plus scalar comparisons used in branches; the comparison model distinguishes NaNs and treats signed zeros as numerically equal. Point MIR carries f32/f64 raw-bit operands with an explicit width; cast nodes also retain float-vs-integer width tags. ZigLite lowers all four arithmetic operations through strict-mode helpers that canonicalize NaNs and rejects float width conversions it does not implement. LLVM lowering emits unflagged `fadd`, `fsub`, `fmul`, or `fdiv` instructions and canonicalizes NaN result bits; it rejects float casts instead of treating them as integer truncations. `scripts/test_strict_float_llvm_runtime.py` builds `strict_float.aethel` through the validated direct LLVM path, admits its helper MIR with Lean, then emits LLVM from those admitted helper bodies with a test-only raw-bit entry flow. It compiles that IR with clang 17 and LLD 17 and checks f32/f64 arithmetic result bits, canonical NaN bits, unordered NaN equality and ordering, signed-zero arithmetic and equality, and negative-value ordering. The test-only entry flow is constructed after admission, so this is runtime differential evidence for the lowered helper bodies, not an admitted full-source executable or a proved source-to-machine correspondence. No theorem currently establishes floating-point byte representation, platform ABI behavior, or machine-code refinement.
- **Foreign calls.** The Rust bridge models slice permissions, call-scoped borrowing, and restoration under declared contracts. The Rust function body must satisfy its contract.

The source files under `aethel-lean/Aethel/` contain the definitions and theorem statements. `aethel-lean/Audit.lean` lists key declarations checked by the dependency audit. These component results have their own hypotheses and do not by themselves prove the production compiler correct.

### Compile-time proof statements

`examples/point_laws` exercises explicitly imported `apply`, inline `assert`, `if`/`else` control-flow joins, mutable scalar SSA reassignment, and `unreachable` branch refutation through `verify`, `build`, and `run`. Lean elaborates a single scalar function in the entry module, checks its proof sites, refutes `unreachable` branches via `LawAutoProver.refuteHyps` (or reports concrete counterexample witnesses via `PointLaws.findReachableWitness`), and compares a supplied proof MIR against its canonical artifact. The native route emits a candidate from the Zig AST and lowers the matched, erased operations through generated Zig. Both frontends independently inline earlier same-file scalar helpers with a single expression. The supported operations are saturating subtraction (`-|`), checked subtraction (`-`), saturating addition (`+|`), checked addition (`+`), `min`, `max`, and compound boolean branch guards (`!`, `&&`, `||`, comparisons), with same-width scalar parameters and local or literal arguments. The native entry is `fn main() -> u8`. Source verification also supports scalar parameters. The closed executable profile below checks its exit status against the linked instructions.

A byte-record program can also assert a direct comparison between two fields of its live record between literal writes. Zig emits the runtime record MIR and assertion positions. Lean rederives both from source, checks each assertion on the reached state, and submits the erased body to the existing validated record lowering. Named record laws can compare direct fields with one optional guard. Lean proves the declaration and checks the instantiated guard at each application. An entry file can selectively import a record and use a public law from that record’s defining module through a qualified name, alias, or selective law import. Lean checks the defining module as part of the type identity. Historical snapshots have model support and no source spelling yet.

The collection proof model checks symbolic index, slice, and capacity inequalities against established facts. For a represented byte collection, a checked write and later read agree with logical select/store under every valid AoS, SoA, and AoSoA layout. PointFlow can attach these obligations to a collection version. The source collection dispatch lemmas connect a proved bound to the evaluated index and the current storage or slice length. An affine disjointness certificate proves that a write through one slice preserves physical reads through the other. A finite half-open slice quantifier also has a soundness and layout correspondence theorem. Validated sequences of logical swaps preserve permutations, and two physical stores using the pre-swap values refine a logical column swap in any represented layout. Collection proof syntax and native bounds-check erasure are outside these results.

`aethel verify` discovers fixed collection laws in `LAWS.aethel` or accepts an explicit `--laws` file. It passes those source snapshots to Lean through `aethel-check --source-law`, which accepts `law order() { always sorted(field) }` and `law content() { always perm(field, old(field)) }` for closed fixed collection programs. These laws compare the initial and final live column bytes from the checked execution. Regression coverage includes an odd-length AoSoA tail as well as AoS and SoA.

### Domain checks and native point laws

`LawAutoProver` now has a sound compositional polynomial normalizer for natural
number addition, multiplication, and scalar multiplication. It expands into
canonical sorted monomials, proving associativity, commutativity,
distributivity, and constant identities through the existing `provePoint`
admission path. Operations outside this fragment remain opaque atoms and gain
no additional semantic laws. Scalar range preflight propagates product bounds
from established bounds on both factors, allowing guarded plain arithmetic to
be checked before the law proof. Preflight limits of 256 monomials, degree 64,
and recursion depth 512 reject expansion with an inconclusive result before
allocating the normal form. The degree cap bounds quadratic factor sorting;
the depth cap also applies when unsupported operations remain opaque. The
source regression in `examples/point_laws/distributive.aethel` applies a
guarded distributive law; `scripts/test_point_laws.py` also checks rejection
of a false source law. `polyNormalize_sound` and `polynomialEq_sound` are listed in
`Audit.lean`. These are scalar logical proofs and establish no byte-level or
machine-code refinement.

`DomainVerify.checkIntervalDomain_sound` covers every environment inside a
supplied box. Bisection covers both halves, and conjunction requires proof
of both operands. `mod_partition_sound` establishes quotient and remainder
coverage for a positive modulus. It does not automate the residue proofs.
The tests include bounds for Collatz arithmetic, a restricted square-root
midpoint and steps of integer logarithm and population count. These checks
establish arithmetic bounds, leaving full algorithm correctness separate.

For the recognized parity and affine loop, `Descent.recognizeFlow_evaluates`
connects the descent semantics to the elaborated body. Admission uses
`DomainVerify.partition_sound` to combine the bounded descent certificate,
returning execution and checked result width and postconditions for each
positive, in-range input satisfying the preconditions. `falsifyFlow_sound`
checks input preconditions and a finite overflow path that rules out a
bounded run. The 32-bit Collatz regression finds overflow at input 159487.
Search exhaustion is inconclusive. The positive 32-bit domain with 64-bit
working arithmetic uses the separate finite descent certificate.

`ModularDescent` adds a separate executable checker for arbitrary positive
moduli. A complete table maps each residue to an affine function of the
quotient. `PiecewiseTransition` specifies a transition declaratively by its
quotient, residue, and selected table row, without referring to the executable
`step` or checker. `step_satisfies_piecewise` proves table lookup refines that
specification for well-formed programs, and `checkOne_piecewise_sound` proves
the checker establishes a run in the declarative semantics. The checker
verifies every positive input through a finite bound; malformed tables are
rejected by certification. This is finite exhaustive verification rather
than a symbolic affine partition. Source Flow admits a narrower subset:
ordered residue branches whose individual rows assign `x / c` for literal
`c >= 2`.

Source admission recognizes unsigned loops under `while x != 0` with either
the repeated-division update `x := x / m` or a finite-depth ordered residue
dispatch. Each residue arm, including the final fallback row, must assign
`x / c` for a literal `c >= 2`; the divisors may differ by row. A recursive
shape witness retains every modular guard, quotient update, and merge
continuation. Strong induction on the current counter proves every input up
to the checked width reaches zero, and the body evaluator connects that proof
to `Flow.Evaluates`. `PointSource` regressions cover distinct divisors at one
modulus, a three-row ordered dispatch, rejection when any row uses divisor
one, and affine quotient rows `(a*x+b)/c`. The affine source path derives its
counter cap from the positive bounded input preconditions and checks the
coefficient decrease condition plus multiplication and addition intermediates
against the working width for every row. These are symbolic scalar-slot
results; byte-level refinement and machine safety remain separate.
The existing
parity/affine Flow recognizer no longer has a hard-coded 32-bit input-width
cap; its finite fuel and arithmetic-bound checks still determine whether a
certificate is found.

`Realizes.contract` and `Realizes.extend` require an executable result witness,
a derivation for the actual function body, the result width bound and every
postcondition for calls satisfying the preconditions. Extending an existing
environment requires a fresh function name and valid earlier summaries.
`optimizeByLaws_equiv` assumes the preconditions and existence of a returning
execution satisfying the postconditions. `Flow.preserves_widths` applies to
continuations under `WidthSafe` and a width-correct initial environment.

For a closed scalar `fn main() -> u8`, `PointX86.correspondence` links the
admitted source, canonical MIR, a returning `Flow.Evaluates` derivation and
the linked x86-64 Linux exit instructions. Bounded execution search rejects
unsupported operations and exhausted budgets. `PointELF.correspondence`
additionally requires successful ZigLite lowering. Its simulation conclusion
assumes `FlowSafe` and agreement of the initial scalar and function
environments. The machine exit conclusion holds for every accepted image
independently of these simulation hypotheses. This checks a specialized
entry point. It gives no general compiler correctness guarantee for generated
Zig, library exports, or arbitrary machine code.

For a closed record with assertion sites, `PointRecordELF.correspondence`
checks the exact proof artifact, regenerates the erased record and uses the
reference checker to connect its byte-machine execution to the linked exit
status. The theorem concerns the erased record. The separate assertion
checker validates the sites before erasure. Record proof packages require
an executable entry and cannot be exported with `--lib`.

For closed collection entries, `PointCollectionELF.correspondence` connects
the canonical proof MIR to an independent `ArrFlow.Evaluates` derivation
from a zero and empty initial state, a result below 256 and the linked exit
instructions. The executable returns the specialized byte. The checker
reconstructs the derivation with a finite search budget. This does not
establish native execution of dynamic collection operations or the memory
layout of a general collection library.

## Recursive typed expression source fragment

`TypedValues.HasType` is the independent recursive specification for arbitrary
integer widths, strict IEEE bit values, heterogeneous records, options,
results, arrays and slices. `validateFuel_sound` proves the executable
recursive input validator sound. `TypedExpression.Expr.eval` preserves typing
evidence for executed expressions, including named record-field projection
and option/result case expression nodes. The source parser currently admits
typed scalar literals and parameter reads, checked constant arbitrary-width
integer addition, boolean negation, `None`, `Some`, `Ok` and `Err`, named field
projection from a record parameter, and exhaustive `Option`/`Result` cases
with `_` payload patterns (payload bindings are unsupported). Case branches
can return `bool` or the same `Option`/`Result` type as the scrutinee. Record
and array literals are limited to closed field/element expressions; arrays
and slices otherwise pass through as typed parameters/results. Slice
literals, array indexing, record projection from constructed expressions,
float arithmetic, and general calls are also unsupported.

Source admission reads function signatures and one expression body with an
attached `always result == expression` clause. It canonicalizes declared
record fields by name, then parses the body and law independently at the
declared result type. Identical parsed expressions are admitted directly;
other well-typed pairs become `TypedLawGoal` obligations. Every expression
variable must name a declared parameter at the same type, and
`Expr.EnvironmentValid_of_usesOnlyParameters` connects that reflected check to
environments whose parameter bindings pass the recursive value validator.
`Aethel.Laws.TypedExpression.defaultEnvironment_valid` in
`TypedEnvironment.lean` constructs such an environment for each parameter
list with distinct names, using a recursively typed raw value for every `Ty`;
source declaration parsing enforces distinct names.
Thus these semantic goals are not vacuous because of contradictory parameter
declarations.
`AdmittedFunction.law_holds` then proves that the body returns and that the
law expression returns the same value for every such environment. This is a
typed logical evaluator result, not a proof about native execution.

For example, `fn same(x: bool) -> bool law { always result == x } { !!x }`
is rejected by automatic admission because its expressions differ. Running
`aethel emit-law-goals --typed same.aethel` emits a Lean theorem obligation;
the generated `typed_law_0` can be completed using
`Expr.eval_boolNot_involutive`. Pass that proof module to
`aethel verify --typed same.aethel --proofs SameProof.lean`. The driver
reconstructs goals from the current source, indexes evidence by the complete
source snapshot, checks the proof with Lean, and audits transitive theorem
dependencies for project axioms. The `.lean` proof file is user-supplied
trusted input; acceptance requires kernel checking against the reconstructed
goal and rejects project-axiom dependencies. Typed verification and goal
emission currently reject source packages with imported modules because this
driver checks only the entry module. Named CLI regressions cover successful
proof admission, a false law, stale evidence, and axiom rejection.

This remains a small expression fragment: it does not verify arbitrary
arithmetic, recursive source laws, or a general source semantics. Strict
floats support raw IEEE bit literals and moves in the typed value model, but
admission rejects `==` laws whose result type contains a float at any
recursive depth. Source `==` is numeric equality, which differs from raw IEEE
bit equality for NaNs and signed zero. These results establish recursive
logical typing and typed evaluator law admission only; they do not establish
byte-level refinement, machine safety, or general compiler assurance.

### Exact dynamic identity source bridge

`Aethel.NativeDynamicX86.TypedSource` consumes a real `.aethel` module through
`Source.typedDeclarations`. It admits only a single function with the guarded
`u32 identity(value)` signature and exact `always result == value` law; the
regression's external fixture and a mismatched `u64` fixture exercise both
paths. `identitySignature_admitted_exactly` connects the admitted function to
the exact typed identity expression, and `U32IdentitySource.run` proves its
execution returns the matching logical `TypedValues` value.
`U32IdentitySource.run_encodes` proves that this evaluated value's
`TypedValuesABI` encoding is exactly the four little-endian bytes of the
independent scalar specification. `Accepted.correspondence_with_typed_source`
combines that source-to-byte result with the checked ELF symbol's native
`(u32, *u32) -> u8` correspondence. This bridge is exact for the one guarded
identity signature and the enumerated Zig/Clang machine-code shapes. It does
not establish a general recursive-value codec refinement for other source
bodies or arbitrary dynamic functions.

## Entity pool verification

`Aethel.Entities.Pool` now uses an exact generational-handle-to-dense-row map
for reads, alongside sparse slot state and the forward/reverse dense arrays.
The concrete pool proves spawn-to-read and handle freshness; the spawn-to-read
proof is factored through a row-lookup lemma and passes the bounded Lean check.
The literal encoding bounds have separate proofs tying them to the declared
bit widths, which keeps width arithmetic out of the spawn proof's kernel path.
`Audit.lean` includes these theorems and the four abstract reference-store laws;
their reported dependencies are standard Lean axioms
(`propext` and `Quot.sound`). Entity component regressions cover packing,
spawn/read, empty-store foreign handles, capacity, stale handles after despawn,
generation-advancing slot reuse, and swap-pop compaction. These tests are component checks.

`PoolLaws` and `PoolSpawn` establish the row and issuance invariants for
empty stores and preserve them through spawn and despawn, including when
swap removal relocates the last dense row. The theorem
`Aethel.Entities.Pool.reachable_wellFormed` covers raw transitions.
The verified store packages a raw store with this invariant. Its four audited
laws establish read-after-spawn, freshness, preservation of other handles,
and permanent invalidation after removal, including subsequent slot reuse.
The audit also checks bounded packed-handle round trips.

`PoolRuntime` strengthens the invariants to relate sparse lookup to the
logical handle map, proves `brand_range` and `gen_bound`, and establishes
`packedResolve_eq` for packed 64-bit handle resolution.
`PoolRuntimeImage` defines a representable runtime `Image` with explicit
`freeHead`/`freeNext` chains and proves `step_preserves_valid` and
`trace_preserves_valid`. `PoolByteCodecs` provides little-endian codecs for
scalars, packed handles, and 64-bit `SlotWord`s with round-trip and bounds
proofs. `PoolByteRefinement` defines `Pool.Byte.Backing`, `Backing.check_sound`,
and `Trace.preserves_representation` over `Core.State` byte storage, while
`PoolAllocation` models exact `requested_capacity` allocation. These results
establish logical and byte-state refinement in Lean; machine-code
correspondence and compiled Zig execution remain separate.

## Entity source admission

The `aethel.entity.v1` path elaborates a restricted sequential pool program
in Lean and emits a typed operation tree with the package snapshot. It
supports the pool example and the follow benchmark, including bounded
literal ranges, lookup through optional identities and nested projections.
`EntityMIR` defines an independent `denote` semantics over `Runtime.Image`
and static no-runtime-error admission (`checkStaticAdmit`, `checkIntRanges`,
`checkVecBounds`, `checkSpawnCapacity`), with `checkStaticAdmit_iff_spec` and
`checkStaticAdmit_sound_pool_valid` proving that admitted programs never reach an
error/trap state and form valid `PoolTrace`s. The theorem `validate_iff`
establishes exact equality with the canonical encoding. Correctness of
source elaboration, native lowering and linked machine code remains separate.
Run `python3 scripts/test_entity_mir.py` after building the CLI and checker
to exercise default execution and rejection of altered operations and sources.

## Production validation

`aethel build` and `aethel run` validate by default. The compiler snapshots the entry source and the candidate MIR in a private build directory. Lean checks the candidate against that source. A validation failure or unsupported format stops the build.

The Zig emitters in `aethel-zig/src/verify/` produce candidate MIR and certificates. Native lowering consumes admitted artifacts for record, pure, collection, ownership, and Rust-call programs. For packed and mixed programs, Lean derives a physical byte plan from the admitted artifact. Standalone packed programs currently use Lean's typed packed frontend to emit the candidate.

Proof-bearing collection entry modules are routed through Lean for canonical proof MIR when the Zig scalar point-MIR emitter declines them. A caller-supplied `--validated-mir` remains an untrusted candidate and is compared against Lean's source-derived collection MIR before lowering. The ZigLite collection emitter handles array initialization, reads, writes, swaps, copies, and structured `for`/`while` flows. Closed native entries use the independently checked specialization described above. Scalar-state loops, array-backed loops with checked reads (including a read-only loop read covered by native build/run), array writes, scalar multiplication, helper-only collection fallback, and mutable-array copy-back each have native build/run regressions. A tampered collection MIR candidate is rejected before an executable is produced. A branch-write probe is rejected before proof MIR generation with “cannot write to immutable slice,” despite accepting the same write linearly. An immutable-array helper call fails its body bound obligation with `arr_0.len = 0`. The collection parser builds scalar and array loop update lists, parses `while`, retains function postconditions, and represents earlier-helper calls with explicit call nodes, call-site precondition checks, and mutable-array copy-back. The composed `find_index` regression checks the caller-side use of the helper's exact prefix postcondition, `always forall k in 0..result => arr[k] != target`, through `assert { always forall k in 0..found => data[k] != 10 }`.

`lowerArr_correct` proves a forward simulation to ZigLite for an accepted
lowering and successful collection run. It assumes initial state agreement,
`ArrLowerShape` and `ArrFlowLowerValid`. The fragment includes array mutations,
branches, and loops with stable range upper bounds and no body writes to cached
bounds. Helper calls are restricted to argument-free constant returns without
array outputs. Returns preserve the control value. Normal continuations also
preserve state agreement. This theorem concerns ZigLite semantics. Rendering
and compilation of general Zig code remain outside it.

The collection proof model now defines `ArrWidthCtx`, `fitsWidth`, and
`WellTypedArrState` separately from Nat-valued `ArrVal`. The invariant constrains
typed scalars and only in-bounds cells of typed arrays. Proved operation-level
lemmas cover array initialization, in-bounds reads, writes, swaps, and copies,
with explicit fit, width-compatibility, and bounds premises; the parser records
per-SSA scalar/array widths and copy edges in each parsed function. Its local
unsigned literal inference follows the first element's minimum width for the
supported range, rejects unknown/incompatible widths, and checks width growth
for supported arithmetic expressions. Parser regression guards cover literal
inference, reads/writes, calls, SSA copies, and arithmetic boundaries.

`ArrFlow.runAux_preserves_wellTyped` composes the logical width results
given acceptance, width contracts, a well-typed input satisfying the facts
and a successful run. `ArrAccepted.runAux_iff_evaluates` also needs
`GuardedExits` so measure exhaustion cannot masquerade as loop termination,
including inside helpers. Deriving these premises for every parsed program
remains open. These theorems alone establish neither physical memory safety
nor native correspondence.

Collection admission accepts kernel-checked semantic entailments for return
postconditions and generated obligations immediately before a return. The
built-in path still uses `proveArrPoint` and its soundness theorem. The
companion re-elaborates the checked source snapshot, emits each exact fact
context and conclusion, and admission matches both before using the evidence.
The source-only path continues to use the built-in prover. This does not
provide external evidence for loop invariants, ordinary bounds obligations,
or arbitrary `ArrProp` checks, and it does not strengthen the execution or
machine-code theorems above. `Aethel.Tests.CompanionReturnTests` checks a
universal return postcondition, rejection without companion evidence, and
rejection of mismatched evidence.

The current `bash scripts/verify.sh` run audited 247 Lean files and 1,558
declarations. Source verification passed 164 accepted and 150 rejected
fixtures. The dependency audit includes the abstract `StoreSpec` laws,
selected pool and entity counterexamples, the point-law proofs and linked
entry checks. The source litmus gate counts full programs separately below.
Zig 0.17.0 build and unit tests and the direct LLVM native suite also passed.

For a mixed program, the generated executable runs the producer and checks its handoff byte. It keeps the producer storage live while executing the derived packed byte accesses, then checks the final packed image before reporting the admitted result. Rust calls use the admitted call order, import names, and byte-slice arguments. Their implementations remain subject to foreign contracts.

Use `--validated-mir <file.mir>` to submit a saved candidate. Use `--unchecked` explicitly for development outside the reference scope. By default, validated builds use the zvm-managed Zig 0.17.0 self-hosted backend with `-fno-llvm -fno-lld`.

The validated native regression matched 335 accepted corpus programs and two mixed cases across resumed runs. Host contention required a 180-second harness timeout for the remaining cases. Compiler proof deadlines were unchanged. It also checked that altered source MIR and packed layouts fail before producing an executable. These tests exercise the bridge and do not establish a theorem about generated machine code.

## Trust boundary and open work

Lean 4.35.0 checks the proofs. The dependency audit permits the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, and reports their use. Project axioms, proof holes, and native-evaluation shortcuts for theorems are prohibited. The source scan supplements kernel checking.

Running the tools also relies on the Lean runtime and the host toolchain. Rust functions and other foreign implementations are assumed to honor their declared ABI and memory contracts. The models do not prove a real allocator, operating system, hardware concurrency, or target ABI implementation correct.

With `--backend llvm`, Lean checks the linked static x86-64 Linux ELF against the admitted source. Small straight-line programs can keep the exit-only proof when LLVM removes their private record. The retained profile checks the order of reads and writes to record bytes, the values written, and the final exit byte. The checker follows actual branch targets and loop back edges with a finite instruction budget. It rejects unsupported instructions, unsafe access, and runs that exhaust the budget. The emitter covers byte-record scopes, comparisons, ranges, and measured countdowns using a fixed set of x86 instructions in LLVM module assembly.

For Rust calls, provide a standalone Rust source with `--rust` and an access contract with `--rust-model`. Each supported call lends one exclusive byte through a pointer and a length of one. Lean compares the native call, its byte effects, and its return against the source call and model. The checked leaf can store an immediate byte through that pointer and return. The checker follows the actual linked call target.

The proofs assume the specified ELF loading behavior, an aligned entry stack with 136 writable private bytes below its stack pointer, and the Linux exit syscall. Record and scratch storage fit within 128 byte slots. The dependency audit includes `RetainedRecord.correspondence` and `RetainedForeign.correspondence`. Other packed layouts, mixed layouts, other Rust ABI shapes, and general Zig-generated executables still need machine-code correspondence.

The direct LLVM x86-64 Linux profile also admits one packed update.
The two unsigned four-bit fields start at 3 and 10. The executable initializes
slot zero at entry RSP minus one, reads 0xA3, writes 0xA6 and reads it back.
It returns the unchanged upper field, 10. `RetainedPacked.correspondence`
connects the matched source and MIR, kernel byte accesses, and linked ELF
execution. `PackedPair.update_fields` proves that masking and setting the low
nibble to six preserves the upper nibble for every byte. The executable
checker restricts the layout, values and operation sequence to this example.
The native tests reject a changed store or missing load even when the binary
still exits with 10.

## Dynamic x86-64 Linux libraries

`Aethel.NativeDynamicX86` admits exported ELF64 little-endian AMD64 `ET_DYN`
symbols for a `u32` identity operation with C ABI `(u32, *u32) -> u8`.
`Accepted.correspondence` checks the complete symbol bytes and proves the
machine-step relation and separate scalar specification agree for every
`u32` value and every valid aligned four-byte output buffer. It accepts the
observed Zig 0.17.0 ReleaseFast and Clang 17 leaf sequences. The implementation
requires a dynamic symbol table, a file-backed executable load segment, and
4 KiB load-segment alignment/congruence.

`Aethel.NativeDynamicX86.Slice` checks a one-byte slice write with C ABI
`(u8*, usize, u8) -> u8`. Its independent machine-step proof covers both
length-zero return-without-write and positive-length write/status-zero paths,
for the observed Zig and Clang code shapes. These are native function-byte
correspondence results under loader and call assumptions: Linux has mapped
the PT_LOAD segments with one valid load bias, resolved the requested symbol
to exactly the dynamic-symbol value checked by Lean, and made the mapped bytes
there agree with the checked file-backed bytes. Linux also initialized the
SysV integer argument registers and provided the call stack.
The caller supplies the valid pointer and memory extent. The profiles contain
no calls or address-dependent relocations. They do not prove the dynamic
loader, foreign code outside these exact byte sequences, arbitrary ELF
relocations, or general compiler correctness.

Reproduce the library generation, direct calls, Lean admissions, runtime
argument proofs, and first-instruction tampering rejections with:

```sh
python3 scripts/test_dynamic_native.py
```

This focused native coverage is separate from the full-language source litmus
count and does not establish arbitrary dynamic call-graph safety.

## Full-language source litmus gate

The source regression gate passes with 322 standalone scenarios in 12 domains
(575 complete programs). The reviewed grouping in `tests/litmus-source/scenarios.json`
counts related parameter variations once and runs every variation. New entries
need a distinct semantic purpose and an explicit expectation. The audit checks
unique membership, complete coverage, both verdicts in each domain and a
minimum of 250 standalone scenarios. Semantic grouping requires human review.
The 250 Lean component fixtures contribute no credit.

Seven foreign-call and 22 scoped-parallel scenarios run separately from the
threshold. Across all 623 files, Lean checked 335 results and 288 rejections.
The Zig frontend matched the source-only expectations. One valid signature
has an invalid external write model that only Lean receives. This gate
measures regression coverage within the supported language fragments.

## Scoped record invariants

The Lean reference package checker supports equality invariants on direct `u8` fields adopted by a record's defining module. Importing clients inherit those obligations. `RecordInvariant.checkProgram_sound` connects successful checks to preservation at observed states for its supported fragment. Concurrent and foreign mutations need additional evidence.

The Zig verifier reports proof verdicts and unresolved obligations. Finite checks require a complete typed domain, and symbolic checks require a supported translation.

The trait-resolution model proves that successful lookup produces a derivation from registered rules, local evidence, and declared superclass edges. It checks kinds for named type constructors, including unapplied constructors such as `Option`, and supports scoped alternatives and structurally decreasing prerequisites. The kinded resolver rejects conflicting default heads anywhere in its supplied rule set, even when their prerequisites are unavailable. A bounded unification check treats exhaustion as a conflict. A projection identifies the root dictionary and target superclass. Repeated paths from the same root have one identity in this model, and competing roots at the inherited priority are rejected. The model also specifies equality, ordering, and hash laws and proves the comparison helpers' tie behavior. The versioned JSON selection checker independently resolves supplied typed call obligations and rejects missing, extra, or mismatched selections. Its soundness theorem connects accepted selections to the resolution judgment. The standalone `--emit-trait-comparison` and `--check-trait-comparison` commands derive obligations and operations from a two-parameter generic function with one `Eq` or `Ord` constraint and a comparison body. The latter rejects a changed operator, operand order, or dictionary selection. `aethel verify --trait-comparison <file.aethel>` emits a candidate from the Zig AST and submits it with a private source snapshot to Lean. This opt-in path validates selection and operator identity. The Zig compiler also lowers runtime comparisons on type variables through their `Eq` or `Ord` dictionaries in `--unchecked` builds. Native regressions cover a reversed order, a named equality instance, and the standard scalar ordering instances for `bool`, `i8`, `i32`, `u8`, `u32`, and `u64`. The standard `Option` and `Result` instances resolve their payload constraints, with `None < Some` and `Err < Ok`. Lean proves laws for integer-key comparisons and for the ordered sum of two lawful comparisons. The same scalar types, plus `Option` and `Result` with hashable payloads, have standard `Hash` dictionaries. Lean proves hash congruence for integer keys, deterministic mixing, and sums of lawful payload hashes. These proofs are independent of the native instance bodies. Map and Set specialize their probing and rehashing on a concrete linked default from `std/cmp.Hash` and retain the existing fallback key operations when no such default is available. The dictionary is a compile-time type selection with no additional container fields. The default selector composes standard `Option` and `Result` dictionaries from their payload defaults. Use `Map(K, V, instance_name)` or `Set(K, instance_name)` to name a scoped dictionary for a fully applied key type. The compiler specializes user-defined generic instances at that type and solves their prerequisites using the linked defaults. The name is part of the type and a constructor's explicit `using` selection must agree with it. User-defined generic defaults require an explicit instance name in the container type. The standalone Lean executable `aethel-container-check` admits versioned logical Map/Set traces with proved integer-key equality and hashing. It checks insert, lookup, and remove observations, including hash collisions, against the independent flat-map semantics. The standalone checker also accepts `--source program.aethel trace.jsonl` for a single `Map(u8, u8)` or `Set(u8)` with literal operations and the standard byte dictionary. `aethel verify --container-storage <file.aethel>` preflights a private source snapshot in Lean before compiling from that same source and the embedded standard modules. It then runs the instrumented binary and submits its observations and snapshots to Lean. The command accepts up to 1,024 operations. `aethel emit-zig --container-trace` remains available for manual capture. Lean checks the source-derived operations, contents, control-byte fingerprints, probe reachability, and occupancy bounds at each snapshot. It proves that the admitted entries are a permutation of the logical state and that each occupied slot's probe path contains no empty slot before the destination. The checker trusts the capture and does not establish safety between observations or correspondence for arbitrary native binaries. Ordinary builds omit the instrumentation. General source elaboration, method body and law admission, and validated native lowering remain pending.

## Reproduce verification

From the repository root, run:

```sh
bash scripts/verify.sh
```

This builds Lean, runs regressions, and audits theorem dependencies. Select Zig 0.17.0 through the existing zvm installation without changing global defaults. To exercise the production validation gate and native corpus, run:

```sh
python3 scripts/test_source_verification.py aethel-lean/.lake/build/bin/aethel-check --validated-native aethel-zig/zig-out/bin/aethel
```

The Lean script includes the source litmus gate. Run `python3 scripts/verify_litmus_source.py --compiler aethel-zig/zig-out/bin/aethel` to compare frontend verdicts. Use `--domain stale-facts` to select one domain. The checker also accepts versioned MIR and exposes its other commands through `--help`. See [the engineering plan](ENGINEERING_PLAN.md) for the broader implementation sequence.

Run the point-law suite with the extended proof deadline for each compiler
`verify`, `build`, and `run` invocation. The default 30-second deadline can
expire during `clamp_all` verification.

```sh
python3 scripts/test_point_laws.py --extended aethel-zig/zig-out/bin/aethel aethel-lean/.lake/build/bin/aethel-check
```

Test the direct LLVM profile with Clang 17.0.0 and LLD 17.0.0 on `PATH`.

```sh
python3 scripts/test_llvm_native.py aethel-zig/zig-out/bin/aethel aethel-lean/.lake/build/bin/aethel-check
```

## Scalar companion proofs

The scalar companion driver re-elaborates the package and checks the full source
snapshot in the generated theorem type. It audits the elaborated terms and any
executable result witnesses with Lean's transitive axiom collector. The local
checker accepts proofs of the exact fact context and conclusion at assertions,
arithmetic obligations, calls, returns, and loop entry, back edges and decreases.
`proveWith_sound` connects this check to semantic entailment. Structural and
typing checks still run. The ordinary no-proof path supplies empty evidence.

For a nonrecursive contracted function containing an unmeasured loop outside
the finite descent path, `Realizes.contract` establishes a finite
`Flow.Evaluates` return, width and postconditions. `Realizes.extend` carries
that return into the checked environment used by callers. The witness must
work for every base function environment under the source preconditions.
This is stronger than assuming just the preceding callees' contracts. Entry
functions with unmeasured loops and recursive functions with unmeasured loops
remain unsupported. Local goals use symbolic contexts that may be stronger
proof obligations than the reachable executions alone.

The CLI regression in `scripts/test_point_laws.py` checks a nonlinear decrease,
an unmeasured countdown proved by induction, stale bodies and contracts,
disallowed dependencies and Zig library emission. These tests are component
regressions. They do not prove collection companion admission, scalar-to-Zig
correspondence, byte refinement, or linked machine safety.

## Pointwise Law Verification & Counterexample Refutation (Milestones 1–5)

- **Universal Counterexample Refutation (`PointLaws.findReachableWitness_sound`, `PointFlow.formatCounterexample`, `PointCollections.findArrCounterexample`)**: Unproved function postconditions, proof obligations (overflow/underflow, array bounds), preconditions, and reachable `unreachable` branches report concrete input counterexamples (and `result` values) when a witness is found.
- **Checked `while` and `for` Loops (`PointLaws.lean`, `PointFlow.lean`, `PointSource.lean`, `PointMIR.lean`, `point_mir.zig`)**:
  - `while` loops with `invariant { ... }` and `decreases` termination measures; `for idx in lo..hi` loops with `invariant { ... }`.
  - Parallel-update back-edge semantics (`updatesSubst`, `applyUpdates`) proved sound in `Flow.erase_runAuxWith`, `AcceptedBlock.traceSafe_and_cont_with`, `AcceptedBlock.unreachable_never_reached_with`, `AcceptedBlock.ret_holds_with`, and `AcceptedBlock.ret_holds_rec` (audited in `aethel-lean/Audit.lean`).
- **Symbolic Arrays, Slices, McCarthy Select/Store, Quantifiers & Permutations (`PointCollections.lean`, `PointPermutation.lean`)**:
  - Symbolic `ArrVal` / `ArrTerm` / `ArrExpr` / `ArrProp` model with McCarthy read-over-write simplification (`simplifyArrProp_holds`), congruence-preserving scalar abstraction (`proveArrScalar_sound`), bounded range quantifier instantiation & extension (`instantiateForalls_sound`, `proveForallRange_sound`), and permutation closure (`provePerm_sound`, `ArrVal.swap_perm`).
  - Proof-carrying `ArrFlow` / `ArrAccepted` enforces mandatory `idx < arr.len` bounds on every read, write, and `swap`, frames disjoint writes/swaps (`disjointWriteFacts_holds`, `disjointSwapFacts_holds`), and refines to physical byte collections (`arrBounds_refines_byteCollection`, `ArrAccepted.bounds_and_asserts_safe`).
  - `admitCollectionProofSource` and unified `PointMIR.lean` entrypoints verify slice/array programs, `forall k in lo..hi => ...`, `swap(arr, i, j)`, and `perm(arr, old(arr))`.

Collection source admission now accepts evidence for loop companions as well as
return postconditions. Its goal collector enumerates `while` invariant entry,
back-edge preservation and measure decrease obligations, and `for` range,
invariant entry and back-edge preservation obligations. The evidence checker
requires each fact to follow from the corresponding symbolic context; after a
loop it checks following statements and return clauses under the derived exit
facts (`¬guard` for `while`, `idx = hi` for `for`) and preserved invariants.
Named source regressions exercise both loop forms, and the while regression
passes supplied evidence through `admitCollectionProofSourceWithEvidence`.
These are collection symbolic-slot admission results. The existing separate
byte-collection refinement and safety theorems remain; loop companion evidence
does not establish native collection lowering or machine safety.

## Deterministic Q32.32 scalar

Import `Aethel.Math.Fix64` in Lean. The copyable `Aethel.Fix64` value
represents a signed 64-bit integer divided by 2^32. All bit patterns are
valid. The wire representation is eight little-endian bytes. The arithmetic
contract is `aethel-fix64-v1`. Conversion from SG raw values requires rescaling.

`Fix64.fromRaw` and `toRaw` use Int64. Checked constructors `fromInt`,
`fromRatio` and `parse` return the same explicit error type as `add`,
`sub`, `mul`, `div`, `neg`, `abs` and `sqrt`. Each operation rounds once
to nearest with even ties before range checking. The alternatives
`addSat`, `subSat` and `mulSat` clamp the rounded result. Integer output
uses `floor`, `ceil`, `trunc` or `round`. Decimal input accepts an optional
sign, digits and an optional point followed by digits. Output is exact.

Lean checks scalar packing, overflow, nearest-even arithmetic, saturation,
nearest square root, negative square-root rejection and inverse byte codecs.
Decimal round trips have example coverage. These component tests do not
count as full-language programs. The byte codec alone establishes no
machine memory safety. The closed source profile below has separate evidence.

### Closed fix64 programs and the direct LLVM backend

See [the motion example](../examples/fixed_motion/README.md). The Lean
frontend parses immutable bindings, exact decimal ratios, scalar operations,
dot products and lengths. It rejects arithmetic errors before emission.
`FixedProgram.evaluate_sound` proves successful evaluation has a derivation
in the independent arithmetic and byte observation semantics of the parsed
program. `nearest_unique` and `root_unique` prove uniqueness of the specified
rounding results. Tokenization and decimal digit decoding define the input
boundary. There is no separate proof against a textual grammar.

The v16 constant record contains the original source, contract version and
observed byte. Admission regenerates the canonical artifact from the private
source snapshot. Both backends fold the program before lowering.
`FixedProgram.Accepted.correspondence` connects the parsed program to
execution of the actual linked exit instructions under the existing
x86-64 Linux ELF model. `Accepted.same_status` proves two accepted images
of the same source agree on the result. This proof applies only to the
direct LLVM path. Zig-generated binaries have regression coverage.

`FixedMotion.step_correct` proves the checked two-axis semi-implicit Euler
update satisfies the rounded displacement equations. `rollback_replay`
proves a successful checkpoint can resume the same ordered inputs.
The motion library operates in Lean. Source programs can spell out the
same arithmetic, and the fixture checks each output byte of both position
coordinates and the signed vertical velocity. Dynamic state, loops, general
records containing fix64, native runtime arithmetic and ARM machine-code
correspondence remain open.

Run `python3 research/fix64/conformance.py --lean` for the separate
differential test. The C research probe needs 128-bit integer support.
Native vectors and the fixed-order replay test exercise particular builds.
They do not prove compiler correctness or general simulation determinism.

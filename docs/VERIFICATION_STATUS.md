# Verification status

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
- **Foreign calls.** The Rust bridge models slice permissions, call-scoped borrowing, and restoration under declared contracts. The Rust function body must satisfy its contract.

The source files under `aethel-lean/Aethel/` contain the definitions and theorem statements. `aethel-lean/Audit.lean` lists key declarations checked by the dependency audit. These component results have their own hypotheses and do not by themselves prove the production compiler correct.

### Compile-time proof statements

`examples/point_laws` exercises explicitly imported `apply` and inline `assert` through `verify`, `build`, and `run`. Lean elaborates a single straight-line scalar function in the entry module, checks its proof sites, and compares a supplied proof MIR against its canonical artifact. The native route emits a candidate from the Zig AST and lowers the matched, erased operations through generated Zig. Both frontends independently inline earlier same-file scalar helpers with a single expression. The supported operations are saturating subtraction and checked addition, with same-width scalar parameters and local or literal arguments. The native entry is `fn main() -> u8`. Source verification also supports scalar parameters. The supported profile is straight-line scalar code with restricted helper calls. Machine-code correspondence for this format remains separate work.

A byte-record program can also assert a direct comparison between two fields of its live record between literal writes. Zig emits the runtime record MIR and assertion positions. Lean rederives both from source, checks each assertion on the reached state, and submits the erased body to the existing validated record lowering. Named record laws can compare direct fields with one optional guard. Lean proves the declaration and checks the instantiated guard at each application. An entry file can selectively import a record and use a public law from that record’s defining module through a qualified name, alias, or selective law import. Lean checks the defining module as part of the type identity. Historical snapshots have model support and no source spelling yet.

## Production validation

`aethel build` and `aethel run` validate by default. The compiler snapshots the entry source and the candidate MIR in a private build directory. Lean checks the candidate against that source. A validation failure or unsupported format stops the build.

The Zig emitters in `aethel-zig/src/verify/` produce candidate MIR and certificates. Native lowering consumes admitted artifacts for record, pure, collection, ownership, and Rust-call programs. For packed and mixed programs, Lean derives a physical byte plan from the admitted artifact. Standalone packed programs currently use Lean's typed packed frontend to emit the candidate.

For a mixed program, the generated executable runs the producer and checks its handoff byte. It keeps the producer storage live while executing the derived packed byte accesses, then checks the final packed image before reporting the admitted result. Rust calls use the admitted call order, import names, and byte-slice arguments. Their implementations remain subject to foreign contracts.

Use `--validated-mir <file.mir>` to submit a saved candidate. Use `--unchecked` explicitly for development outside the reference scope. By default, validated builds use the zvm-managed Zig 0.17.0 self-hosted backend with `-fno-llvm -fno-lld`.

The validated native regression matched 334 accepted corpus programs and two mixed cases. It also checked that altered source MIR and packed layouts fail before producing an executable. These tests exercise the bridge and do not establish a theorem about generated machine code.

## Trust boundary and open work

Lean 4.35.0 checks the proofs. The dependency audit permits the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, and reports their use. Project axioms, proof holes, and native-evaluation shortcuts for theorems are prohibited. The source scan supplements kernel checking.

Running the tools also relies on the Lean runtime and the host toolchain. Rust functions and other foreign implementations are assumed to honor their declared ABI and memory contracts. The models do not prove a real allocator, operating system, hardware concurrency, or target ABI implementation correct.

With `--backend llvm`, Lean checks the linked static x86-64 Linux ELF against the admitted source. Small straight-line programs can keep the exit-only proof when LLVM removes their private record. The retained profile checks the order of reads and writes to record bytes, the values written, and the final exit byte. The checker follows actual branch targets and loop back edges with a finite instruction budget. It rejects unsupported instructions, unsafe access, and runs that exhaust the budget. The emitter covers byte-record scopes, comparisons, ranges, and measured countdowns using a fixed set of x86 instructions in LLVM module assembly.

For Rust calls, provide a standalone Rust source with `--rust` and an access contract with `--rust-model`. Each supported call lends one exclusive byte through a pointer and a length of one. Lean compares the native call, its byte effects, and its return against the source call and model. The checked leaf can store an immediate byte through that pointer and return. The checker follows the actual linked call target.

The proofs assume the specified ELF loading behavior, an aligned entry stack with 136 writable private bytes below its stack pointer, and the Linux exit syscall. Record and scratch storage fit within 128 byte slots. The dependency audit includes `RetainedRecord.correspondence` and `RetainedForeign.correspondence`. Packed and mixed layouts, other Rust ABI shapes, and general Zig-generated executables still need machine-code correspondence.

The 250 Lean litmus fixtures include component and predicate checks. Full-language source litmus programs are tracked separately. Component tests do not count toward the planned 250-plus full-language programs.

## Scoped record invariants

The Lean reference package checker supports equality invariants on direct `u8` fields adopted by a record's defining module. Importing clients inherit those obligations. `RecordInvariant.checkProgram_sound` connects successful checks to preservation at observed states for its supported fragment. Concurrent and foreign mutations need additional evidence.

The Zig verifier reports proof verdicts and unresolved obligations. Finite checks require a complete typed domain, and symbolic checks require a supported translation.

## Reproduce verification

From the repository root, run:

```sh
bash scripts/verify.sh
```

This builds Lean, runs regressions, and audits theorem dependencies. Select Zig 0.17.0 through the existing zvm installation without changing global defaults. To exercise the production validation gate and native corpus, run:

```sh
python3 scripts/test_source_verification.py aethel-lean/.lake/build/bin/aethel-check --validated-native aethel-zig/zig-out/bin/aethel
```

Run `python3 scripts/verify_litmus_source.py` for the source litmus suite. The checker also accepts versioned MIR and exposes its other commands through `--help`. See [the engineering plan](ENGINEERING_PLAN.md) for the broader implementation sequence.

Test the direct LLVM profile with Clang 17.0.0 and LLD 17.0.0 on `PATH`.

```sh
python3 scripts/test_llvm_native.py aethel-zig/zig-out/bin/aethel aethel-lean/.lake/build/bin/aethel-check
```

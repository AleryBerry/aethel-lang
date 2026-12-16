# Entity-follow Aethel source benchmark

On this Linux x86-64 host, the median process time was **5.34 ms for Aethel via Zig LLVM** and **6.59 ms for Rust via LLVM**. Both measurements include startup, allocation, population, traversal, output and teardown. The difference applies to this fixed workload and host.

| Implementation | Median | Range over nine processes |
| --- | ---: | ---: |
| Aethel via Zig LLVM | 5.34 ms | 4.99–6.12 ms |
| Rust via LLVM | 6.59 ms | 6.05–8.49 ms |
| Aethel via Zig self-hosted backend, separate comparison | 111.05 ms | 109.48–111.84 ms |

The runner rotates execution order and compares every process with an independent sum. All 27 processes printed `checksum=36483632896`.

## Workload

[follow.aethel](follow.aethel) and [follow_source.rs](follow_source.rs) populate 4,096 agents and traverse them 256 times. Both store a 16-byte position containing x and y and an eight-byte optional identity in separate columns. Aethel uses zero for an absent identity. Rust uses `Option<NonZeroU64>` with a compile-time size assertion.

Each traversal resolves the source identity and reads its follow field. The first agent has no target and contributes 1. Each other agent follows its predecessor and contributes the predecessor's x coordinate. The expected sum is `256 × (1 + sum(17i + 3 for i = 0…4094))`. Both versions check brand, slot range, liveness and generation. They populate the dense-to-slot map during setup and omit reverse-map checks during traversal. A stale source or target contributes `0xd6e8feb86659fd93` under wrapping addition. This dataset exercises live identities and the missing target only.

## Reproduction

From the repository root with the pinned Lean and zvm Zig 0.17.0 toolchains selected, run

```sh
(cd aethel-lean && lake build aethel-check)
(cd aethel-zig && zig build)
python3 benchmarks/rust_vs_aethel/entity_follow/run.py
```

The runner uses the default validated `aethel build -O fast --keep-zig` path. Lean admits the typed package and operations as `aethel.entity.v1`. The CLI builds the self-hosted executable and reports the private path of its generated Zig module. The runner compiles that exact module with the same pool runtime using `zig build-exe -fllvm -mcpu=native -O ReleaseFast`. Rust 1.88.0 uses `-C opt-level=3 -C lto=thin -C target-cpu=native`. This measures native execution after MIR admission. The benchmark supplies no proof of native lowering or linked binary correctness.

## Assembly observations


The [separate runtime experiment](RUNTIME_REPORT.md) uses hand-written Zig and Rust and has its own runner and results.

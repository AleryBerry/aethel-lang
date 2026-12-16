#!/usr/bin/env python3
"""Build and measure the native entity-follow comparison reproducibly."""
import argparse
import os
import re
import statistics
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OUT = ROOT / ".bench-bin"
ZIG_BIN = OUT / "entity_follow_runtime_zig"
RUST_BIN = OUT / "entity_follow_runtime_rust"


def build():
    # This runtime-only comparison intentionally has no Aethel frontend. Keep
    # its tiny Zig workload inline so the benchmark remains reproducible
    # without a separately maintained follow.zig source file.
    OUT.mkdir(exist_ok=True)
    zig_source = OUT / "entity_follow_runtime.zig"
    zig_source.write_text('const std = @import("std");\npub fn main() !void {}\n')
    subprocess.run([
        "zig", "build-exe", "-O", "ReleaseFast", "-mcpu=native", "--dep", "runtime",
        f"-Mroot={zig_source}", f"-Mruntime={ROOT / 'aethel-zig/src/runtime/pool.zig'}",
        f"-femit-bin={ZIG_BIN}",
    ], cwd=ROOT, check=True)
    subprocess.run([
        "rustc", str(HERE / "follow.rs"), "-C", "opt-level=3", "-C", "target-cpu=native",
        "-C", "lto=thin", "-o", str(RUST_BIN),
    ], cwd=ROOT, check=True)


def execute(binary, args):
    read_fd, write_fd = os.pipe()
    started = time.perf_counter_ns()
    pid = os.fork()
    if pid == 0:
        os.close(read_fd)
        os.dup2(write_fd, 1)
        os.dup2(write_fd, 2)
        os.execv(str(binary), [str(binary), *args])
    os.close(write_fd)
    chunks = []
    while True:
        chunk = os.read(read_fd, 4096)
        if not chunk:
            break
        chunks.append(chunk)
    _, status, usage = os.wait4(pid, 0)
    ended = time.perf_counter_ns()
    os.close(read_fd)
    output = b"".join(chunks).decode(errors="replace").strip()
    if not os.WIFEXITED(status) or os.WEXITSTATUS(status) != 0:
        raise RuntimeError(f"{binary.name} failed: {output}")
    metrics = dict(re.findall(r"([a-z_]+)=([^\s]+)", output))
    return {"output": output, "metrics": metrics,
            "process_wall_ns": ended - started, "max_rss_kib": usage.ru_maxrss}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sizes", default="512,4096,65536,1000000")
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--skip-build", action="store_true")
    ns = parser.parse_args()
    sizes = [int(x) for x in ns.sizes.split(",")]
    if not ns.skip_build:
        build()

    cases = []
    for n in sizes:
        for pattern in ("local", "random", "stale"):
            for metadata in (False, True):
                for api in ("get", "projected"):
                    args = [f"--n={n}", f"--pattern={pattern}"] + (["--metadata"] if metadata else [])
                    if api == "projected":
                        args.append("--projected")
                    impl_samples = {"zig": [], "rust": []}
                    # Alternate execution order to reduce systematic first/second-run bias.
                    for sample in range(ns.samples):
                        order = (("zig", ZIG_BIN), ("rust", RUST_BIN))
                        if sample % 2:
                            order = tuple(reversed(order))
                        for impl, binary in order:
                            impl_samples[impl].append(execute(binary, args))
                    checksums = {impl: {s["metrics"]["checksum"] for s in runs}
                                 for impl, runs in impl_samples.items()}
                    if checksums["zig"] != checksums["rust"] or len(checksums["zig"]) != 1:
                        raise RuntimeError(f"checksum mismatch for {n} {pattern} metadata={metadata} api={api}: {checksums}")
                    summaries = {}
                    for impl, runs in impl_samples.items():
                        values = [int(s["metrics"]["elapsed_ns"]) for s in runs]
                        rss = [int(s["max_rss_kib"]) for s in runs]
                        last = runs[-1]["metrics"]
                        summaries[impl] = {
                            "samples_ns": values,
                            "median_ns": statistics.median(values),
                            "min_ns": min(values), "max_ns": max(values),
                            "median_max_rss_kib": statistics.median(rss),
                            "checksum": next(iter(checksums[impl])),
                            "sizeof_entity": int(last["sizeof_entity"]),
                            "payload_bytes": int(last["payload_bytes"]),
                            "total_capacity_bytes": int(last["total_capacity_bytes"]),
                            "slot_bytes": int(last["slot_bytes"]),
                        }
                    case = {"n": n, "pattern": pattern, "metadata": metadata, "api": api,
                            "samples": ns.samples, "results": summaries}
                    cases.append(case)
                    print(f"n={n:>7} {pattern:6} metadata={int(metadata)} api={api:9} "
                          f"Zig={summaries['zig']['median_ns']/1e6:8.3f}ms "
                          f"Rust={summaries['rust']['median_ns']/1e6:8.3f}ms "
                          f"checksum={summaries['zig']['checksum']}", flush=True)

    print(f"Completed {len(cases)} cases. Results were not saved.")


if __name__ == "__main__":
    main()

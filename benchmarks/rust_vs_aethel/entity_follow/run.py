#!/usr/bin/env python3
"""Compare a compiled Aethel follow kernel with the matching Rust kernel."""
import argparse
import platform
import re
import shutil
import statistics
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OUT = ROOT / ".bench-bin"
AETHEL_SOURCE = HERE / "follow.aethel"
AETHEL_SELFHOST_BIN = OUT / "entity_follow_aethel_selfhost"
AETHEL_LLVM_BIN = OUT / "entity_follow_aethel_llvm"
RUST_SOURCE = HERE / "follow_source.rs"
RUST_BIN = OUT / "entity_follow_source_rust"
EXPECTED = 256 * (1 + sum(i * 17 + 3 for i in range(4095)))
RUNTIME_POOL = ROOT / "aethel-zig/src/runtime/pool.zig"
ZIG = Path(shutil.which("zig") or Path.home() / ".zvm/bin/zig")


def build():
    OUT.mkdir(parents=True, exist_ok=True)
    zig_version = subprocess.run([str(ZIG), "version"], cwd=ROOT, check=True,
                                 text=True, capture_output=True).stdout.strip()
    if zig_version != "0.17.0":
        raise RuntimeError(f"expected pinned Zig 0.17.0, got {zig_version}")
    aethel = ROOT / "aethel-zig/zig-out/bin/aethel"
    build_result = subprocess.run([
        str(aethel), "build", "-O", "fast",
        "--keep-zig", str(AETHEL_SOURCE), "-o", str(AETHEL_SELFHOST_BIN),
    ], cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE)
    print(build_result.stdout, end="")
    match = re.search(r"^Generated Zig source: (.+)$", build_result.stdout, re.MULTILINE)
    if not match:
        raise RuntimeError("validated build did not identify its generated Zig module")
    generated_zig = ROOT / match.group(1)
    # Recompile the same validated lowering with Zig's LLVM backend.
    subprocess.run([
        str(ZIG), "build-exe", "-fllvm", "-mcpu=native", "-O", "ReleaseFast",
        "--dep", "aethel_pool", f"-Mroot={generated_zig}",
        f"-Maethel_pool={RUNTIME_POOL}", f"-femit-bin={AETHEL_LLVM_BIN}",
    ], cwd=ROOT, check=True)
    subprocess.run([
        "rustc", str(RUST_SOURCE), "-C", "opt-level=3", "-C", "lto=thin", "-C", "target-cpu=native",
        "-o", str(RUST_BIN),
    ], cwd=ROOT, check=True)


def execute(binary):
    start = time.perf_counter_ns()
    result = subprocess.run([str(binary)], cwd=ROOT, check=True, text=True, capture_output=True)
    elapsed = time.perf_counter_ns() - start
    match = re.search(r"checksum=(\d+)", result.stdout + result.stderr)
    if not match:
        raise RuntimeError(f"{binary.name} did not report a checksum: {result.stdout}{result.stderr}")
    return {"checksum": int(match.group(1)), "process_wall_ns": elapsed,
            "stdout": result.stdout.strip(), "stderr": result.stderr.strip()}


def disassemble():
    for label, binary in (
        ("aethel_llvm", AETHEL_LLVM_BIN),
        ("aethel_selfhost", AETHEL_SELFHOST_BIN),
        ("rust_source", RUST_BIN),
    ):
        result = subprocess.run(["objdump", "-d", "-Mintel", "--no-show-raw-insn", str(binary)],
                                check=True, text=True, capture_output=True)
        lines = result.stdout.splitlines()
        # LLVM may inline the entire traversal into startup code.
        marker = next((i for i, line in enumerate(lines) if "0xd6e8feb86659fd93" in line), None)
        if marker is None:
            raise RuntimeError(f"could not locate stale-handle sentinel in {binary}")
        start = next(i for i in range(marker, -1, -1) if lines[i].endswith(">:"))
        end = next((i for i in range(start + 1, len(lines))
                    if re.match(r"^[0-9a-f]+ <[^>]+>:$", lines[i])), len(lines))
        (HERE / f"{label}.asm").write_text("\n".join(lines[start:end]) + "\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--no-disassembly", action="store_true")
    args = parser.parse_args()
    build()
    if not args.no_disassembly:
        disassemble()

    samples = {"aethel_llvm": [], "aethel_selfhost": [], "rust": []}
    for sample in range(args.samples):
        order = [
            ("aethel_llvm", AETHEL_LLVM_BIN),
            ("aethel_selfhost", AETHEL_SELFHOST_BIN),
            ("rust", RUST_BIN),
        ]
        shift = sample % len(order)
        order = order[shift:] + order[:shift]
        observed = {}
        for label, binary in order:
            observed[label] = execute(binary)
        checksums = {result["checksum"] for result in observed.values()}
        if checksums != {EXPECTED}:
            raise RuntimeError(f"checksum mismatch: {observed}")
        for label in samples:
            samples[label].append(observed[label])

    payload = {
        "scope": "Aethel source kernel vs matching Rust kernel; process wall includes startup and setup",
        "rust_version": subprocess.check_output(["rustc", "-Vv"], text=True).strip(),
        "zig_version": subprocess.run([str(ZIG), "version"], cwd=ROOT, check=True,
                                       text=True, capture_output=True).stdout.strip(),
        "aethel_llvm_flags": ["zig", "build-exe", "-fllvm", "-mcpu=native", "-O", "ReleaseFast"],
        "aethel_selfhost_flags": ["aethel build", "--keep-zig", "-O", "fast"],
        "rust_flags": ["rustc", "-C", "opt-level=3", "-C", "lto=thin", "-C", "target-cpu=native"],
        "aethel_source": str(AETHEL_SOURCE.relative_to(ROOT)),
        "rust_source": str(RUST_SOURCE.relative_to(ROOT)),
        "platform": platform.platform(),
        "samples": samples,
        "summary": {
            label: {
                "median_process_wall_ns": int(statistics.median(x["process_wall_ns"] for x in values)),
                "checksum": values[0]["checksum"],
            }
            for label, values in samples.items()
        },
    }
    print("Measurements complete. Results were not saved.")
    print(json.dumps(payload["summary"], indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exercise admitted strict-float source through emitted LLVM and clang 17."""

import json
import os
import pathlib
import subprocess
import tempfile


ROOT = pathlib.Path(__file__).resolve().parent.parent
ZIG_DIR = ROOT / "aethel-zig"
SOURCE = ROOT / "examples/strict_float.aethel"
ZIG_CACHE = os.environ.get("AETHEL_ZIG_CACHE_DIR")


def run(argv, *, cwd=ROOT, capture=False):
    result = subprocess.run(
        [str(arg) for arg in argv],
        cwd=cwd,
        check=True,
        text=True,
        stdout=subprocess.PIPE if capture else None,
    )
    return result.stdout if capture else ""


def node(tag, *args):
    return [tag, *args]


def raw(width, bits):
    return node("floatBits", width, node("constant", bits))


def zig_cache_args():
    return ["--cache-dir", ZIG_CACHE] if ZIG_CACHE else []


def main():
    if run(["zig", "version"], capture=True).strip() != "0.17.0":
        raise SystemExit("this regression requires Zig 0.17.0 selected through zvm")
    clang_version = run(["clang", "--version"], capture=True).splitlines()[0]
    if not clang_version.startswith("clang version 17.0.0"):
        raise SystemExit("this regression requires clang 17.0.0")
    linker_version = run(["ld.lld", "--version"], capture=True).splitlines()[0]
    if not linker_version.startswith("LLD 17.0.0"):
        raise SystemExit("this regression requires LLD 17.0.0")

    checker = ROOT / "aethel-lean/.lake/build/bin/aethel-check"

    with tempfile.TemporaryDirectory(prefix="aethel-float-llvm-") as temp_name:
        temp = pathlib.Path(temp_name)
        prefix = temp / "zig-out"
        run(["zig", "build", *zig_cache_args(), "--prefix", prefix], cwd=ZIG_DIR)
        aethel = prefix / "bin/aethel"
        native = temp / "strict_float"
        run([aethel, "build", "--backend", "llvm", SOURCE, "-o", native])
        run([native])

        candidate_path = temp / "candidate.mir"
        candidate_path.write_text(run([aethel, "emit-mir", "--proof", SOURCE], capture=True))
        candidate = json.loads(candidate_path.read_text())
        snapshot_path = temp / "source.json"
        snapshot_path.write_text(json.dumps(candidate["source"]))
        admitted_path = temp / "admitted.mir"
        admitted_path.write_text(
            run(
                [checker, "--lower-proof-mir-llvm", snapshot_path, candidate_path],
                capture=True,
            )
        )

        # Add a test-only entry flow while keeping every helper body byte for
        # byte from the source MIR that Lean admitted above.
        mir = json.loads(admitted_path.read_text())
        flow = node("return", node("constant", 0))
        next_id = 0

        def expect_call(name, args, expected, failure):
            nonlocal flow, next_id
            slot = next_id
            next_id += 1
            flow = node(
                "call",
                slot,
                name,
                args,
                node(
                    "branch",
                    node("eq", node("local", slot), node("constant", expected)),
                    flow,
                    node("return", node("constant", failure)),
                ),
            )

        def f32(bits):
            return raw(32, bits)

        def f64(bits):
            return raw(64, bits)

        # Expected values are independently specified IEEE-754 encodings.
        expect_call("add_f32", [f32(0x3F800000), f32(0x3F800000)], 0x40000000, 1)
        expect_call("sub_f32", [f32(0x40000000), f32(0x3F800000)], 0x3F800000, 2)
        expect_call("mul_f32", [f32(0x3FC00000), f32(0x40000000)], 0x40400000, 3)
        expect_call("add_f64", [f64(0x3FF0000000000000), f64(0x3FF0000000000000)], 0x4000000000000000, 4)
        expect_call("sub_f64", [f64(0x4000000000000000), f64(0x3FF0000000000000)], 0x3FF0000000000000, 5)
        expect_call("mul_f64", [f64(0x3FF8000000000000), f64(0x4000000000000000)], 0x4008000000000000, 6)
        expect_call("div_f64", [f64(0x3FF0000000000000), f64(0x4008000000000000)], 0x3FD5555555555555, 7)
        expect_call("add_f32", [f32(0x80000000), f32(0)], 0, 8)
        expect_call("sub_f32", [f32(0x80000000), f32(0)], 0x80000000, 9)
        expect_call("div_f64", [f64(0), f64(0)], 0x7FF8000000000000, 10)
        expect_call("equal_f64", [f64(0x7FF8000000000000), f64(0x7FF8000000000000)], 0, 11)
        expect_call("less_f64", [f64(0x7FF8000000000000), f64(0x7FF8000000000000)], 0, 12)
        expect_call("equal_f32", [f32(0x80000000), f32(0)], 1, 13)
        expect_call("less_f64", [f64(0xC000000000000000), f64(0xBFF0000000000000)], 1, 14)
        expect_call("less_f64", [f64(0xBFF0000000000000), f64(0xC000000000000000)], 0, 15)

        mir["flow"] = flow
        runtime_mir = temp / "runtime.mir"
        runtime_mir.write_text(json.dumps(mir, separators=(",", ":")))

        helper = temp / "emit_llvm"
        run(
            [
                "zig",
                "build-exe",
                ZIG_DIR / "src/strict_float_llvm_emit_test.zig",
                *zig_cache_args(),
                f"-femit-bin={helper}",
            ],
            cwd=ZIG_DIR,
        )
        ir_path = temp / "runtime.ll"
        run([helper, runtime_mir, ir_path])
        object_path = temp / "runtime.o"
        binary = temp / "runtime"
        run(["clang", "-target", "x86_64-unknown-linux-gnu", "-O2", "-x", "ir", "-c", ir_path, "-o", object_path])
        run(["ld.lld", "-static", "-e", "_start", "-o", binary, object_path])
        run([binary])

    print("strict_float.aethel LLVM runtime vectors passed")


if __name__ == "__main__":
    main()

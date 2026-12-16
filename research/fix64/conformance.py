"""Differential and rollback checks for the native Q32.32 research probe."""

import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
import platform
from random import Random
import struct
import subprocess
from tempfile import TemporaryDirectory

S = 1 << 32
LOW, HIGH = -(1 << 63), (1 << 63) - 1
STATE = struct.Struct("<qq")
START = (13 * S, 3 * S)
REPLAY_SHA256 = "5ede13fdd7ca9156aa91ad2d05db2664cc4649125184d51a684ced94f564f3c7"


def oracle(op, a, b):
    if op == "div" and not b:
        return "divisionByZero"
    if op == "sqrt":
        if a < 0:
            return "domainError"
        n = a * S
        lower = isqrt(n)
        value = lower + (4 * n > (2 * lower + 1) ** 2)
    else:
        x, y = Fraction(a, S), Fraction(b, S)
        exact = {
            "add": lambda: x + y,
            "sub": lambda: x - y,
            "mul": lambda: x * y,
            "div": lambda: x / y,
            "neg": lambda: -x,
            "abs": lambda: abs(x),
        }[op]()
        value = round(exact * S)
    return str(value) if LOW <= value <= HIGH else "overflow"


def cases():
    limits = [0, 1, 2, 3, 5, S // 2, S - 1, S, S + 1, 2 * S, HIGH]
    edges = sorted({LOW, LOW + 1, *limits, *(-v for v in limits)})
    rng = Random(0x513332)
    pairs = list(product(edges, repeat=2))
    pairs.extend((rng.randint(LOW, HIGH), rng.randint(LOW, HIGH)) for _ in range(4096))
    for op in ("add", "sub", "mul", "div"):
        for a, b in pairs:
            yield op, a, b
    for op in ("neg", "abs", "sqrt"):
        for a in sorted({a for a, _ in pairs}):
            yield op, a, 0


def reference(ticks):
    dt = round(Fraction(S, 60))
    gravity = round(Fraction(-981 * S, 100))
    dv = round(Fraction(gravity * dt, S))
    x, v = START
    data = bytearray()
    for _ in range(ticks):
        v += dv
        x += round(Fraction(v * dt, S))
        if x < 0:
            x, v = -x, round(Fraction(-7 * v, 8))
        data.extend(STATE.pack(x, v))
    return data


def check_trace(binary, trace, start, state):
    ticks = len(trace) // STATE.size
    request = f"{ticks - start} {state[0]} {state[1]}\n".encode()
    got = subprocess.check_output([binary, "replay"], input=request)
    expected = memoryview(trace)[start * STATE.size:]
    if len(got) != len(expected):
        raise AssertionError(f"expected {len(expected)} replay bytes, got {len(got)}")
    if got != expected.tobytes():
        for i, (actual, want) in enumerate(zip(STATE.iter_unpack(got), STATE.iter_unpack(expected))):
            if actual != want:
                raise AssertionError(f"tick {start+i+1}: got {actual}, expected {want}")


def check_vectors(command, vectors, request, expected, cwd=None):
    got = subprocess.check_output(command, input=request, cwd=cwd).decode().splitlines()
    if len(got) != len(expected):
        raise AssertionError(f"expected {len(expected)} answers, got {len(got)}")
    for args, result, want in zip(vectors, got, expected):
        if result != want:
            raise AssertionError(f"{args}: got {result}, expected {want}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--ticks", type=int, default=1_000_000)
    parser.add_argument("--lean", action="store_true", help="check the Lean evaluator too")
    args = parser.parse_args()
    if args.ticks < 2:
        parser.error("need at least two ticks to test rollback")

    vectors = list(cases())
    request = "".join(f"{op} {a} {b}\n" for op, a, b in vectors).encode()
    expected = [oracle(*case) for case in vectors]
    if args.lean:
        lean = Path(__file__).resolve().parents[2] / "aethel-lean"
        subprocess.run(["lake", "build", "Aethel.Math.Fixed64Conversions"], cwd=lean, check=True)
        check_vectors(["lake", "env", "lean", "--run", "Fixed64Probe.lean"],
                      vectors, request, expected, cwd=lean)
        print("Lean:", len(vectors), "vectors passed")
    trace = reference(args.ticks)
    digest = sha256(trace).hexdigest()
    if args.ticks == 1_000_000 and digest != REPLAY_SHA256:
        raise AssertionError(f"replay oracle changed: {digest} != {REPLAY_SHA256}")
    mid = args.ticks // 2
    snapshot = STATE.unpack_from(trace, (mid - 1) * STATE.size)
    with TemporaryDirectory() as work:
        binary = Path(work) / "probe"
        source = Path(__file__).with_name("probe.c")
        for opt in ("-O0", "-O3"):
            subprocess.run([args.cc, "-std=c11", "-Wall", "-Wextra", "-Werror",
                            opt, source, "-o", binary], check=True)
            check_vectors([binary], vectors, request, expected)
            check_trace(binary, trace, 0, START)
            check_trace(binary, trace, mid, snapshot)
            print(platform.machine(), args.cc, opt, len(vectors), "vectors,", args.ticks,
                  "ticks + rollback passed, SHA-256", digest)


if __name__ == "__main__":
    main()

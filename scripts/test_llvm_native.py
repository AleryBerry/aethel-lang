"""Exercise the direct LLVM build, its Lean gate, and binary rejection cases."""

import argparse
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile


def run(argv, status=0, env=None, stderr_contains=None):
    result = subprocess.run(argv, capture_output=True, timeout=30, env=env)
    if result.returncode != status:
        raise AssertionError(
            f"{argv}: expected {status}, got {result.returncode}\n"
            f"{result.stdout.decode(errors='replace')}"
            f"{result.stderr.decode(errors='replace')}"
        )
    if stderr_contains is not None and stderr_contains not in result.stderr:
        raise AssertionError(f"{argv}: expected {stderr_contains!r} in {result.stderr!r}")
    return result.stdout


def test(compiler, checker, work):
    fixture = Path(__file__).resolve().parents[1] / "tests/source-verification/copy_reads_rhs_before_overwriting.aethel"
    original = fixture.read_text()
    reordered = original.replace(
        "  pair.right = pair.left;\n  pair.left = 9;",
        "  pair.left = 9;\n  pair.right = pair.left;",
    )
    source, mir, binary = (work / name for name in ("copy.aethel", "copy.mir", "copy"))
    for content, expected in (
        (reordered, 9),
        (original.replace("42", "0"), 0),
        (original.replace("42", "255"), 255),
        (original, 42),
    ):
        source.write_text(content)
        mir.write_bytes(run([compiler, "emit-mir", "--source-record", source]))
        run([compiler, "build", "--backend", "llvm-ir", "--validated-mir", mir, "-o", binary, source])
        run([checker, "--check-native", source, mir, binary])
        run([binary], expected)
        run([compiler, "run", "--backend", "llvm-ir", source], expected)

    accepted = binary.read_bytes()
    entry, table = struct.unpack_from("<QQ", accepted, 24)
    ph_size, count = struct.unpack_from("<HH", accepted, 54)
    for index in range(count):
        ph = table + index * ph_size
        kind, flags, offset, address, _, size = struct.unpack_from("<IIQQQQ", accepted, ph)
        if kind == 1 and flags & 1 and address <= entry < address + size:
            pc = offset + entry - address
            break
    else:
        raise AssertionError("entry outside executable segments")

    code = bytes.fromhex("b8 3c 00 00 00 bf 2a 00 00 00 0f 05")
    assert accepted[pc:pc + len(code)] == code
    corrupted = work / "corrupted"
    for position in (pc + 1, pc + 6, pc + 10):
        changed = bytearray(accepted)
        changed[position] ^= 1
        corrupted.write_bytes(changed)
        run([checker, "--check-native", source, mir, corrupted], 1)
    corrupted.write_bytes(accepted[:pc + len(code) - 1])
    run([checker, "--check-native", source, mir, corrupted], 1)
    for position, replacement in ((24, entry + 1), (ph + 32, len(accepted) + 1)):
        changed = bytearray(accepted)
        struct.pack_into("<Q", changed, position, replacement)
        corrupted.write_bytes(changed)
        run([checker, "--check-native", source, mir, corrupted], 1)

    # Let the actual linker succeed, then corrupt its output before the driver
    # can publish or execute it. The wrapper delegates the version probe too.
    linker = shutil.which("ld.lld")
    assert linker, "expected ld.lld on PATH"
    wrapper_dir = work / "toolchain"
    wrapper_dir.mkdir()
    wrapper = wrapper_dir / "ld.lld"
    marker = work / "linked-and-corrupted"
    wrapper.write_text(
        f"#!{sys.executable}\n"
        "from pathlib import Path\n"
        "import subprocess\n"
        "import sys\n"
        f"subprocess.run([{linker!r}, *sys.argv[1:]], check=True)\n"
        "if '-o' in sys.argv:\n"
        "    output = Path(sys.argv[sys.argv.index('-o') + 1])\n"
        "    data = output.read_bytes()\n"
        f"    assert data.count({code!r}) == 1\n"
        f"    output.write_bytes(data.replace({code!r}, {code[:6] + bytes([43]) + code[7:]!r}))\n"
        f"    Path({str(marker)!r}).touch()\n"
    )
    wrapper.chmod(0o755)
    env = dict(os.environ, PATH=f"{wrapper_dir}{os.pathsep}{os.environ['PATH']}")
    run([compiler, "build", "--backend", "llvm-ir", "-o", binary, source], 1, env, b"aethel-check failed")
    assert marker.is_file(), "compiler stopped before the linker produced the corrupted image"
    assert binary.read_bytes() == accepted, "binary rejection replaced the existing executable"
    marker.unlink()
    run([compiler, "run", "--backend", "llvm-ir", source], 1, env, b"aethel-check failed")
    assert marker.is_file(), "run stopped before the linker produced the corrupted image"

    source.write_text(reordered)
    run([checker, "--check-native", source, mir, binary], 1)
    run([compiler, "build", "--backend", "llvm-ir", "--validated-mir", mir, "-o", binary, source], 1)
    assert binary.read_bytes() == accepted, "failed admission replaced the existing executable"


def test_retained(compiler, checker, work):
    fixture_dir = Path(__file__).resolve().parents[1] / "tests/source-verification"
    examples = (
        ("branch_dynamic_comparison_uses_current_fields.aethel", 84),
        ("while_threshold_crosses_bound_with_nonzero_counter.aethel", 34),
        ("while_countdown_runs_from_maximum_byte.aethel", 0),
        ("range_dynamic_endpoints_snapshot_before_both_stores.aethel", 17),
        ("loop_checks_join_and_runs_255_iterations.aethel", 0),
    )
    for name, status in examples:
        run([compiler, "run", "--backend", "llvm-ir", fixture_dir / name], status)

    source, mir, binary, corrupted = (work / name for name in
                                      ("branch.aethel", "branch.mir", "branch", "wrong-branch"))
    source.write_text("""type Pair { result: u8, sibling: u8, }
fn main() -> u8 {
  let mut pair = Pair { result: 17, sibling: 19, };
  if pair.result > 4 { pair.sibling = 84; } else { pair.sibling = 85; };
  pair.result
}
""")
    mir.write_bytes(run([compiler, "emit-mir", "--source-record", source]))
    run([compiler, "build", "--backend", "llvm-ir", "--validated-mir", mir, "-o", binary, source])
    run([checker, "--check-native", source, mir, binary])
    run([binary], 17)
    code = binary.read_bytes()
    store = bytes.fromhex("c6 44 24 fe 54")
    assert code.count(store) == 1, "expected exactly one retained write of 84 to the sibling"
    corrupted.write_bytes(code.replace(store, store[:-1] + bytes([86])))
    corrupted.chmod(0o755)
    run([corrupted], 17)
    run([checker, "--check-native", source, mir, corrupted], 1, stderr_contains=b"trace")

    # Reverse the actual conditional jump. The return value is identical in
    # both arms, but the executed store then violates the admitted trace.
    branch = bytes.fromhex("3c 04 76")
    assert code.count(branch) == 1, "expected short jbe following cmp al, 4"
    corrupted.write_bytes(code.replace(branch, branch[:-1] + bytes([0x77])))
    run([corrupted], 17)
    run([checker, "--check-native", source, mir, corrupted], 1, stderr_contains=b"trace")


def test_foreign(compiler, checker, work):
    source, mir, binary, rust, model = (work / name for name in
                                        ("foreign.aethel", "foreign.mir", "foreign", "leaf.rs", "model.json"))
    source.write_text("""@external(rust, "batch", "update")
pub fn update(output: [mut u8]) -> ()

type Pair { result: u8, sibling: u8, }
fn main() -> u8 {
  let mut pair = Pair { result: 17, sibling: 19, };
  update(pair.sibling);
  pair.result
}
""")
    rust.write_text("""#![no_std]
#[no_mangle]
pub unsafe extern "C" fn update(output: *mut u8, _: usize) {
    *output = 84;
}
""")
    valid_model = """[{"target":{"package":"batch","symbol":"update"},
        "accesses":[{"address":{"argument":0,"byte":0},"write":84}]}]"""
    model.write_text(valid_model)
    mir.write_bytes(run([compiler, "emit-mir", "--source", source]))
    flags = ["--backend", "llvm-ir", "--rust", rust, "--rust-model", model]
    run([compiler, "build", *flags, "--validated-mir", mir, "-o", binary, source])
    run([checker, "--check-native", source, mir, binary, "--model", model])
    run([binary], 17)
    run([compiler, "run", *flags, source], 17)
    accepted = binary.read_bytes()

    model.write_text(valid_model.replace("84", "85"))
    run([checker, "--check-native", source, mir, binary, "--model", model], 1)
    run([compiler, "build", *flags, "-o", binary, source], 1, stderr_contains=b"aethel-check failed")
    assert binary.read_bytes() == accepted, "foreign mismatch replaced the existing executable"

    wrong_slot = valid_model.replace('"argument":0', '"argument":1')
    model.write_text(wrong_slot)
    run([checker, "--check-native", source, mir, binary, "--model", model], 1)

    model.write_text(valid_model)
    rust.write_text(rust.read_text().replace("84", "85"))
    run([compiler, "run", *flags, source], 1, stderr_contains=b"aethel-check failed")

    # Two calls to the same linked function must retain their order and slots.
    rust.write_text(rust.read_text().replace("85", "84"))
    source.write_text(source.read_text().replace(
        "  update(pair.sibling);", "  update(pair.sibling);\n  update(pair.result);"
    ))
    run([compiler, "run", *flags, source], 84)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="aethel-llvm-test-") as directory:
        compiler, checker, work = args.compiler.resolve(), args.checker.resolve(), Path(directory)
        test(compiler, checker, work)
        test_retained(compiler, checker, work)
        test_foreign(compiler, checker, work)
    print("Direct LLVM native validation passed")

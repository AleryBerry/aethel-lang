"""Exercise the direct LLVM build, its Lean gate, and binary rejection cases."""

import argparse
import json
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


def corrupt_link(work, code, replacement):
    # Let the actual linker succeed, then corrupt its output before the driver
    # can publish or execute it. The wrapper delegates the version probe too.
    linker = shutil.which("ld.lld")
    assert linker, "expected ld.lld on PATH"
    wrapper_dir = work / "toolchain"
    wrapper_dir.mkdir(exist_ok=True)
    wrapper = wrapper_dir / "ld.lld"
    marker = work / "linked-and-corrupted"
    marker.unlink(missing_ok=True)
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
        f"    output.write_bytes(data.replace({code!r}, {replacement!r}))\n"
        f"    Path({str(marker)!r}).touch()\n"
    )
    wrapper.chmod(0o755)
    env = dict(os.environ, PATH=f"{wrapper_dir}{os.pathsep}{os.environ['PATH']}")
    return env, marker


def test(compiler, checker, work):
    point = Path(__file__).resolve().parents[1] / "examples/point_laws/main.aethel"
    point_bin = work / "point"
    run([compiler, "build", "--backend", "llvm", "-o", point_bin, point])
    run([point_bin], 7)
    point_bin.unlink()
    entry_code = bytes.fromhex("b8 3c 00 00 00 bf 07 00 00 00 0f 05")
    env, marker = corrupt_link(work, entry_code, entry_code[:6] + bytes([8]) + entry_code[7:])
    run([compiler, "build", "--backend", "llvm", "-o", point_bin, point],
        1, env, b"machine code disagrees")
    assert marker.exists() and not point_bin.exists()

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
        run([compiler, "build", "--backend", "llvm", "--validated-mir", mir, "-o", binary, source])
        run([checker, "--check-native", source, mir, binary])
        run([binary], expected)
        run([compiler, "run", "--backend", "llvm", source], expected)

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

    env, marker = corrupt_link(work, code, code[:6] + bytes([43]) + code[7:])
    run([compiler, "build", "--backend", "llvm", "-o", binary, source], 1, env, b"aethel-check failed")
    assert marker.is_file(), "compiler stopped before the linker produced the corrupted image"
    assert binary.read_bytes() == accepted, "binary rejection replaced the existing executable"
    marker.unlink()
    run([compiler, "run", "--backend", "llvm", source], 1, env, b"aethel-check failed")
    assert marker.is_file(), "run stopped before the linker produced the corrupted image"

    source.write_text(reordered)
    run([checker, "--check-native", source, mir, binary], 1)
    run([compiler, "build", "--backend", "llvm", "--validated-mir", mir, "-o", binary, source], 1)
    assert binary.read_bytes() == accepted, "failed admission replaced the existing executable"


def test_packed(compiler, checker, work):
    fixture = Path(__file__).resolve().parents[1] / "tests/packed-source/packed_nibble_sibling.aethel"
    source, mir, binary, corrupted = (work / name for name in
                                      ("pair.aethel", "pair.mir", "pair", "wrong-pair"))
    original = fixture.read_text()
    source.write_text(original)
    artifact = run([checker, "--emit-packed-mir", source])
    mir.write_bytes(artifact)
    build = [compiler, "build", "--backend", "llvm", "--validated-mir", mir, "-o", binary, source]
    check = [checker, "--check-native", source, mir]
    run(build)
    run([*check, binary])
    run([binary], 10)
    run([compiler, "run", "--backend", "llvm", source], 10)

    accepted = binary.read_bytes()
    code = bytes.fromhex("c6 44 24 ff a3 8a 44 24 ff 24 f0 0c 06 88 44 24 ff "
                         "8a 44 24 ff c0 e8 04 0f b6 f8 b8 3c 00 00 00 0f 05")
    assert accepted.count(code) == 1, "expected a retained nibble update and sibling load"

    def change(offset, replacement):
        return code[:offset] + replacement + code[offset + len(replacement):]

    wrong_update = change(12, b"\x07")
    missing_load = code[:17] + code[21:] + bytes(4)  # preserve ELF size
    for modified in (
        wrong_update,                   # sibling and exit status unchanged
        change(10, b"\xf1"),          # wrong mask retains bit zero
        change(12, b"\x16"),          # corrupt high sibling
        change(16, b"\xfe"),          # store to wrong byte
        missing_load,
        change(9, b"\x34"),           # unsupported xor
    ):
        corrupted.write_bytes(accepted.replace(code, modified))
        if modified in (wrong_update, missing_load):
            corrupted.chmod(0o755)
            run([corrupted], 10)
        run([*check, corrupted], 1)

    env, marker = corrupt_link(work, code, wrong_update)
    run(build, 1, env, b"aethel-check failed")
    assert marker.is_file() and binary.read_bytes() == accepted

    changed = json.loads(artifact)
    changed["operations"][1]["store"]["code"] = 7
    mir.write_text(json.dumps(changed))
    run([*check, binary], 1)
    run(build, 1)
    mir.write_bytes(artifact)
    source.write_text(original.replace("pair.low = 6", "pair.low = 7"))
    run([*check, binary], 1)
    run(build, 1)

    # The 129th byte would escape the entry stack red zone.
    source.write_text(original.replace("low: u4", "low: u1024"))
    mir.write_bytes(run([checker, "--emit-packed-mir", source]))
    run([checker, "--lower-packed-source-mir", source, mir])
    run([*check, binary], 1)
    run(build, 1, stderr_contains=b"unsupported native operation")
    assert binary.read_bytes() == accepted, "failed packed build replaced executable"

    # Other admitted layouts use the complete read/write schedule at RSP-128.
    for width in (3, 1020):
        source.write_text(original.replace("low: u4", f"low: u{width}"))
        run([compiler, "run", "--backend", "llvm", source], 10)
    for name, result in (
        ("flat_record_keeps_declaration_order", 23),
        ("flat_variant_payload_requires_address", 255),
        ("nested_flat_record_keeps_compact_parent", 255),
        ("nested_variant_product_preserves_component_codes", 29),
        ("reordered_wide_signed", 0),
        ("return_aligned_variant_field", 221),
        ("return_compact_variant_field", 255),
        ("tag_replacement_preserves_sibling", 7),
    ):
        run([compiler, "run", "--backend", "llvm", fixture.parent / f"{name}.aethel"], result)
    run([compiler, "run", "--backend", "llvm", fixture.parent / "fork_requires_distinct_slots.aethel"], 1,
        stderr_contains=b"unsupported native operation")

    source.write_bytes((fixture.parent / "nested_view_updates_unaligned_leaf.aethel").read_bytes())
    mir.write_bytes(run([checker, "--emit-packed-mir", source]))
    run(build)
    run([*check, binary])
    run([binary], 9)
    # A valid write to a different byte, or a clobbered sibling bit, would
    # leave the immediate status unchanged. Both must fail trace comparison.
    store = bytes.fromhex("c6 44 24 83 13")
    for replacement in (bytes.fromhex("c6 44 24 84 13"), bytes.fromhex("c6 44 24 83 11")):
        reject_same_exit(checker, source, mir, binary, corrupted, store, replacement, 9)


def reject_same_exit(checker, source, mir, binary, corrupted, instruction, replacement, status):
    code = binary.read_bytes()
    assert code.count(instruction) == 1
    corrupted.write_bytes(code.replace(instruction, replacement))
    corrupted.chmod(0o755)
    run([corrupted], status)
    run([checker, "--check-native", source, mir, corrupted], 1)


def test_mixed(compiler, checker, work):
    fixtures = Path(__file__).resolve().parents[1] / "tests/mixed-source"
    source, mir, binary, corrupted = (work / name for name in
                                      ("mixed.aethel", "mixed.mir", "mixed", "wrong-mixed"))
    source.write_bytes((fixtures / "returned_view_initializes_packed_field.aethel").read_bytes())
    mir.write_bytes(run([compiler, "emit-mir", "--source", source]))
    run([compiler, "build", "--backend", "llvm", "--validated-mir", mir, "-o", binary, source])
    run([checker, "--check-native", source, mir, binary])
    run([binary], 37)
    for before, after in (
        ("c6 44 24 fa 00", "c6 44 24 fa 01"),  # unused producer sibling
        ("c6 44 24 81 01", "c6 44 24 81 00"),  # packed sibling
        ("8a 44 24 80", "8a 44 24 81"),        # wrong packed read
    ):
        reject_same_exit(checker, source, mir, binary, corrupted,
                         bytes.fromhex(before), bytes.fromhex(after), 37)
    tagged = (fixtures / "rejects_replacement_during_variant_view.aethel").read_text()
    source.write_text(tagged.replace(
        "    packet.tagged = Right(Payload { cell: 2, });\n  };",
        "  };\n    packet.tagged = Right(Payload { cell: 2, });",
    ))
    run([compiler, "run", "--backend", "llvm", source], 37)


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
        run([compiler, "run", "--backend", "llvm", fixture_dir / name], status)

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
    run([compiler, "build", "--backend", "llvm", "--validated-mir", mir, "-o", binary, source])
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
    flags = ["--backend", "llvm", "--rust", rust, "--rust-model", model]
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


def test_fixed(compiler, checker, work):
    fixture = Path(__file__).resolve().parents[1] / "examples/fixed_motion/main.aethel"
    motion = fixture.read_text()
    source, mir, binary = (work / name for name in ("motion.aethel", "motion.mir", "motion"))
    flags = ["--backend", "llvm"]
    for field, raw in (("x", 87 << 29), ("y", 25 << 29), ("vy", -7 << 31)):
        for index, expected in enumerate(raw.to_bytes(8, "little", signed=True)):
            source.write_text(motion.replace("total, 4", f"{field}, {index}"))
            run([compiler, "run", *flags, source], expected)

    source.write_text(motion)
    artifact = run([checker, "--emit-fixed-mir", source])
    run([compiler, "check", source])
    run([compiler, "verify", source])
    assert run([compiler, "emit-mir", source]).strip() == artifact.strip()
    run([compiler, "run", source], 14)
    run([compiler, "run", "--unchecked", source], 2)
    mir.write_bytes(artifact)
    build = [compiler, "build", *flags, "--validated-mir", mir, "-o", binary, source]
    run(build)
    run([binary], 14)
    validate = [checker, "--check-native", source, mir, binary]
    run(validate)
    data = binary.read_bytes()
    code = bytes.fromhex("b8 3c 00 00 00 bf 0e 00 00 00 0f 05")
    assert data.count(code) == 1
    binary.write_bytes(data.replace(code, code.replace(b"\x0e", b"\x0f")))
    run(validate, 1)
    binary.write_bytes(data)
    for old, new in ((b'"answer",14', b'"answer",15'), (b"fix64-v1", b"fix64-v2")):
        changed = artifact.replace(old, new)
        assert changed != artifact
        mir.write_bytes(changed)
        run(validate, 1)
        run(build, 1)
    mir.write_bytes(artifact)
    source.write_text(motion.replace("10.0 + dx", "10.1 + dx"))
    run(validate, 1)  # same observed byte, different source
    run(build, 1)

    def program(expr):
        return "fn main() -> u8 { let a: fix64 = " + expr + "; return Fixed.byte(a, 4); }"

    for expr, expected in (("Fixed.sqrt(81.0)", 9), ("5.0 / 2.0", 2),
                           ("-1.0 - 1.0", 254), ("0.1 * 10.0", 1),
                           ("Fixed.dot(1,2,3,4)", 11), ("Fixed.length(3,4)", 5),
                           ("Fixed.raw(4294967296)", 1), ("Fixed.neg(1.0)", 255),
                           ("Fixed.abs(-2.0)", 2), ("Fixed.round(2.5)", 2),
                           ("Fixed.round(3.5)", 4), ("Fixed.floor(-1.5)", 254),
                           ("Fixed.ceil(-1.5)", 255), ("Fixed.trunc(-1.5)", 255),
                           ("2147483647 +| 1", 255), ("-2147483648 -| 1", 0),
                           ("2147483647 *| 2", 255)):
        source.write_text(program(expr))
        run([compiler, "run", *flags, source], expected)
    for bad in ("1.0 / 0.0", "Fixed.sqrt(-1.0)", "2147483647.0 + 1.0",
                "Fixed.length(65536,0)", "Fixed.raw(9223372036854775808)",
                "Fixed.round(2147483647.5)", "Fixed.neg(-2147483648)",
                "missing + 1.0", "1.0 trailing", "2147483648.0"):
        source.write_text(program(bad))
        run([checker, "--emit-fixed-mir", source], 1)
        run([compiler, "run", *flags, source], 1)
    source.write_text(program("1.0").replace("a, 4", "a, 8"))
    run([checker, "--emit-fixed-mir", source], 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="aethel-llvm-test-") as directory:
        compiler, checker, work = args.compiler.resolve(), args.checker.resolve(), Path(directory)
        test(compiler, checker, work)
        test_fixed(compiler, checker, work)
        test_packed(compiler, checker, work)
        test_mixed(compiler, checker, work)
        test_retained(compiler, checker, work)
        test_foreign(compiler, checker, work)
    print("Direct LLVM native validation passed")

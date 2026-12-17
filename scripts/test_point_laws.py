"""Exercise proof-source admission and native erasure through the CLI."""
import argparse
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--extended", action="store_true",
                        help="use the extended proof deadline for all verify, build and run commands")
    return parser.parse_args(argv)


def proof_command(args, compiler, extended):
    if (extended and len(args) >= 2 and args[0] == compiler
            and args[1] in ("verify", "build", "run") and "--extended" not in args):
        return [*args[:2], "--extended", *args[2:]]
    return args


def check_point_entry(run, checker, snapshot, mir, binary, status=7, diagnostic=b"machine code disagrees"):
    # Mutate only the exit immediate in the loaded entry. Debug sections
    # may contain additional copies of the unmodified instruction sequence.
    data = bytearray(binary.read_bytes())
    entry, table = struct.unpack_from("<QQ", data, 24)
    stride, count = struct.unpack_from("<HH", data, 54)
    for i in range(count):
        kind, flags, offset, addr, _, size = struct.unpack_from("<IIQQQQ", data, table + i * stride)
        if kind == 1 and flags & 1 and addr <= entry < addr + size:
            pc = offset + entry - addr
            break
    else:
        raise AssertionError("missing executable entry")
    assert data[pc:pc + 12] == bytes.fromhex(f"b8 3c 00 00 00 bf {status:02x} 00 00 00 0f 05")
    data[pc + 6] ^= 1
    changed = binary.with_suffix(".bad")
    changed.write_bytes(data)
    run([checker, "--check-native", snapshot, mir, changed, "--zig-point"],
        1, diagnostic)


def check_strict_float_cli(run, compiler, checker, fixture, root):
    """Exercise the strict float source through Lean and Zig proof-MIR paths."""
    source = root / "strict_float.aethel"
    snapshot = root / "strict_float.source.json"
    shutil.copyfile(fixture, source)

    run([compiler, "verify", source])
    snapshot.write_bytes(run([compiler, "emit-mir", "--package-source", source]))
    reference = run([checker, "--emit-proof-mir", snapshot])
    candidate = run([compiler, "emit-mir", "--proof", source])
    assert json.loads(candidate) == json.loads(reference)
    # Compile through the real Zig backend and append a Zig test to the
    # generated module. The validated machine-code source gate has no f32/f64
    # typing yet, so the runtime differential stays on the explicit unchecked
    # development path.
    binary = root / "strict_float-app"
    run([compiler, "build", "--unchecked", "--keep-zig", "-o", binary, source])
    project = Path(__file__).resolve().parents[1]
    generated = project / ".aethel-build" / "strict_float.zig"
    harness = root / "strict_float_runtime_test.zig"
    harness.write_text(generated.read_text() + r'''
test "strict float generated source matches IEEE reference vectors" {
    // Raw expected values are the independent Aethel.StrictFloat model vectors.
    const neg_zero: f32 = @bitCast(@as(u32, 0x80000000));
    const qnan32: f32 = @bitCast(@as(u32, 0x7fc00000));
    const neg_inf: f64 = @bitCast(@as(u64, 0xfff0000000000000));
    const neg_max: f64 = @bitCast(@as(u64, 0xffefffffffffffff));
    const qnan64: f64 = @bitCast(@as(u64, 0x7ff8000000000000));

    try std.testing.expectEqual(@as(u32, 0x40000000), @as(u32, @bitCast(add_f32(1.0, 1.0))));
    try std.testing.expectEqual(@as(u64, 0x3fd5555555555555), @as(u64, @bitCast(div_f64(1.0, 3.0))));
    try std.testing.expectEqual(@as(u8, 1), equal_f32(neg_zero, 0.0));
    try std.testing.expectEqual(@as(u8, 0), equal_f32(qnan32, qnan32));
    try std.testing.expectEqual(@as(u8, 1), equal_zero_f32(neg_zero));
    try std.testing.expectEqual(@as(u8, 1), less_f64(neg_inf, neg_max));
    try std.testing.expectEqual(@as(u8, 0), less_f64(qnan64, 1.0));
}
''')
    pool_module = project / "aethel-zig" / "src" / "runtime" / "pool.zig"
    run(["zig", "test", "--dep", "aethel_pool", f"-Mroot={harness}", f"-Maethel_pool={pool_module}"])

    # Also run the generated executable entry through Zig.
    run([compiler, "run", "--unchecked", source], 0)


def check_library_exports(run, compiler, root):
    source = root / "library.aethel"
    module = root / "library.zig"
    consumer = root / "consumer.zig"
    source.write_text("""fn guarded(x: u16) -> u16
law {
  when x > 0
  always result == x
} {
  x
}
fn direct(x: u16) -> u16
law {
  always result == x
} {
  if x > 0 { guarded(x) } else { x }
}
""")
    consumer.write_text("""const std = @import("std");
const lib = @import("library.zig");

test "the caller can recover from a failed precondition" {
    const guarded: *const fn (u16) lib.LawError!u16 = &lib.guarded;
    const direct: *const fn (u16) u16 = &lib.direct;
    try std.testing.expectError(error.PreconditionViolation, guarded(0));
    try std.testing.expectEqual(@as(u16, 300), try guarded(300));
    try std.testing.expectEqual(@as(u16, 0), direct(0));
    try std.testing.expectEqual(@as(u16, 65535), direct(65535));
    try std.testing.expect(!@hasDecl(lib, "__aethel_library_entry"));
    try std.testing.expect(!@hasDecl(lib, "main"));
}
""")
    for flags in ([], ["--no-fold-laws"]):
        run([compiler, "build", "--lib", *flags, "-o", module, source])
        generated = module.read_bytes()
        assert b"@panic" not in generated
        # The equality postcondition folds direct to an identity. Raw lowering
        # keeps the call to the private helper under its proved branch guard.
        assert (b" = fn_guarded(" in generated) == bool(flags)
        run(["zig", "test", consumer])
        module.unlink()

    # Outer bounds can precede the nonzero and overflow checks for their operands.
    source.write_text("""fn arithmetic(n: u64, d: u64) -> u64
law {
  when (n / d) + 1 > 0
  when (n % d) * n >= 0
} { n }
""")
    consumer.write_text("""const std = @import("std");
const lib = @import("library.zig");
test "invalid arithmetic in a guard returns an error" {
    const max = std.math.maxInt(u64);
    try std.testing.expectError(error.PreconditionViolation, lib.arithmetic(1, 0));
    try std.testing.expectError(error.PreconditionViolation, lib.arithmetic(max, 1));
    try std.testing.expectError(error.PreconditionViolation, lib.arithmetic(max, 4));
    try std.testing.expectEqual(@as(u64, 5), try lib.arithmetic(5, 3));
}
""")
    run([compiler, "build", "--lib", "-o", module, source])
    run(["zig", "test", consumer])
    module.unlink()

    # A final contracted function needs no dummy executable entry.
    source.write_text("fn positive(n: u32) -> u32 law { when n > 0 } { n }")
    consumer.write_text("""const std = @import("std");
const lib = @import("library.zig");
test "standalone guarded export" {
    try std.testing.expectError(error.PreconditionViolation, lib.positive(0));
    try std.testing.expectEqual(@as(u32, 80000), try lib.positive(80000));
}
""")
    run([compiler, "build", "--lib", "-o", module, source])
    run(["zig", "test", consumer])


def check_function_companions(run, compiler, root):
    source = root / "count.aethel"
    proofs = root / "count.lean"
    module = root / "count.zig"
    measured = """fn count(n: u8) -> u8 law { always result == 0 } {
  let mut i: u8 = n;
  while i > 0 invariant { always i <= n } decreases i * 1 { i = i -| 1; }
  i
}
"""
    source.write_text(measured)
    run([compiler, "verify", source], 1, b"unproved while loop measure decrease")
    goal = run([compiler, "emit-law-goals", source]).decode()
    assert "theorem fn_0_0_count_site_2 " in goal
    assert goal.count("theorem ") == 1
    assert run([compiler, "emit-law-goals", "--all", source]).count(b"theorem ") > 1
    proofs.write_text(goal)
    verify = [compiler, "verify", "--proofs", proofs, source]
    run(verify)
    run([compiler, "build", "--lib", "--proofs", proofs, "-o", module, source])
    assert b"pub fn count(" in module.read_bytes()
    source.write_text(measured.replace("i -| 1", "i -| 2"))
    run(verify, 1, b"Lean proof checker failed")
    source.write_text(measured.replace("result == 0", "result == 1"))
    run(verify, 1, b"Lean proof checker failed")
    source.write_text(measured)
    statement = goal.split("  constructor")[0]
    for bad in [
        statement + "  sorry\n",
        statement.replace("theorem fn_", "axiom untrusted : False\ntheorem fn_")
        + "  exact False.elim untrusted\n",
        goal.replace("  constructor", "  have h : 0 = 0 := by native_decide\n  cases h\n  constructor"),
    ]:
        proofs.write_text(bad)
        run(verify, 1, b"unexpected proof dependency")

    # The unmeasured loop needs a finite execution for every legal argument.
    source.write_text(measured.replace(" invariant { always i <= n } decreases i * 1", ""))
    run([compiler, "verify", source], 1, b"[UNPROVED]")
    goal = run([compiler, "emit-law-goals", source]).decode()
    assert "Aethel.PointPackage.Flow.whileUnmeasured" in goal
    assert "theorem fn_0_0_count_total " in goal
    goal = goal.replace("def fn_0_0_count_result", """open Aethel.PointPackage Aethel.PointLaws Aethel.LawAutoProver
def fn_0_0_count_result""")
    proofs.write_text(goal.replace("  done\n", """  refine ⟨.bind ?_, by change 0 < 256; decide, ?_⟩
  · generalize update _ _ _ = e
    generalize h : e 1 = i
    induction i generalizing e with
    | zero =>
      refine .whileUnmeasured_false (by simp [LawProp.evalBool, LawExpr.eval, h]) ?_
      simpa [LawExpr.eval, h, fn_0_0_count_result] using
        (Flow.Evaluates.ret (fnEnv := base) (env := e) (value := .var 1))
    | succ i ih =>
      refine .whileUnmeasured_step_cont ?_ (.bind .cont) (ih _ ?_)
      · simp [LawProp.evalBool, LawExpr.eval, h]
      · change e 1 - 1 = i
        simp [h]
  · simp [LawProp.Holds, LawExpr.eval, fn_0_0_count_result, len]
"""))
    run(verify)
    source.write_text(source.read_text().replace("i -| 1", "i -| 0"))
    run(verify, 1, b"Lean proof checker failed")


def main():
    options = parse_args()
    compiler, checker = options.compiler, options.checker

    def run(args, expected=0, diagnostic=None):
        args = proof_command(args, compiler, options.extended)
        result = subprocess.run(args, capture_output=True)
        assert result.returncode == expected, (args, result.returncode, result.stdout, result.stderr)
        if diagnostic is not None:
            assert diagnostic in result.stderr, result.stderr
        return result.stdout

    fixture = Path(__file__).resolve().parents[1] / "examples" / "point_laws"
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        check_library_exports(run, compiler, root)
        check_function_companions(run, compiler, root)
        check_strict_float_cli(
            run, compiler, checker,
            Path(__file__).resolve().parents[1] / "examples" / "strict_float.aethel",
            root,
        )
        for file in fixture.glob("*.aethel"):
            shutil.copyfile(file, root / file.name)
        source = root / "main.aethel"
        original = source.read_text()
        binary = root / "test-app"
        snapshot = root / "source.json"
        mir = root / "proof.mir"

        # IntegerType-backed law widths accept signed and arbitrary widths.
        # The second law is false only when i8 values use two's-complement
        # ordering: raw bit pattern 128 represents -128, so it refutes x >= 0.
        distributive_source = (
            Path(__file__).resolve().parents[1]
            / "examples"
            / "point_laws"
            / "distributive.aethel"
        )
        run([compiler, "verify", distributive_source])
        signed_source = root / "signed.aethel"
        signed_source.write_text("""law signed_reflexive(x: i65535) {
  always x == x
}
fn main() -> u8 { 0 }
""")
        run([compiler, "verify", signed_source])
        signed_source.write_text("""law signed_order(x: i8) {
  always x >= 0
}
fn main() -> u8 { 0 }
""")
        run([compiler, "verify", signed_source], 1, b"[FALSIFIED]")
        signed_source.write_text("""law invalid_distributive(x: u8, y: u8, z: u8) {
  when x <= 1
  when y <= 1
  when z <= 1
  always x * (y + z) == x * y + z
}
fn main() -> u8 { 0 }
""")
        run([compiler, "verify", signed_source], 1, b"[FALSIFIED]")
        signed_source.write_text("""fn main() -> u8 {
  let low: i8 = -1;
  assert { always low < 0 }
  0
}
""")
        signed_binary = root / "signed-app"
        run([compiler, "verify", signed_source])
        run([compiler, "build", "--extended", "-o", signed_binary, signed_source])
        run([signed_binary], 0)

        run([compiler, "verify", source])
        # Named scalar laws expose exact Lean goals that can be used as a
        # companion proof file. Verification rechecks those declarations
        # against the captured package before admitting the source.
        assert b"theorem " not in run([compiler, "emit-law-goals", source])
        goals = run([compiler, "emit-law-goals", "--all", source])
        assert b"theorem law_0_damage_never_heals_0 " in goals
        proofs = root / "proofs.lean"
        proofs.write_bytes(goals)
        run([compiler, "verify", "--proofs", proofs, source])
        rejected_proofs = root / "rejected-proofs.lean"
        rejected_proofs.write_bytes(b"\n".join(
            b"  exact True.intro" if line.startswith(b"  simp [") else line
            for line in goals.splitlines()
        ) + b"\n")
        run([compiler, "verify", "--proofs", rejected_proofs, source],
            1, b"Lean proof checker failed")

        run([compiler, "verify", "--no-lean", source], 2, b"require Lean")
        snapshot.write_bytes(run([compiler, "emit-mir", "--package-source", source]))
        reference = run([checker, "--emit-proof-mir", snapshot])
        mir.write_bytes(run([compiler, "emit-mir", "--proof", source]))
        assert json.loads(mir.read_bytes()) == json.loads(reference)
        generated = run([checker, "--lower-proof-mir", snapshot, mir])
        assert b"assert" not in generated and b"damage_never_heals" not in generated
        run([compiler, "build", "--validated-mir", mir, "-o", binary, source])
        run([binary], 7)
        check_point_entry(run, checker, snapshot, mir, binary)
        run([compiler, "run", source], 7)

        artifact = json.loads(mir.read_bytes())
        assert artifact["flow"][0] == "bind"
        artifact["flow"][0] = "changed"
        mir.write_text(json.dumps(artifact, separators=(",", ":"), sort_keys=True))
        rejected = root / "rejected"
        run([compiler, "build", "--validated-mir", mir, "-o", rejected, source],
            1, b"proof MIR differs")
        assert not rejected.exists()

        mir.write_bytes(reference)
        law_source = root / "Combat.aethel"
        original_law = law_source.read_text()
        law_source.write_text(original_law + "\n// Updated imported source\n")
        run([compiler, "build", "--validated-mir", mir, "-o", rejected, source],
            1, b"proof MIR differs")
        assert not rejected.exists()
        law_source.write_text(original_law)

        source.write_text(original.replace("hp: u8 = 10", "hp: u8 = 2").replace("hp -| dmg", "dmg"))
        run([compiler, "verify", source], 1, b"unproved inline law")
        run([compiler, "build", "-o", rejected, source], 1, b"unproved inline law")
        assert not rejected.exists()
        helper_source = original.replace(
            "fn main()", "fn sat_sub(lhs: u8, rhs: u8) -> u8 { lhs -| rhs }\n\nfn main()"
        ).replace("let after = hp -| dmg;", "let after = sat_sub(hp, dmg);")
        source.write_text(helper_source)
        run([compiler, "verify", source])
        snapshot.write_bytes(run([compiler, "emit-mir", "--package-source", source]))
        reference = run([checker, "--emit-proof-mir", snapshot])
        candidate = run([compiler, "emit-mir", "--proof", source])
        assert json.loads(candidate) == json.loads(reference)
        run([compiler, "run", source], 7)
        source.write_text(helper_source.replace("lhs -| rhs", "lhs * rhs"))
        run([compiler, "verify", source], 1, b"unproved inline law")

        add_source = """fn sum(a: u8, b: u8) -> u8 { a + b }

fn main() -> u8 {
  let total = sum(3, 4);
  assert { always total == 7 }
  total
}
"""
        source.write_text(add_source)
        run([compiler, "run", source], 7)
        source.write_text(add_source.replace("sum(3, 4)", "sum(255, 1)"))
        run([compiler, "verify", source], 1, b"unproved proof obligation")

        source.write_text(original.replace("import Combat", ""))
        run([compiler, "verify", source], 1, b"is not visible")


        record = """type Unit { hp: u8, limit: u8, }
fn main() -> u8 {
  let mut unit = Unit { hp: 10, limit: 9, };
  unit.hp = 5;
  assert { always unit.hp <= unit.limit }
  unit.hp
}
"""
        source.write_text(record)
        run([compiler, "verify", source])
        run([compiler, "build", "--lib", "-o", rejected, source],
            1, b"record proof packages require an executable entry point")
        assert not rejected.exists()
        run([compiler, "run", source], 5)
        snapshot.write_bytes(run([compiler, "emit-mir", "--package-source", source]))
        mir.write_bytes(run([compiler, "emit-mir", "--proof", source]))
        run([compiler, "build", "--validated-mir", mir, "-o", binary, source])
        check_point_entry(run, checker, snapshot, mir, binary, 5, b"exit status differs")
        artifact = json.loads(mir.read_bytes())
        assert artifact["sites"][0][1] == "le"
        artifact["sites"][0][0] = 0
        mir.write_text(json.dumps(artifact))
        run([compiler, "build", "--validated-mir", mir, "-o", rejected, source],
            1, b"record proof MIR differs")
        assert not rejected.exists()
        source.write_text(record.replace("unit.hp = 5", "unit.hp = 11"))
        run([compiler, "verify", source], 1, b"record operation or proof assertion failed")
        run([compiler, "build", "-o", rejected, source], 1, b"record operation or proof assertion failed")
        assert not rejected.exists()


        record_application = record.replace("fn main()", """law bounded(u: Unit) {
  when u.hp < u.limit
  always u.hp <= u.limit
}
fn main()""").replace("assert { always unit.hp <= unit.limit }", "apply bounded(unit);")
        source.write_text(record_application)
        run([compiler, "verify", source])
        run([compiler, "run", source], 5)

        source.write_text(record_application.replace("unit.hp = 5", "unit.hp = 9"))
        run([compiler, "build", "-o", rejected, source], 1, b"record operation or proof assertion failed")
        assert not rejected.exists()

        source.write_text(record_application.replace("always u.hp <= u.limit", "always u.hp == u.limit"))
        run([compiler, "verify", source], 1, b"unproved record law declaration")


        type_decl = "type Unit { hp: u8, limit: u8, }"
        record_law = """law bounded(u: Unit) {
  when u.hp < u.limit
  always u.hp <= u.limit
}"""
        imported_module = "pub " + type_decl + "\n" + "pub " + record_law
        (root / "Status.aethel").write_text(imported_module)
        imported_main = record_application.replace(type_decl, "import Status.{Unit}\nimport Status as Rules")
        imported_main = imported_main.replace(record_law, "").replace("apply bounded", "apply Rules.bounded")
        source.write_text(imported_main)
        run([compiler, "verify", source])
        run([compiler, "run", source], 5)

        source.write_text(imported_main.replace("import Status.{Unit}\nimport Status as Rules",
                                               "import Status.{Unit, bounded}").replace("Rules.bounded", "bounded"))
        run([compiler, "run", source], 5)

        source.write_text(imported_main.replace("import Status.{Unit}", type_decl).replace(
            type_decl + "\nimport Status as Rules", "import Status as Rules\n" + type_decl))
        run([compiler, "verify", source], 1, b"same module-qualified record type")

        source.write_text(imported_main)
        (root / "Status.aethel").write_text(imported_module.replace("pub law", "law"))
        run([compiler, "verify", source], 1, b"is not visible")

        trichotomy_source = """fn main() -> u8 {
  let a: u8 = 7;
  let b: u8 = 7;
  if a < b {
    1
  } else if a > b {
    2
  } else if a != b {
    unreachable
  } else {
    3
  }
}
"""
        source.write_text(trichotomy_source)
        run([compiler, "verify", source])
        run([compiler, "run", source], 3)

        checked_sub_source = """fn main() -> u8 {
  let hp: u8 = 10;
  let dmg: u8 = 3;
  if dmg <= hp {
    assert { always dmg <= hp }
    hp - dmg
  } else {
    0
  }
}
"""
        source.write_text(checked_sub_source)
        run([compiler, "verify", source])
        run([compiler, "run", source], 7)
        source.write_text("""fn main() -> u8 {
  let hp: u8 = 2;
  let dmg: u8 = 5;
  assert { always hp == 2 }
  hp - dmg
}
""")
        run([compiler, "verify", source], 1, b"unproved proof obligation")

        join_source = """fn main() -> u8 {
  let mut res: u8 = 8;
  let flag: u8 = 1;
  if flag == 0 {
    res = res + 2;
  } else {
    res = 9;
  }
  assert { always res <= 10 }
  if res > 10 {
    unreachable
  }
  res
}
"""
        source.write_text(join_source)
        run([compiler, "verify", source])
        run([compiler, "run", source], 9)

        buggy_unreachable_source = """fn classify(x: u8) -> u8 {
  if x <= 5 {
    if x >= 5 {
      unreachable
    } else {
      x
    }
  } else {
    x
  }
}
"""
        source.write_text(buggy_unreachable_source)
        run([compiler, "verify", source], 1, b"unreachable branch is reachable")
        run([compiler, "verify", source], 1, b"x = 5")
        run([compiler, "build", "-o", rejected, source], 1, b"unreachable branch is reachable")
        assert not rejected.exists()

        # Milestone 2: old(...) conservation, modular contract fn, recursive decreases fn, symbolic record
        old_source = """fn main() -> u8 {
  let mut x: u8 = 5;
  x = x + 3;
  assert { always x == old(x) + 3 }
  x
}
"""
        source.write_text(old_source)
        run([compiler, "verify", source])
        run([compiler, "run", source], 8)

        clamp_source = """fn clamp_add(a: u8, b: u8) -> u8
law {
  always result <= 30
} {
  let s: u8 = a +| b;
  if s > 30 {
    30
  } else {
    s
  }
}
fn main() -> u8 {
  let r: u8 = clamp_add(25, 10);
  assert { always r <= 30 }
  r
}
"""
        source.write_text(clamp_source)
        run([compiler, "verify", source])
        run([compiler, "run", source], 30)

        source.write_text(clamp_source.replace("if s > 30", "if s > 35"))
        run([compiler, "verify", source], 1, b"counterexample:")

        source.write_text(clamp_source.replace("a +| b", "a + b"))
        run([compiler, "verify", source], 1, b"counterexample:")

        checked_add_source = """fn checked_add(a: u8, b: u8) -> u8
law {
  when a + b <= 30
  always result <= 30
} {
  a + b
}
fn main() -> u8 {
  checked_add(25, 8)
}
"""
        source.write_text(checked_add_source)
        run([compiler, "verify", source], 1, b"unproved precondition")

        rec_source = """fn countdown(n: u8) -> u8
decreases n
law {
  always result == 0
} {
  if n == 0 {
    0
  } else {
    countdown(n - 1)
  }
}
fn main() -> u8 {
  let r: u8 = countdown(5);
  assert { always r == 0 }
  r
}
"""
        source.write_text(rec_source)
        run([compiler, "verify", source])
        run([compiler, "run", source], 0)

        source.write_text(rec_source.replace("countdown(n - 1)", "countdown(n)"))
        run([compiler, "verify", source], 1, b"unproved proof obligation")

        sym_rec_source = """type Unit { hp: u8, max_hp: u8, }
fn main() -> u8 {
  let mut unit = Unit { hp: 10, max_hp: 10, };
  unit.hp = unit.hp -| 3;
  if unit.hp > old(unit.hp) {
    unreachable
  }
  assert { always unit.hp <= unit.max_hp }
  unit.hp
}
"""
        source.write_text(sym_rec_source)
        run([compiler, "verify", source])
        run([compiler, "run", source], 7)

        while_source = """fn main() -> u8 {
  let mut i: u8 = 5;
  while i > 0 invariant { always i <= 5 } decreases i {
    i = i - 1;
  }
  if i != 0 {
    unreachable
  }
  i
}
"""
        source.write_text(while_source)
        run([compiler, "verify", source])
        run([compiler, "run", source], 0)

        for_source = """fn main() -> u8 {
  let mut acc: u32 = 0;
  for i in 0..4 invariant { always acc <= 4 } {
    acc = 4;
  }
  assert { always acc <= 4 }
  if acc > 4 {
    unreachable
  }
  0
}
"""
        source.write_text(for_source)
        run([compiler, "verify", source])
        run([compiler, "run", source], 0)

        source.write_text(while_source.replace("invariant { always i <= 5 }", "invariant { always i == 5 }"))
        run([compiler, "verify", source], 1, b"unproved while loop invariant preservation")

        source.write_text(while_source.replace("i = i - 1;", "i = i;"))
        run([compiler, "verify", source], 1, b"unproved while loop measure decrease")

        source.write_text(while_source.replace("if i != 0 {", "if i == 0 {"))
        run([compiler, "verify", source], 1, b"unreachable branch is reachable")

        safe_get_source = """fn safe_get(arr: [u8], i: u32, fallback: u8) -> u8
law {
  when forall k in 0..arr.len => arr[k] < 256
  always i < arr.len || result == fallback
} {
  if i < arr.len {
    arr[i]
  } else {
    fallback
  }
}
"""
        source.write_text(safe_get_source)
        run([compiler, "verify", source])

        bad_get_source = """fn bad_get(arr: [u8], i: u32) -> u8
law {
  always result <= 255
} {
  arr[i]
}
"""
        source.write_text(bad_get_source)
        run([compiler, "verify", source], 1, b"counterexample:")

        off_by_one_source = """fn off_by_one(arr: [u8]) -> u8
law {
  always result <= 255
} {
  arr[arr.len]
}
"""
        source.write_text(off_by_one_source)
        run([compiler, "verify", source], 1, b"counterexample:")

        write_disjoint_source = """fn write_disjoint(arr: [mut u8], i: u32, j: u32, v: u8) -> u8
law {
  always result <= 255
} {
  if i < arr.len && j < arr.len && i != j {
    let prev = arr[j];
    arr[i] = v;
    assert { always arr[i] == v }
    assert { always arr[j] == prev }
    if arr[j] != prev {
      unreachable
    }
    v
  } else {
    0
  }
}
"""
        source.write_text(write_disjoint_source)
        run([compiler, "verify", source])

        source.write_text(write_disjoint_source.replace("&& i != j", ""))
        run([compiler, "verify", source], 1, b"unproved assertion")

        find_index_source = """fn find_index(arr: [u8], target: u8) -> u32
law {
  when arr.len < 4294967296
  always result <= arr.len
  always forall k in 0..result => arr[k] != target
} {
  for i in 0..arr.len invariant { always forall k in 0..i => arr[k] != target } {
    if arr[i] == target {
      return i;
    }
  }
  arr.len
}
"""
        source.write_text(find_index_source)
        run([compiler, "verify", source])

        source.write_text(find_index_source.replace("if arr[i] == target {\n      return i;\n    }", ""))
        run([compiler, "verify", source], 1, b"unproved for loop invariant preservation")

        # Exercise the collection MIR fallback with both an array-backed
        # range and a checked array read. This isolates lowering from the
        # stronger accumulator and mutation invariants below.
        collection_loop_source = """fn main() -> u8 {
  let data = [1, 2, 3];
  for i in 0..data.len invariant { always i <= data.len } {
  }
  if data[0] == 1 { 0 } else { 1 }
}
"""
        source.write_text(collection_loop_source)
        run([compiler, "verify", source])
        run([compiler, "build", "-o", binary, source])
        run([binary], 0)
        run([compiler, "run", source], 0)

        # A nonzero collection result must survive specialization. Change only
        # the linked immediate to exercise the independent machine check.
        source.write_text(collection_loop_source.replace("{ 0 } else", "{ 19 } else"))
        snapshot.write_bytes(run([compiler, "emit-mir", "--package-source", source]))
        mir.write_bytes(run([checker, "--emit-proof-mir", snapshot]))
        run([compiler, "build", "--validated-mir", mir, "-o", binary, source])
        run([binary], 19)
        check_point_entry(run, checker, snapshot, mir, binary, 19)

        read_only_loop_source = """fn main() -> u8 {
  let data = [1, 2, 3];
  for i in 0..data.len invariant { always i <= data.len } {
    if data[i] > 3 { return 1; }
  }
  0
}
"""
        source.write_text(read_only_loop_source)
        run([compiler, "verify", source])
        run([compiler, "build", "-o", binary, source])
        run([binary], 0)

        collection_while_source = """fn main() -> u8 {
  let data = [1, 2, 3];
  let mut i: u32 = 0;
  while i < data.len invariant { always i <= data.len } decreases data.len - i {
    i = i + 1;
  }
  if data[2] == 3 { 0 } else { 1 }
}
"""
        source.write_text(collection_while_source)
        run([compiler, "verify", source])
        run([compiler, "build", "-o", binary, source])
        run([binary], 0)
        run([compiler, "run", source], 0)

        collection_mul_source = """fn main() -> u8 {
  let data = [40, 10, 25];
  let i: u32 = 1;
  let doubled = i * 2;
  assert { always doubled == 2 }
  if doubled == 2 { 0 } else { 1 }
}
"""
        source.write_text(collection_mul_source)
        run([compiler, "verify", source])
        run([compiler, "build", "-o", binary, source])
        run([binary], 0)
        run([compiler, "run", source], 0)

        # Fixed width arithmetic must agree between the source law checker,
        # proof MIR lowering, and the native executable.
        fixed_width_arithmetic = """fn main() -> u8 {
  let high: u8 = 255;
  let one: u8 = 1;
  let two: u8 = 2;
  let wrapped_add = high +% one;
  let wrapped_sub = 0 -% one;
  let wrapped_mul = high *% two;
  let saturated_mul = high *| two;
  let mask = wrapped_mul ^ 250;
  let shifted = one << two;
  assert { always wrapped_add == 0 }
  assert { always wrapped_sub == 255 }
  assert { always wrapped_mul == 254 }
  assert { always saturated_mul == 255 }
  assert { always mask == 4 }
  assert { always shifted == 4 }
  0
}
"""
        source.write_text(fixed_width_arithmetic)
        run([compiler, "verify", source])
        run([compiler, "build", "-o", binary, source])
        run([binary], 0)
        run([compiler, "run", source], 0)

        # The proof emitter stores scalar values in u64, so wrapping and
        # saturating operations at the carrier width must avoid an ordinary
        # overflowing u64 intermediate.
        source.write_text("""fn main() -> u8 {
  let high: u64 = 18446744073709551615;
  let one: u64 = 1;
  let two: u64 = 2;
  let wrapped_add = high +% one;
  let wrapped_sub = 0 -% one;
  let saturated_add = high +| one;
  let wrapped_mul = high *% two;
  let saturated_mul = high *| two;
  assert { always wrapped_add == 0 }
  assert { always wrapped_sub == 18446744073709551615 }
  assert { always saturated_add == 18446744073709551615 }
  assert { always wrapped_mul == 18446744073709551614 }
  assert { always saturated_mul == 18446744073709551615 }
  0
}
""")
        run([compiler, "verify", source])
        run([compiler, "build", "-o", binary, source])
        run([binary], 0)
        run([compiler, "run", source], 0)

        # The checked operators reject overflow and division by zero.
        source.write_text("""fn main() -> u8 {
  let high: u8 = 255;
  let one: u8 = 1;
  let invalid: u8 = high * one + 1;
  0
}
""")
        run([compiler, "verify", source], 1, b"potential integer overflow")
        source.write_text("""fn main() -> u8 {
  let one: u8 = 1;
  let zero: u8 = 0;
  let invalid = one / zero;
  invalid
}
""")
        run([compiler, "verify", source], 1, b"divisor whose range includes 0")

        # Exercise the default collection-proof MIR fallback in `build`/`run`.
        # This source is intentionally collection-shaped while its runtime
        # result stays simple, so the Zig scalar emitter must defer to Lean.
        collection_main = """fn main() -> u8 {
  let mut data = [40, 10, 25];
  data[0] = 31;
  assert { always data[0] == 31 }
  if data[0] == 31 { 0 } else { 1 }
}
"""
        source.write_text(collection_main)
        run([compiler, "verify", source])
        run([compiler, "build", "-o", binary, source])
        run([binary], 0)
        run([compiler, "run", source], 0)

        # Collection syntax in an earlier helper must route the whole entry
        # module through the collection MIR fallback even when main is scalar.
        helper_only_collection = """fn array_helper() -> u8
law {
  always result == 0
} {
  let values = [0];
  if values[0] == 0 { 0 } else { 1 }
}

fn main() -> u8 {
  let value = array_helper();
  value
}
"""
        source.write_text(helper_only_collection)
        run([compiler, "verify", source])
        run([compiler, "build", "-o", binary, source])
        run([binary], 0)
        run([compiler, "run", source], 0)

        # User-supplied MIR remains a candidate and must still match Lean's
        # canonical artifact; default fallback must not bless tampering.
        snapshot.write_bytes(run([compiler, "emit-mir", "--package-source", source]))
        mir.write_bytes(run([checker, "--emit-proof-mir", snapshot]))
        artifact = json.loads(mir.read_bytes())
        assert artifact["flow"][0:2] == ["call", "array_helper"]
        main_binding = artifact["flow"][-1]
        while main_binding[0] == "bounds":
            main_binding = main_binding[-1]
        assert main_binding[0] == "bind"
        ret_node = main_binding[-1]
        while ret_node[0] == "bounds":
            ret_node = ret_node[-1]
        assert ret_node[0] == "return"
        ret_node[0] = "tampered"
        mir.write_text(json.dumps(artifact, separators=(",", ":"), sort_keys=True))
        run([compiler, "build", "--validated-mir", mir, "-o", rejected, source],
            1, b"proof MIR differs")
        assert not rejected.exists()

        order_pair_source = """fn order_pair(arr: [mut u8], i: u32, j: u32) -> u8
law {
  always perm(arr, old(arr))
} {
  if i < arr.len && j < arr.len {
    if arr[i] > arr[j] {
      swap(arr, i, j);
    }
    assert { always arr[i] <= arr[j] }
    0
  } else {
    1
  }
}
"""
        source.write_text(order_pair_source)
        run([compiler, "verify", source])

        source.write_text(order_pair_source.replace("swap(arr, i, j);", "arr[i] = arr[j];"))
        run([compiler, "verify", source], 1, b"unproved")

        bad_swap_source = """fn bad_swap(arr: [mut u8], i: u32, j: u32) -> u8
law {
  always perm(arr, old(arr))
} {
  swap(arr, i, j);
  0
}
"""
        source.write_text(bad_swap_source)
        run([compiler, "verify", source], 1, b"counterexample:")

        # End-to-end collection algorithms: each program is verified and run
        # natively, then a semantic mutation is rejected by source verification.
        clamp_helper = """fn clamp_all(arr: [mut u8], limit: u8) -> u8
law {
  always forall k in 0..arr.len => arr[k] <= limit
} {
  for i in 0..arr.len invariant { always forall k in 0..i => arr[k] <= limit } {
    if arr[i] > limit { arr[i] = limit; }
  }
  0
}
"""
        clamp_all = clamp_helper + """

fn main() -> u8 {
  let mut arr = [40, 10, 25];
  let limit = 25;
  clamp_all(arr, limit);
  if arr[0] > limit || arr[1] > limit || arr[2] > limit { 1 } else { 0 }
}
"""
        source.write_text(clamp_all)
        run([compiler, "verify", source])
        run([compiler, "run", "--extended", source], 0)
        source.write_text(clamp_helper.replace("arr[i] = limit", "arr[i] = limit + 1"))
        run([compiler, "verify", source], 1, b"unproved")

        count_helper = """fn count_above(arr: [u8], threshold: u8) -> u32
law {
  when arr.len < 4294967296
  always result <= arr.len
} {
  let mut count: u32 = 0;
  for i in 0..arr.len invariant { always count <= i } {
    if arr[i] > threshold {
      assert { always count + 1 <= arr.len }
      count = count + 1;
    }
  }
  count
}
"""
        count_above = count_helper + """

fn main() -> u8 {
  let arr = [40, 10, 25];
  let count = count_above(arr, 20);
  if count == 2 { 0 } else { 1 }
}
"""
        source.write_text(count_above)
        run([compiler, "verify", source])
        run([compiler, "run", source], 0)
        source.write_text(count_helper.replace("count = count + 1", "count = count + 2"))
        run([compiler, "verify", source], 1, b"unproved")

        search_helper = """fn bounded_search(arr: [u8], target: u8) -> u32
law {
  when arr.len < 4294967296
  always result <= arr.len
} {
  let mut lo: u32 = 0;
  let mut hi: u32 = arr.len;
  while lo < hi invariant {
    always lo <= hi && hi <= arr.len && hi < 4294967296 && lo < 4294967296
  } decreases hi {
    if arr[hi - 1] == target { lo = hi - 1; }
    hi = hi - 1;
  }
  lo
}
"""
        bounded_search = search_helper + """

fn main() -> u8 {
  let arr = [40, 10, 25];
  let found = bounded_search(arr, 10);
  if found == 1 { 0 } else { 1 }
}
"""
        source.write_text(bounded_search)
        run([compiler, "verify", source])
        run([compiler, "run", source], 0)
        source.write_text(search_helper.replace("hi = hi - 1", "hi = hi"))
        run([compiler, "verify", source], 1, b"unproved")
        source.write_text(search_helper.replace("arr[hi - 1] == target", "arr[hi] == target"))
        run([compiler, "verify", source], 1, b"unproved")

        bubble_helper = """fn bubble_pass(arr: [mut u8]) -> u8
law {
  always perm(arr, old(arr))
} {
  for i in 0..(arr.len - 1) invariant { always perm(arr, old(arr)) } {
    if arr[i] > arr[i + 1] { swap(arr, i, i + 1); }
  }
  0
}
"""
        bubble_pass = bubble_helper + """

fn main() -> u8 {
  let mut arr = [40, 10, 25];
  bubble_pass(arr);
  if arr[0] == 10 && arr[1] == 25 && arr[2] == 40 { 0 } else { 1 }
}
"""
        source.write_text(bubble_pass)
        run([compiler, "verify", source])
        run([compiler, "run", source], 0)
        source.write_text(bubble_helper.replace("swap(arr, i, i + 1)", "arr[i] = arr[i + 1]"))
        run([compiler, "verify", source], 1, b"unproved")

        # Contract composition verifies each helper independently, checks
        # preconditions at calls, and lowers the admitted modular call nodes.
        composed = """fn clamp_all(arr: [mut u8], limit: u8) -> u8
law {
  always forall k in 0..arr.len => arr[k] <= limit
} {
  for i in 0..arr.len invariant { always forall k in 0..i => arr[k] <= limit } {
    if arr[i] > limit { arr[i] = limit; }
  }
  0
}

fn bubble_pass(arr: [mut u8]) -> u8
law {
  always perm(arr, old(arr))
} {
  for i in 0..(arr.len - 1) invariant { always perm(arr, old(arr)) } {
    if arr[i] > arr[i + 1] { swap(arr, i, i + 1); }
  }
  0
}

fn find_index(arr: [u8], target: u8) -> u32
law {
  when target > 0 && arr.len < 4294967296
  always result <= arr.len
  always forall k in 0..result => arr[k] != target
} {
  for i in 0..arr.len invariant { always forall k in 0..i => arr[k] != target } {
    if arr[i] == target {
      return i;
    }
  }
  arr.len
}

fn main() -> u8 {
  let mut data = [40, 10, 25];
  clamp_all(data, 25);
  assert { always forall k in 0..data.len => data[k] <= 25 }
  bubble_pass(data);
  let found = find_index(data, 10);
  assert { always forall k in 0..found => data[k] != 10 }
  if found <= data.len { 0 } else { 1 }
}
"""
        source.write_text(composed)
        run([compiler, "verify", source])
        run([compiler, "run", "--extended", source], 0)

        source.write_text(composed.replace(
            "0..found => data[k] != 10", "0..(found + 1) => data[k] != 10"
        ))
        run([compiler, "verify", source], 1, b"unproved")

        source.write_text(composed.replace("return i;", "return i + 1;"))
        run([compiler, "verify", source], 1, b"unproved")

        while_return_source = """fn while_return(limit: u32) -> u32
law {
  when limit > 0
  always result < limit
} {
  let mut i: u32 = 0;
  while i < limit invariant { always i <= limit } decreases limit - i {
    return i;
  }
  0
}
fn main() -> u32 { while_return(3) }
"""
        source.write_text(while_return_source)
        run([compiler, "verify", source])

        source.write_text(while_return_source.replace("return i;", "return i + 1;"))
        run([compiler, "verify", source], 1, b"unproved function postcondition")

        source.write_text(composed.replace("find_index(data, 10)", "find_index(data, 0)"))
        run([compiler, "verify", source], 1, b"unproved call precondition")

        # A certified finite descent example is checked by Lean and then
        # lowered from the canonical MIR when the Zig scalar emitter declines it.
        descent_source = Path(__file__).resolve().parents[1] / "examples" / "finite_descent" / "main.aethel"
        descent_binary = root / "collatz"
        run([compiler, "verify", descent_source])
        run([compiler, "build", "--extended", "-o", descent_binary, descent_source])
        run([descent_binary], 0)


if __name__ == "__main__":
    main()

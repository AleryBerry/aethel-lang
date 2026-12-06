"""Exercise proof-source admission and native erasure through the CLI."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def run(args, expected=0, diagnostic=None):
    result = subprocess.run(args, capture_output=True)
    assert result.returncode == expected, (args, result.returncode, result.stdout, result.stderr)
    if diagnostic is not None:
        assert diagnostic in result.stderr, result.stderr
    return result.stdout


def main():
    compiler, checker = map(Path, sys.argv[1:])
    fixture = Path(__file__).resolve().parents[1] / "examples" / "point_laws"
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        for file in fixture.glob("*.aethel"):
            shutil.copyfile(file, root / file.name)
        source = root / "main.aethel"
        original = source.read_text()
        binary = root / "test-app"
        snapshot = root / "source.json"
        mir = root / "proof.mir"

        run([compiler, "verify", source])
        run([compiler, "verify", "--no-lean", source], 2, b"require Lean")
        snapshot.write_bytes(run([compiler, "emit-mir", "--package-source", source]))
        reference = run([checker, "--emit-proof-mir", snapshot])
        mir.write_bytes(run([compiler, "emit-mir", "--proof", source]))
        assert json.loads(mir.read_bytes()) == json.loads(reference)
        generated = run([checker, "--lower-proof-mir", snapshot, mir])
        assert b"assert" not in generated and b"damage_never_heals" not in generated
        run([compiler, "build", "--validated-mir", mir, "-o", binary, source])
        run([binary], 7)
        run([compiler, "run", source], 7)

        artifact = json.loads(mir.read_bytes())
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
        run([compiler, "verify", source], 1, b"unsupported law operator")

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
        run([compiler, "run", source], 5)
        artifact = json.loads(run([compiler, "emit-mir", "--proof", source]))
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


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""End-to-end regression for typed expression companion proof generation."""

import argparse
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
LEAN_ROOT = ROOT / "aethel-lean"


def run(command, *, cwd=ROOT, expected=0):
    result = subprocess.run(command, cwd=cwd, text=True, capture_output=True)
    if result.returncode != expected:
        raise AssertionError(
            f"command {command!r} returned {result.returncode}, expected {expected}\n"
            f"stdout:\n{result.stdout}\nstderr:\n{result.stderr}"
        )
    return result.stdout + result.stderr


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    checker = args.checker.resolve()

    with tempfile.TemporaryDirectory(prefix="aethel-typed-companion-") as temp:
        work = Path(temp)
        source = work / "double_not.aethel"
        companion = work / "DoubleNotProof.lean"
        source.write_text(
            "fn same(x: bool) -> bool law { always result == x } { !!x }\n"
        )
        generated = run([str(checker), "--emit-typed-law-goals", str(source)])
        if "theorem typed_law_0" not in generated:
            raise AssertionError("the unresolved typed law did not produce a goal")
        if (
            "FromTypedSource" not in generated
            or "consumeTypedFunctionEvidence" not in generated
            or "unexpected proof dependency" not in generated
        ):
            raise AssertionError("generated proof is missing source binding or axiom audit")
        candidate = generated.replace(
            "  done\n",
            "  intro env hvalid\n  exact Aethel.Laws.TypedExpression.Expr.eval_boolNot_involutive (.variable .bool \"x\") env\n",
            1,
        )
        if candidate == generated:
            raise AssertionError("could not find generated typed proof placeholder")
        companion.write_text(candidate)
        driver = work / "TypedDriver.lean"
        checked = run([str(checker), "--typed-proof-driver", str(source), str(companion)])
        driver.write_text(checked)
        result = run(["lake", "env", "lean", "--run", str(driver)], cwd=LEAN_ROOT)
        if "[PROVED] Typed companion proofs verified" not in result:
            raise AssertionError("typed proof driver did not report successful admission")

        changed_source = work / "changed.aethel"
        changed_source.write_text(
            "fn same(x: bool) -> bool law { always result == x } { !!x }\n\n"
        )
        stale_driver = work / "StaleDriver.lean"
        stale_driver.write_text(
            run([str(checker), "--typed-proof-driver", str(changed_source), str(companion)])
        )
        stale_result = run(
            ["lake", "env", "lean", "--run", str(stale_driver)], cwd=LEAN_ROOT, expected=1
        )
        if "rfl" not in stale_result and "type mismatch" not in stale_result:
            raise AssertionError("source-indexed typed evidence was reusable for a changed snapshot")

        theorem_line = next(line for line in candidate.splitlines() if line.startswith("theorem typed_law_0 :"))
        theorem_type = theorem_line.split(" := by", 1)[0].split(" : ", 1)[1]
        untrusted = candidate.replace(
            "theorem typed_law_0 :",
            f"axiom untrusted_typed_law : {theorem_type}\n\ntheorem typed_law_0 :",
            1,
        ).replace(
            " := by\n  constructor\n  intro env hvalid\n  exact Aethel.Laws.TypedExpression.Expr.eval_boolNot_involutive (.variable .bool \"x\") env",
            " := by\n  exact untrusted_typed_law",
            1,
        )
        companion.write_text(untrusted)
        audit_driver = work / "AxiomDriver.lean"
        audit_driver.write_text(
            run([str(checker), "--typed-proof-driver", str(source), str(companion)])
        )
        audit = run(["lake", "env", "lean", "--run", str(audit_driver)], cwd=LEAN_ROOT, expected=1)
        if "unexpected proof dependency" not in audit:
            raise AssertionError("transitive axiom audit did not reject an untrusted proof")

        # Exercise the serialized AST forms that can occur in typed source.
        # Each candidate deliberately uses `rfl`; Lean must reject the false
        # equality after successfully elaborating the regenerated AST.
        serialization_fixtures = {
            "integer": "fn bad() -> u8 law { always result == 4 } { 5 }\n",
            "option": "fn bad() -> Option(u8) law { always result == Some(1) } { Some(2) }\n",
            "result": "fn bad() -> Result(u8, bool) law { always result == Ok(1) } { Err(true) }\n",
            "record": "type Pair { left: u8, right: bool, } fn bad() -> Pair law { always result == { left: 1, right: true } } { { right: false, left: 2 } }\n",
            "array": "fn bad() -> Array(u8) law { always result == [1, 2] } { [2, 1] }\n",
        }
        for label, fixture_source in serialization_fixtures.items():
            fixture = work / f"serialize_{label}.aethel"
            fixture.write_text(fixture_source)
            emitted = run([str(checker), "--emit-typed-law-goals", str(fixture)])
            if "theorem typed_law_0" not in emitted:
                raise AssertionError(f"{label} expression did not produce a typed law goal")
            deliberately_false = emitted.replace("  done\n", "  intro env hvalid\n  rfl\n", 1)
            fixture_proof = work / f"Serialize{label.title()}Proof.lean"
            fixture_proof.write_text(deliberately_false)
            fixture_driver = run(
                [str(checker), "--typed-proof-driver", str(fixture), str(fixture_proof)]
            )
            driver_path = work / f"Serialize{label.title()}Driver.lean"
            driver_path.write_text(fixture_driver)
            rejected = run(
                ["lake", "env", "lean", "--run", str(driver_path)],
                cwd=LEAN_ROOT,
                expected=1,
            )
            if "rfl" not in rejected or "unexpected token" in rejected or "unknown constant" in rejected:
                raise AssertionError(f"{label} AST serialization failed before checking the false proof")

        empty_source = work / "empty.aethel"
        empty_source.write_text("\n")
        run([str(checker), "--emit-typed-law-goals", str(empty_source)], expected=1)

        incomplete = work / "IncompleteProof.lean"
        incomplete.write_text("import Aethel.Laws.TypedCompanion\n")
        incomplete_driver = work / "IncompleteDriver.lean"
        incomplete_driver.write_text(
            run([str(checker), "--typed-proof-driver", str(source), str(incomplete)])
        )
        run(
            ["lake", "env", "lean", "--run", str(incomplete_driver)],
            cwd=LEAN_ROOT,
            expected=1,
        )

        false_source = work / "false.aethel"
        false_companion = work / "FalseProof.lean"
        false_source.write_text(
            "fn bad(x: bool) -> bool law { always result == !x } { x }\n"
        )
        false_goal = run([str(checker), "--emit-typed-law-goals", str(false_source)])
        if "theorem typed_law_0" not in false_goal:
            raise AssertionError("false typed law did not produce a proof obligation")
        false_companion.write_text(
            false_goal.replace(
                "  done\n",
                "  intro env hvalid\n  rfl\n",
                1,
            )
        )
        false_driver = work / "FalseDriver.lean"
        false_driver.write_text(
            run([str(checker), "--typed-proof-driver", str(false_source), str(false_companion)])
        )
        run(["lake", "env", "lean", "--run", str(false_driver)], cwd=LEAN_ROOT, expected=1)

    print("typed companion proof generation and rejection checks passed")


if __name__ == "__main__":
    main()

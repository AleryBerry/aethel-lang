#!/usr/bin/env python3
"""CLI coverage for typed source admission and companion proofs."""

import argparse
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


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
    parser.add_argument("aethel", type=Path)
    args = parser.parse_args()
    aethel = args.aethel.resolve()

    with tempfile.TemporaryDirectory(prefix="aethel-typed-cli-") as temp:
        work = Path(temp)
        source = work / "same.aethel"
        source.write_text("fn same(x: bool) -> bool law { always result == x } { x }\n")

        automatic = run([str(aethel), "verify", "--typed", str(source)])
        if "[PROVED] Typed proof source verified" not in automatic:
            raise AssertionError("automatic typed verification did not report Lean admission")

        case_sources = (
            "fn isSome(x: Option(i8)) -> bool law { always result == case x { Some(_) -> true None -> false } } { case x { Some(_) -> true None -> false } }\n",
            "fn isOk(x: Result(i8, bool)) -> bool law { always result == case x { Ok(_) -> true Err(_) -> false } } { case x { Ok(_) -> true Err(_) -> false } }\n",
        )
        for index, case_source in enumerate(case_sources):
            case_path = work / f"case_{index}.aethel"
            case_path.write_text(case_source)
            case_output = run([str(aethel), "verify", "--typed", str(case_path)])
            if "[PROVED] Typed proof source verified" not in case_output:
                raise AssertionError(f"typed case {index} did not report Lean admission")

        imported_proofs_path = work / "ImportedProof.lean"
        imported_proofs_path.write_text("")
        imported = work / "Imported.aethel"
        imported.write_text("import Helper\nfn same(x: bool) -> bool { x }\n")
        (work / "Helper.aethel").write_text("pub fn helper() -> bool { true }\n")
        imported_auto = run(
            [str(aethel), "verify", "--typed", str(imported)],
            expected=2,
        )
        if "imported modules yet" not in imported_auto:
            raise AssertionError("automatic typed admission checked only the entry module")
        imported_goals = run(
            [str(aethel), "emit-law-goals", "--typed", str(imported)],
            expected=2,
        )
        if "imported modules yet" not in imported_goals:
            raise AssertionError("typed law goal emission checked only the entry module")
        imported_proofs = run(
            [str(aethel), "verify", "--typed", str(imported), "--proofs", str(imported_proofs_path)],
            expected=2,
        )
        if "imported modules yet" not in imported_proofs:
            raise AssertionError("typed proof driver accepted a source package it does not snapshot")

        law_source = work / "same_law.aethel"
        law_source.write_text("fn same(x: bool) -> bool law { always result == x } { !!x }\n")
        unresolved = run([str(aethel), "verify", "--typed", str(law_source)], expected=1)
        if "requires a semantic proof" not in unresolved:
            raise AssertionError("automatic typed verification hid an unresolved semantic law")
        goals = run([str(aethel), "emit-law-goals", "--typed", str(law_source)])
        if "theorem typed_law_0" not in goals:
            raise AssertionError("typed law goal emission omitted the source law")

        proofs = work / "SameProof.lean"
        proofs.write_text(
            goals.replace(
                "  done\n",
                "  intro env hvalid\n  exact Aethel.Laws.TypedExpression.Expr.eval_boolNot_involutive (.variable .bool \"x\") env\n",
                1,
            )
        )
        if proofs.read_text() == goals:
            raise AssertionError("could not fill generated typed proof goal")
        proof_result = run([str(aethel), "verify", "--typed", str(law_source), "--proofs", str(proofs)])
        if "[PROVED] Typed companion proofs verified" not in proof_result:
            raise AssertionError("explicit typed companion verification did not report admission")

        invalid = work / "InvalidProof.lean"
        invalid.write_text(proofs.read_text().replace(
            'exact Aethel.Laws.TypedExpression.Expr.eval_boolNot_involutive (.variable .bool "x") env',
            "rfl",
        ))
        failed = run(
            [str(aethel), "verify", "--typed", str(law_source), "--proofs", str(invalid)],
            expected=1,
        )
        if "typed companion proof verification failed" not in failed:
            raise AssertionError("failed typed companion did not report a hard failure")

        malformed = work / "Malformed.aethel"
        malformed.write_text("fn broken(x: bool) -> bool { x\n")
        run([str(aethel), "verify", "--typed", str(malformed)], expected=1)

    print("typed verification CLI checks passed")


if __name__ == "__main__":
    main()

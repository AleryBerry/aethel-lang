"""Exercise the source-bound storage checker with instrumented native binaries."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile


def main(compiler: Path, zig: Path, checker: Path) -> None:
    fixtures = Path(__file__).resolve().parents[1] / "tests" / "trait-comparison"
    with tempfile.TemporaryDirectory(prefix="aethel-container-storage-") as directory:
        generated, executable, trace = (
            Path(directory) / name for name in ("native.zig", "native", "trace.jsonl")
        )
        for name in ("native_map_trace", "native_set_trace"):
            source = fixtures / f"{name}.aethel"
            one_command = subprocess.run(
                [compiler, "verify", "--container-storage", source],
                capture_output=True, text=True, timeout=60
            )
            if (one_command.returncode, one_command.stdout, one_command.stderr) != (
                0, "container trace admitted\n", ""
            ):
                raise SystemExit(f"{name}: verification command failed: "
                                 f"{one_command.stdout}{one_command.stderr}")
            ordinary = subprocess.check_output([compiler, "emit-zig", source], timeout=30)
            if b"aethelTraceContainer" in ordinary:
                raise SystemExit(f"{name}: ordinary Zig output contains trace instrumentation")
            generated.write_bytes(subprocess.check_output(
                [compiler, "emit-zig", "--container-trace", source], timeout=30
            ))
            subprocess.run(
                [zig, "build-exe", "-fno-llvm", "-fno-lld",
                 f"-femit-bin={executable}", generated], check=True, timeout=60
            )
            captured = subprocess.check_output([executable], timeout=30)
            trace.write_bytes(captured)
            verify = [checker, "--source", source, trace]
            subprocess.run(verify, check=True, timeout=30)

            def expect_rejected(rows: list, defect: str) -> None:
                trace.write_text("".join(json.dumps(row) + "\n" for row in rows))
                result = subprocess.run(verify, capture_output=True, text=True, timeout=30)
                if result.returncode != 1 or "disagrees with source" not in result.stderr:
                    raise SystemExit(f"{name}: accepted {defect}: {result.stdout}{result.stderr}")

            rows = [json.loads(row) for row in captured.splitlines()]
            slots = rows[0]["snapshot"]["slots"]
            slots[0]["ctrl"] ^= 1
            expect_rejected(rows, "wrong control fingerprint")

            slots[0]["ctrl"] ^= 1
            slots[0], slots[-1] = slots[-1], slots[0]
            expect_rejected(rows, "an occupied slot behind an empty probe slot")
            print(f"{name}: native storage admitted and corrupt snapshots rejected")

        unsupported = Path(directory) / "unsupported.aethel"
        unsupported.write_text((fixtures / "native_map_trace.aethel").read_text()
                               .replace("map.insert(entries, 0, 37)", "map.put(entries, 0, 37)"))
        preflight = subprocess.run([compiler, "verify", "--container-storage", unsupported],
                                   capture_output=True, text=True, timeout=30)
        if preflight.returncode != 1 or "unsupported container trace operation" not in preflight.stderr:
            raise SystemExit(f"Unsupported source passed preflight: {preflight.stdout}{preflight.stderr}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("zig", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    main(args.compiler.resolve(), args.zig.resolve(), args.checker.resolve())

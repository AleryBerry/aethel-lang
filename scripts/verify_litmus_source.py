#!/usr/bin/env python3
"""Check complete source litmus programs against explicit semantic expectations."""

import argparse
import json
from pathlib import Path
import subprocess
import re

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "tests" / "litmus-source"
DOMAINS = (
    "aliasing-scopes", "branch-joins", "closures-captures", "collection-slices",
    "invalidation-generations", "termination-loops", "layout-packing",
    "ownership-moves", "returned-origins",
)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path,
                        default=ROOT / "aethel-lean/.lake/build/bin/aethel-check")
    parser.add_argument("--compiler", type=Path, help="also check production Zig frontend verdicts")
    parser.add_argument("--domain", choices=DOMAINS, help="run one domain during development")
    args = parser.parse_args()
    expected = json.loads((CORPUS / "expected.json").read_text())
    actual = {source.relative_to(CORPUS).as_posix() for source in CORPUS.rglob("*.aethel")}
    if expected.keys() != actual:
        raise SystemExit(f"Unlisted files: {sorted(actual - expected.keys())}; "
                         f"missing files: {sorted(expected.keys() - actual)}")
    if any(type(verdict) not in (int, str) for verdict in expected.values()):
        raise SystemExit("Each expected outcome must be an integer result or a rejection diagnostic.")
    domains = {Path(name).parts[0] for name in actual}
    if not domains.issubset(DOMAINS):
        raise SystemExit(f"Unknown domains: {sorted(domains - set(DOMAINS))}")
    standalone = sum(not (CORPUS / name).with_suffix(".model.json").is_file() for name in actual)
    if not args.domain and (standalone < 250 or domains != set(DOMAINS)):
        raise SystemExit(f"Full corpus needs at least 250 programs across nine domains. "
                         f"Found {standalone} standalone programs across {len(domains)} domains.")

    accepted = rejected = 0
    selected = (args.domain,) if args.domain else DOMAINS
    for domain in selected:
        cases = {name: verdict for name, verdict in expected.items() if name.startswith(domain + "/")}
        if {type(verdict) for verdict in cases.values()} != {int, str}:
            raise SystemExit(f"{domain} needs both a successful result and a rejection.")
        for name, verdict in sorted(cases.items()):
            packed = domain == "layout-packing"
            option = "--packed-source" if packed else "--source"
            source = CORPUS / name
            command = [str(args.checker.resolve()), option, str(source)]
            model = source.with_suffix(".model.json")
            if model.is_file():
                command.extend(["--model", str(model)])
            result = subprocess.run(
                command,
                capture_output=True, text=True, timeout=10,
            )
            if type(verdict) is int:
                pattern = (rf"Packed source verified \(\w+ result: {verdict}, bytes: \d+\)"
                           if packed else rf"Source verified \(u8 result: {verdict}\)")
                matched = (result.returncode == 0 and not result.stderr and
                           bool(re.fullmatch(pattern, result.stdout.strip())))
                accepted += matched
            else:
                prefix = "Packed source" if packed else "Source"
                diagnostic = result.stderr.removeprefix(f"{prefix} verification failed: ").split()
                matched = (result.returncode == 1 and not result.stdout and
                           bool(diagnostic) and diagnostic[0].endswith("." + verdict))
                rejected += matched
            if not matched:
                raise SystemExit(f"{name}: expected {verdict!r}, exit {result.returncode}\n"
                                 f"{result.stdout}{result.stderr}")
            if args.compiler:
                frontend = subprocess.run(
                    [str(args.compiler.resolve()), "check", str(source)],
                    capture_output=True, text=True, timeout=10,
                )
                if frontend.returncode != (0 if type(verdict) is int else 1):
                    raise SystemExit(
                        f"{name}: production frontend disagreed with the reference verdict\n"
                        f"{frontend.stdout}{frontend.stderr}"
                    )
    print(f"Source litmus passed: {accepted} results and {rejected} rejections.")
    if args.compiler:
        print(f"Production Zig frontend matched all {accepted + rejected} source litmus verdicts.")


if __name__ == "__main__":
    main()

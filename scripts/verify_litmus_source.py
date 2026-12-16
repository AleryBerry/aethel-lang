#!/usr/bin/env python3
"""Audit distinct source scenarios and check every variation against its semantic expectation."""

import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / "tests"
MANIFEST = TESTS / "litmus-source/scenarios.json"
DOMAINS = (
    "aliasing-scopes", "branch-joins", "closures-captures", "collection-slices",
    "invalidation-generations", "termination-loops", "layout-packing",
    "ownership-moves", "returned-origins", "reborrowing", "stale-facts", "core-types",
)
SUPPLEMENTARY = ("foreign-calls", "scoped-parallel")
# These standalone sequential layout examples also run in check_packed_sources.
PACKED = {
    "packed-source/packed_nibble_sibling.aethel": 10,
    "packed-source/shared_view_cannot_write.aethel": "syntax",
}


def unique_keys(items):
    result = {}
    for key, value in items:
        if key in result:
            raise SystemExit(f"Duplicate manifest or expectation key: {key}")
        result[key] = value
    return result


def expectations():
    expected = PACKED.copy()
    for corpus in ("litmus-source", "source-verification"):
        root = TESTS / corpus
        cases = json.loads((root / "expected.json").read_text(), object_pairs_hook=unique_keys)
        actual = {source.relative_to(root).as_posix() for source in root.rglob("*.aethel")}
        if cases.keys() != actual:
            raise SystemExit(f"{corpus}: unlisted files {sorted(actual - cases.keys())}, "
                             f"missing files {sorted(cases.keys() - actual)}")
        for name, verdict in cases.items():
            if type(verdict) is not int and not (isinstance(verdict, str) and verdict.isidentifier()):
                raise SystemExit(f"{name}: expected an integer result or rejection diagnostic")
            expected[f"{corpus}/{name}"] = verdict
    return expected


def audit(expected):
    # A scenario represents a semantic question. Its variations all run but
    # changes in numeric inputs, argument order or field names add no credit.
    manifest = json.loads(MANIFEST.read_text(), object_pairs_hook=unique_keys)
    if manifest.keys() != set(DOMAINS + SUPPLEMENTARY):
        raise SystemExit(f"Unexpected or missing domains: {manifest.keys() ^ set(DOMAINS + SUPPLEMENTARY)}")
    seen = set()
    scenarios = set()
    for domain, entries in manifest.items():
        verdicts = set()
        for key, entry in entries.items():
            if not key.isidentifier() or key in scenarios:
                raise SystemExit(f"Duplicate or invalid scenario ID: {key}")
            scenarios.add(key)
            purpose, programs = entry.get("purpose"), entry.get("programs")
            if not isinstance(purpose, str) or not purpose.strip() or not isinstance(programs, list) or not programs:
                raise SystemExit(f"{key}: supply a purpose and at least one source program")
            for name in programs:
                if name in seen or name not in expected:
                    raise SystemExit(f"{key}: repeated or unlisted program {name}")
                seen.add(name)
                source = TESTS / name
                text = re.sub(r"//.*", "", source.read_text())
                if not re.search(r"\bfn\s+main\s*\(", text):
                    raise SystemExit(f"{name}: expected a complete program")
                if bool(re.search(r"\bfork\s*\{", text)) != (domain == "scoped-parallel"):
                    raise SystemExit(f"{name}: fork programs belong in scoped-parallel")
                if source.with_suffix(".model.json").is_file() and domain not in SUPPLEMENTARY:
                    raise SystemExit(f"{name}: model-dependent program cannot count as standalone")
                verdicts.add(type(expected[name]))
        if verdicts != {int, str}:
            raise SystemExit(f"{domain} needs both a successful result and a rejection.")
    if seen != expected.keys():
        raise SystemExit(f"Missing scenario assignments: {sorted(expected.keys() - seen)}")
    count = sum(len(manifest[d]) for d in DOMAINS)
    if count < 250:
        raise SystemExit(f"Expected at least 250 distinct standalone scenarios, found {count}")
    print(f"Audited {count} standalone scenarios across {len(DOMAINS)} domains. "
          f"Supplementary scenarios: {len(manifest['foreign-calls'])} foreign, "
          f"{len(manifest['scoped-parallel'])} scoped parallel.")
    return manifest


def check(checker, compiler, name, verdict):
    source = TESTS / name
    packed = name in PACKED or name.startswith("litmus-source/layout-packing/")
    command = [checker, "--packed-source" if packed else "--source", source]
    model = source.with_suffix(".model.json")
    if model.is_file():
        command.extend(["--model", model])
    result = subprocess.run(command, capture_output=True, text=True, timeout=10)
    if type(verdict) is int:
        pattern = (rf"Packed source verified \(\w+ result: {verdict}, bytes: \d+\)"
                   if packed else rf"Source verified \(u8 result: {verdict}\)")
        matched = result.returncode == 0 and not result.stderr and re.fullmatch(pattern, result.stdout.strip())
    else:
        prefix = "Packed source" if packed else "Source"
        diagnostic = rf"{prefix} verification failed: Aethel\.SourceVerification\.Error\.{verdict}\b"
        matched = result.returncode == 1 and not result.stdout and re.match(diagnostic, result.stderr)
    if not matched:
        raise SystemExit(f"{name}: expected {verdict!r}, exit {result.returncode}\n"
                         f"{result.stdout}{result.stderr}")
    if compiler:
        frontend = subprocess.run([compiler, "check", source], capture_output=True, text=True, timeout=10)
        # 'check' sees the source signature only. Lean separately rejects the
        # model that writes through a shared argument of an otherwise valid call.
        source_ok = type(verdict) is int or (verdict == "rustTraceRejected" and model.is_file())
        if frontend.returncode != (0 if source_ok else 1):
            raise SystemExit(f"{name}: production frontend disagreed with the expected source verdict\n"
                             f"{frontend.stdout}{frontend.stderr}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path,
                        default=ROOT / "aethel-lean/.lake/build/bin/aethel-check")
    parser.add_argument("--compiler", type=Path, help="also check production Zig frontend verdicts")
    parser.add_argument("--domain", choices=DOMAINS + SUPPLEMENTARY, help="run one scenario domain")
    args = parser.parse_args()
    expected = expectations()
    manifest = audit(expected)
    accepted = rejected = 0
    selected = (args.domain,) if args.domain else DOMAINS + SUPPLEMENTARY
    for domain in selected:
        for key, entry in manifest[domain].items():
            for name in entry["programs"]:
                check(args.checker.resolve(), args.compiler and args.compiler.resolve(), name, expected[name])
                if type(expected[name]) is int:
                    accepted += 1
                else:
                    rejected += 1
    print(f"Source litmus passed: {accepted} results and {rejected} rejections.")
    if args.compiler:
        print(f"Production Zig frontend matched {accepted + rejected} source-only expectations.")


if __name__ == "__main__":
    main()

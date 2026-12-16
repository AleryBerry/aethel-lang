"""CLI regressions for typed admission, snapshot binding, and native execution."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / "aethel-zig/zig-out/bin/aethel").resolve()
POOL = ROOT / "examples/pool/main.aethel"
FOLLOW = ROOT / "benchmarks/rust_vs_aethel/entity_follow/follow.aethel"


def run(*args, reject=False):
    result = subprocess.run(args, capture_output=True, cwd=ROOT, timeout=120)
    if (result.returncode != 0) != reject:
        raise AssertionError((args, result.returncode, result.stdout, result.stderr))
    return result.stderr if reject else result.stdout


with tempfile.TemporaryDirectory() as work:
    tmp = Path(work)
    mir = tmp / "saved.json"
    executable = tmp / "native"
    for src, output in [(POOL, b""), (FOLLOW, b"checksum=36483632896\n")]:
        assert b"aethel.entity.v1" in run(CLI, "verify", src)
        data = run(CLI, "emit-mir", "--source", src)
        plan = json.loads(data)
        assert plan["format"] == "aethel.entity.v1"
        assert plan["operations"][-1]["args"][-1]["op"] == "dropPool"
        assert plan["snapshot"]["modules"][-1]["source"] == src.read_text()
        run(CLI, "build", src, "-o", executable)
        assert run(executable) == output
        assert run(CLI, "run", src) == output
        mir.write_bytes(data)
        assert run(CLI, "run", src, "--validated-mir", mir, "-O", "fast") == output

        for old, new in [
            (b"aethel.entity.v1", b"aethel.entity.v2"),
            (b'"op":"spawn"', b'"op":"despawn"'),
            (b'"op":"dropPool"', b'"op":"dropVec"'),
            (b'"ty":"@Agent"', b'"ty":"@Position"'),
            (b'"op":"project"', b'"op":"lookup"'),
            (b"Fixed-capacity", b"Altered-capacity"),
        ]:
            changed = data.replace(old, new, 1)
            assert changed != data
            mir.write_bytes(changed)
            assert b"does not match" in run(CLI, "build", src, "--validated-mir", mir, reject=True)

    # Preserving the module name and every operation still changes package identity.
    revised = tmp / FOLLOW.name
    revised.write_text(FOLLOW.read_text() + "\n// source revision\n")
    mir.write_bytes(data)
    assert b"does not match" in run(CLI, "build", revised, "--validated-mir", mir, reject=True)

    # A different trip count and label exercise lowering beyond the original programs.
    revised.write_text(FOLLOW.read_text().replace("0..256", "0..1").replace('"checksum="', '"total="'))
    assert run(CLI, "run", revised) == b"total=142514191\n"

    for before, after in [
        ("players.position.x[target]", "players.position.absent[target]"),
        ("ids[i - 1]", "ids[players]"),
        ("let mut players:", "let players:"),
        ("Some(ids[i - 1])", "Some(i)"),
        ("0..256", "256..0"),
        ('"checksum="', '"{d}="'),
    ]:
        revised.write_text(FOLLOW.read_text().replace(before, after))
        run(CLI, "build", revised, reject=True)
print("Entity MIR CLI regressions passed")

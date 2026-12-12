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
        assert main_binding[0] == "bind"
        assert main_binding[-1][0] == "return"
        main_binding[-1][0] = "tampered"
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
        run([compiler, "run", source], 0)
        source.write_text(clamp_helper.replace("arr[i] = limit", "arr[i] = limit + 1"))
        run([compiler, "verify", source], 1, b"unproved")

        count_helper = """fn count_above(arr: [u8], threshold: u8) -> u32
law {
  always result <= arr.len
} {
  let mut count: u32 = 0;
  for i in 0..arr.len invariant { always count <= i } {
    if arr[i] > threshold { count = count + 1; }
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
        source.write_text(count_helper.replace("count + 1", "count + 2"))
        run([compiler, "verify", source], 1, b"unproved")

        search_helper = """fn bounded_search(arr: [u8], target: u8) -> u32
law {
  always result <= arr.len
} {
  let mut lo: u32 = 0;
  let mut hi: u32 = arr.len;
  while lo < hi invariant { always lo <= hi && hi <= arr.len } decreases hi {
    if arr[hi - 1] == target { lo = hi - 1; }
    hi = hi - 1;
  }
  lo
}
"""
        bounded_search = search_helper + """

fn main() -> u8 {
  let arr = [40, 10, 25];
  let result = bounded_search(arr, 10);
  if result == 1 { 0 } else { 1 }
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
  when target > 0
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
        run([compiler, "run", source], 0)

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


if __name__ == "__main__":
    main()

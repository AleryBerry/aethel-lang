import Aethel.Laws.TypedExpression

namespace Aethel.Laws.TypedExpressionTests

open Aethel.Laws.TypedValues
open Aethel.Laws.TypedExpression
open Aethel.PointPackage

private def admits (source : String) : Bool :=
  match (⟨"typed", source⟩ : Source).admitTypedFunctions with
  | .ok [_] => true
  | _ => false

private def rejects (source : String) : Bool :=
  match (⟨"typed", source⟩ : Source).admitTypedFunctions with
  | .error _ => true
  | _ => false

/-! Positive source cases cover scalar and recursive logical values. -/
#guard admits "fn same(x: bool) -> bool law { always result == x } { x }"
#guard admits "fn constant() -> i257 law { always result == 123456789012345678901234567890 } { 123456789012345678901234567890 }"
#guard admits "fn constant() -> bool law { always result == true } { true }"
#guard rejects "fn constant() -> f32 law { always result == bits 1065353216 } { bits 1065353216 }"
#guard admits "fn same(x: i129) -> i129 law { always result == x } { x }"
#guard admits "fn add() -> u257 law { always result == 123456789012345678901234567890 + 1 } { 123456789012345678901234567890 + 1 }"
#guard rejects "fn same(x: f32) -> f32 law { always result == x } { x }"
#guard admits "type Packet { code: u257, flag: Option(Result(bool, bool)), } fn same(x: Packet) -> Packet law { always result == x } { x }"
#guard admits "fn same(x: Array(Option(i129))) -> Array(Option(i129)) law { always result == x } { x }"
#guard admits "fn same(x: Slice(Result(i32, u129))) -> Slice(Result(i32, u129)) law { always result == x } { x }"
#guard admits "fn wrap(x: i129) -> Option(i129) law { always result == Some(x) } { Some(x) }"
#guard admits "fn keep(x: Result(Option(i129), bool)) -> Result(Option(i129), bool) law { always result == x } { x }"
#guard admits "type Inner { enabled: bool, } type Outer { id: u8, inner: Inner, } fn make() -> Outer law { always result == { id: 7, inner: { enabled: true } } } { { inner: { enabled: true }, id: 7 } }"
#guard rejects "type Point { x: u8, y: u8, } fn bad() -> Point law { always result == { x: 1, y: 3 } } { { x: 1, x: 2, y: 3 } }"
#guard rejects "type Point { x: u8, y: u8, } fn bad() -> Point law { always result == { x: 1, y: 3 } } { { x: 1, y: 3, z: 4 } }"
#guard admits "fn values() -> Array(u8) law { always result == [1, 2, 3] } { [1, 2, 3] }"
#guard admits "type Point { x: u8, y: bool, } fn x(point: Point) -> u8 law { always result == point.x } { point.x }"
#guard rejects "type First { x: u8, } type Second { x: u8, } fn x(point: First) -> u8 law { always result == point.x } { point.x }"

/-! Named counterexamples: source type mismatches, out-of-range arbitrary
integer literals, unsupported executable forms, and laws that disagree with
the body are rejected by the typed admission path. -/
#guard rejects "fn bad(x: bool) -> i129 law { always result == x } { x }"
#guard rejects "fn bad(x: u8) -> u8 law { always result == 0 } { x }"
#guard rejects "fn bad(x: u8) -> u8 law { always result == 256 } { 256 }"
#guard rejects "fn bad() -> f32 law { always result == bits 4294967296 } { bits 4294967296 }"
#guard rejects "fn bad(x: u8) -> u8 law { always result == x + 1 } { x + 1 }"
#guard rejects "fn bad() -> u8 law { always result == 255 + 1 } { 255 + 1 }"
#guard rejects "fn bad(x: f32) -> bool law { always result == true } { x }"
#guard rejects "fn bad(x: u8) -> Option(Result(f32, u8)) law { always result == None } { None }"
#guard rejects "type Point { x: u8, y: bool, } fn bad(point: Point) -> u8 law { always result == point.y } { point.y }"

private def runsNestedConstructor : Bool :=
  match (⟨"typed", "fn wrap(x: i129) -> Option(i129) law { always result == Some(x) } { Some(x) }"⟩ : Source).admitTypedFunctions with
  | .ok [function] =>
    let env : Environment := [⟨"x", .integer (.signed ⟨129, by decide, by decide⟩),
      .integer (.signed ⟨129, by decide, by decide⟩) 123⟩]
    match function.run env with
    | some result =>
      match result.val with
      | .some (.integer kind number) => kind == .signed ⟨129, by decide, by decide⟩ && number == 123
      | _ => false
    | none => false
  | _ => false

#guard runsNestedConstructor

private def runsArbitraryAddition : Bool :=
  match (⟨"typed", "fn add() -> u257 law { always result == 123456789012345678901234567890 + 1 } { 123456789012345678901234567890 + 1 }"⟩ : Source).admitTypedFunctions with
  | .ok [function] =>
    let kind := IntegerType.unsigned ⟨257, by decide, by decide⟩
    match function.run [] with
    | some result =>
      match result.val with
      | .integer actual number => actual == kind && number == 123456789012345678901234567891
      | _ => false
    | none => false
  | _ => false

#guard runsArbitraryAddition

private def rejectsIllTypedEnvironment : Bool :=
  match (⟨"typed", "fn same(x: u8) -> u8 law { always result == x } { x }"⟩ : Source).admitTypedFunctions with
  | .ok [function] =>
    function.run [⟨"x", .integer (.unsigned .w8), .integer (.unsigned .w8) 256⟩] |>.isNone
  | _ => false

#guard rejectsIllTypedEnvironment

private def packageEntryAdmission : Bool :=
  let snapshot : Snapshot := ⟨1, "main", [⟨"main",
    "fn id(x: Option(i257)) -> Option(i257) law { always result == x } { x }"⟩]⟩
  let checked : CheckedSnapshot := ⟨snapshot, rfl, by decide, by simp [snapshot], []⟩
  match checked.admitTypedEntry with
  | .ok [_] => true
  | _ => false

#guard packageEntryAdmission

private def runsNamedProjection : Bool :=
  match (⟨"typed", "type Point { x: u8, y: bool, } fn get(point: Point) -> u8 law { always result == point.x } { point.x }"⟩ : Source).admitTypedFunctions with
  | .ok [function] =>
    let pointType := Ty.record [.integer (.unsigned .w8), .bool]
    let environment : Environment := [⟨"point", pointType,
      .record [.integer (.unsigned .w8) 41, .bool true]⟩]
    match function.run environment with
    | some ⟨.integer _ 41, _⟩ => true
    | _ => false
  | _ => false

#guard runsNamedProjection

private def runsNestedRecordLiteral : Bool :=
  match (⟨"typed", "type Inner { enabled: bool, } type Outer { id: u8, inner: Inner, } fn make() -> Outer law { always result == { id: 7, inner: { enabled: true } } } { { inner: { enabled: true }, id: 7 } }"⟩ : Source).admitTypedFunctions with
  | .ok [function] =>
    match function.run [] with
    | some ⟨.record [.integer _ 7, .record [.bool true]], _⟩ => true
    | _ => false
  | _ => false

#guard runsNestedRecordLiteral

private def runsArrayLiteral : Bool :=
  match (⟨"typed", "fn values() -> Array(bool) law { always result == [true, false] } { [true, false] }"⟩ : Source).admitTypedFunctions with
  | .ok [function] =>
    match function.run [] with
    | some ⟨.array [.bool true, .bool false], _⟩ => true
    | _ => false
  | _ => false

#guard runsArrayLiteral

end Aethel.Laws.TypedExpressionTests

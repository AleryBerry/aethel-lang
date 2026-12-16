import Aethel.Laws.PointRecords
import Aethel.Laws.PointPackage

namespace Aethel.PointRecords

open SourceVerification PointPackage

structure Site where
  afterWrites : Nat
  left : FieldPath
  right : FieldPath
  operation : PointLaws.Comparison

private def parseSite (writes : Nat) : List String → Except String Site
  | ["always", a, ".", x, "==", b, ".", y] => .ok ⟨writes, ⟨a,x⟩, ⟨b,y⟩, .eq⟩
  | ["always", a, ".", x, "<=", b, ".", y] => .ok ⟨writes, ⟨a,x⟩, ⟨b,y⟩, .le⟩
  | ["always", a, ".", x, "<", b, ".", y] => .ok ⟨writes, ⟨a,x⟩, ⟨b,y⟩, .lt⟩
  | ["never", a, ".", x, "==", b, ".", y] => .ok ⟨writes, ⟨a,x⟩, ⟨b,y⟩, .ne⟩
  | _ => .error "record assertion expects one direct field comparison"

private def applicationSites (package : CheckedSnapshot) (recordModule record : String) (writes : Nat)
    (qualifier : Option String) (name actual : String) : Except String (List Site) := do
  let law ← package.resolveLaw package.snapshot.entry qualifier name
  let ["(", formal, ":", ty, ")"] := law.parameters |
    throw "expected a law with one record parameter"
  unless record == ty && law.moduleKey == recordModule do
    throw "record law parameter must name the same module-qualified record type"
  let clauses := law.clauses.filter (· != ";")
  let (premises, conclusion) ← match clauses with
    | "when" :: body => do
      let guard := body.takeWhile (fun t => t != "always" && t != "never")
      let premise ← parseSite writes ("always" :: guard)
      let goal ← parseSite writes (body.drop guard.length)
      pure ([premise], goal)
    | _ => pure ([], ← parseSite writes clauses)
  let sites := premises ++ [conclusion]
  unless sites.all (fun s => s.left.root == formal && s.right.root == formal) do
    throw "record law must compare fields of its declared parameter"
  let fields := (sites.flatMap (fun s => [s.left.field, s.right.field])).eraseDups
  let symbolic := fun s : Site => s.operation.symbolic
    (.var (fields.idxOf s.left.field)) (.var (fields.idxOf s.right.field))
  unless PointLaws.provePoint (premises.map symbolic) (symbolic conclusion) do
    throw "unproved record law declaration"
  return sites.map (fun s =>
    { s with left := ⟨actual, s.left.field⟩, right := ⟨actual, s.right.field⟩ })

private def stripLaws : Nat → List String → Except String (List String)
  | _, [] => .ok []
  | 0, _ => .error "record declaration budget exhausted"
  | fuel + 1, "pub" :: "law" :: name :: rest => stripLaws fuel ("law" :: name :: rest)
  | fuel + 1, "law" :: _ :: rest =>
    let body := (rest.dropWhile (· != "{")).drop 1
    match body.dropWhile (· != "}") with
    | "}" :: tail => stripLaws fuel tail
    | _ => .error "unterminated record law"
  | fuel + 1, tok :: tail => return tok :: (← stripLaws fuel tail)

private def applicationName (path : List String) : Except String (Option String × String) := do
  let parts := path.filter (· != ".")
  unless path == parts.intersperse "." do throw "malformed record law path"
  let name :: qualifier := parts.reverse | throw "expected a record law name"
  return (if qualifier.isEmpty then none else some (String.intercalate "." qualifier.reverse), name)

/-- Scan only the body after the record initializer. A proof site can occur
    between literal field assignments or immediately before the final field. -/
private def scanBody (package : CheckedSnapshot) (recordModule record : String) : Nat → Nat → List String → Except String (List String × List Site)
  | 0, _, _ => .error "record assertion parser budget exhausted"
  | fuel + 1, writes, "assert" :: "{" :: rest => do
    let clause := rest.takeWhile (· != "}")
    let "}" :: tail := rest.dropWhile (· != "}") | throw "unterminated record assertion"
    let site ← parseSite writes (if clause.getLast? == some ";" then clause.dropLast else clause)
    let (body, sites) ← scanBody package recordModule record fuel writes (if tail.head? == some ";" then tail.drop 1 else tail)
    return (body, site :: sites)
  | fuel + 1, writes, "apply" :: input => do
    let (qualifier, name) ← applicationName (input.takeWhile (· != "("))
    let "(" :: actual :: ")" :: rest := input.dropWhile (· != "(") |
      throw "record law application requires a single record local"
    let application ← applicationSites package recordModule record writes qualifier name actual
    let tail := if rest.head? == some ";" then rest.drop 1 else rest
    let (body, sites) ← scanBody package recordModule record fuel writes tail
    return (body, application ++ sites)
  | fuel + 1, writes, root :: "." :: field :: "=" :: value :: ";" :: tail => do
    unless value.toNat?.isSome do throw "record proof writes require a byte literal"
    let (body, sites) ← scanBody package recordModule record fuel (writes + 1) tail
    return (root :: "." :: field :: "=" :: value :: ";" :: body, sites)
  | _ + 1, _, [root, ".", field, "}"] => .ok ([root, ".", field, "}"], [])
  | _, _, _ => .error "expected a record field write, assertion, or result"

private def exportedRecord (source : PointPackage.Source) (name : String) : Except String (List String) := do
  let (_, body) ← source.imports
  let "pub" :: "type" :: declared :: "{" :: tail := body |
    throw "imported record module must start with an exported record declaration"
  unless declared == name do throw "imported record name mismatch"
  let fields := tail.takeWhile (· != "}")
  unless (tail.dropWhile (· != "}")).head? == some "}" do throw "unterminated imported record declaration"
  return ["type", name, "{"] ++ fields ++ ["}"]

private def splitSource (package : CheckedSnapshot) (tokens : List String) : Except String (String × List Site) := do
  let declaration ← stripLaws (tokens.length + 1) (tokens.takeWhile (· != "fn"))
  let "fn" :: "main" :: "(" :: ")" :: "->" :: "u8" :: "{" ::
     "let" :: "mut" :: root :: "=" :: record :: "{" :: rest := tokens.dropWhile (· != "fn") |
    throw "expected a closed byte-record main with a mutable initializer"
  let fields := rest.takeWhile (· != "}")
  let "}" :: ";" :: body := rest.dropWhile (· != "}") | throw "expected ';' after record initializer"
  let (recordModule, declaration) ← if !declaration.isEmpty then
      pure (package.snapshot.entry, declaration)
    else do
      let some caller := package.snapshot.find package.snapshot.entry | throw "missing record entry"
      let keys ← caller.candidates none record
      let [key] := keys.filter (· != caller.key) | throw "record type requires a unique selective import"
      let some imported := package.snapshot.find key | throw "missing record type module"
      pure (key, ← exportedRecord imported record)
  let (erased, sites) ← scanBody package recordModule record (body.length + 1) 0 body
  if sites.isEmpty then throw "expected a record assertion"
  let header := ["fn","main","(",")","->","u8","{","let","mut",root,"=",record,"{"] ++ fields ++ ["}",";"]
  return (String.intercalate " " (declaration ++ header ++ erased), sites)

private def insertSites {input : String} (verified : Verified input) :
    Nat → Nat → Operations → List Site →
      Except String (RecordFlow verified.mir verified.source.currentRoot)
  | 0, _, _, _ => .error "record proof flow budget exhausted"
  | fuel + 1, writes, ops, site :: rest =>
    if site.afterWrites == writes then do
      let bound ← (bindComparison verified site.operation site.left site.right).mapError
        (fun _ => "invalid record assertion field")
      return .assertion bound .current .current (← insertSites verified fuel writes ops rest)
    else
      match ops with
      | .assign target value next =>
        return .write target value (← insertSites verified fuel (writes + 1) next (site :: rest))
      | _ => .error "record assertion does not match an admitted operation boundary"
  | fuel + 1, writes, .assign target value next, [] => do
    return .write target value (← insertSites verified fuel (writes + 1) next [])
  | _ + 1, _, .done, [] => .ok .done
  | _, _, _, _ => .error "unsupported runtime operation in record proof flow"

def eraseRecordSource (package : CheckedSnapshot) : Except String (String × List Site) := do
  let some source := package.snapshot.find package.snapshot.entry | throw "missing record proof entry"
  let (_, tokens) ← source.imports
  splitSource package tokens

def checkRecordSource (package : CheckedSnapshot) : Except String (SourceMIR × List Site) := do
  let (erased, sites) ← eraseRecordSource package
  let verified ← (verify erased).mapError (fun err => s!"record source rejected: {repr err}")
  let flow ← insertSites verified (erased.length + sites.length + 1) 0 verified.mir.body sites
  let _ ← checkRecordFlow verified flow
  return (verified.mir, sites)

open Lean in
def recordProofMIR (package : CheckedSnapshot) : Except String (SourceMIR × Json) := do
  let (mir, sites) ← checkRecordSource package
  let observations := sites.map fun site =>
    let op := match site.operation with
      | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le"
    Json.arr #[toJson site.afterWrites, toJson op, toJson site.left.root, toJson site.left.field,
      toJson site.right.root, toJson site.right.field]
  return (mir, Json.mkObj [("format", toJson "aethel-record-proof-mir"),
    ("version", toJson (1 : Nat)), ("source", toJson package.snapshot),
    ("recordMIR", toJson mir), ("sites", .arr observations.toArray)])

open Lean in
def validateRecordProofMIR (package : CheckedSnapshot) (candidate : String) : Except String SourceMIR := do
  let (mir, expected) ← recordProofMIR package
  let parsed ← Json.parse candidate
  unless parsed.compress == expected.compress do
    throw "record proof MIR differs from the checked source, operations, or assertion sites"
  return mir

end Aethel.PointRecords

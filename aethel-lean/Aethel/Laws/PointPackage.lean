import Aethel.Laws.PointLaws
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser
import Aethel.Source.SourceSyntax

namespace Aethel.PointPackage

open Lean

/-- Each source is kept separate so resolution uses the containing file's imports. -/
structure Source where
  key : String
  source : String
  deriving FromJson, ToJson, BEq, Repr

structure Snapshot where
  version : Nat
  entry : String
  modules : List Source
  deriving FromJson, ToJson, BEq, Repr

def Snapshot.find (snapshot : Snapshot) (key : String) : Option Source :=
  snapshot.modules.find? (·.key == key)

structure CheckedSnapshot where
  snapshot : Snapshot
  currentVersion : snapshot.version = 1
  uniqueKeys : (snapshot.modules.map Source.key).Nodup
  hasEntry : snapshot.entry ∈ snapshot.modules.map Source.key
  /-- Kernel-checked companions are provided in memory. JSON can never supply proofs. -/
  evidence : List {d : PointLaws.Declaration // d.Valid}

/-- This decodes the transport envelope. Admission also needs to check imports
    and elaborate the source and MIR. -/
def decode (input : String) : Except String CheckedSnapshot := do
  let snapshot : Snapshot ← fromJson? (← Json.parse input)
  let keys := snapshot.modules.map Source.key
  if version : snapshot.version = 1 then
    if keys.any String.isEmpty then throw "empty proof package module key"
    if unique : keys.Nodup then
      if entry : snapshot.entry ∈ keys then
        return ⟨snapshot, version, unique, entry, []⟩
      else throw "missing proof package entry module"
    else throw "duplicate proof package module key"
  else throw "unsupported proof package snapshot version"

inductive Import where
  | qualified (key qualifier : String)
  | selective (key : String) (members : List String)
  deriving BEq, Repr

private def identifier (name : String) : Bool :=
  name.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    name.toList.all (fun c => c.isAlphanum || c == '_')

private def pathToken (token : String) : Bool :=
  (token.splitOn "/").all identifier

private def modulePath : Nat → List String → List String → Except String (List String × List String)
  | 0, _, _ => .error "module path exceeds parser budget"
  | fuel + 1, parts, sep :: name :: rest =>
    if (sep == "." || sep == "/") && pathToken name then
      modulePath fuel (name :: parts) rest
    else .ok (parts.reverse, sep :: name :: rest)
  | _ + 1, parts, rest => .ok (parts.reverse, rest)

private def importedMembers : Nat → List String → Except String (List String × List String)
  | 0, _ => .error "import members exceed parser budget"
  | _ + 1, "}" :: rest => .ok ([], rest)
  | fuel + 1, name :: "," :: rest => do
    unless identifier name do throw "invalid imported member"
    let (members, tail) ← importedMembers fuel rest
    return (name :: members, tail)
  | _ + 1, name :: "}" :: rest =>
    if identifier name then .ok ([name], rest) else .error "invalid imported member"
  | _, _ => .error "expected imported members and closing brace"

private def parseImport (input : List String) : Except String (Import × List String) := do
  let name :: rest := input | throw "expected imported module"
  unless pathToken name do throw "invalid imported module"
  let (path, tail) ← modulePath (rest.length + 1) [name] rest
  let key := String.intercalate "/" path
  match tail with
  | "." :: "{" :: members =>
    let (names, rest) ← importedMembers (members.length + 1) members
    if names.isEmpty then throw "empty selective import"
    return (.selective key names, rest)
  | "as" :: alias :: rest =>
    unless identifier alias do throw "invalid module alias"
    return (.qualified key alias, rest)
  | "as" :: _ => throw "expected module alias"
  | _ => return (.qualified key (String.intercalate "." (key.splitOn "/")), tail)

private def parseImports : Nat → List String → Except String (List Import × List String)
  | 0, _ => .error "imports exceed parser budget"
  | fuel + 1, "import" :: rest => do
    let (item, tail) ← parseImport rest
    let (items, body) ← parseImports fuel (if tail.head? == some ";" then tail.drop 1 else tail)
    return (item :: items, body)
  | _ + 1, body => .ok ([], body)

private def emitProofToken (word : List Char) (rest : List String) : List String :=
  if word.isEmpty then rest else String.ofList word.reverse :: rest

private def tokenizeProof : List Char → List Char → List String
  | [], word => emitProofToken word []
  | '/' :: '/' :: chars, word =>
    emitProofToken word (tokenizeProof (chars.dropWhile (· != '\n')) [])
  | '-' :: '>' :: chars, word => emitProofToken word ("->" :: tokenizeProof chars [])
  | '-' :: '|' :: chars, word => emitProofToken word ("-|" :: tokenizeProof chars [])
  | '+' :: '|' :: chars, word => emitProofToken word ("+|" :: tokenizeProof chars [])
  | '*' :: '|' :: chars, word => emitProofToken word ("*|" :: tokenizeProof chars [])
  | '-' :: '%' :: chars, word => emitProofToken word ("-%" :: tokenizeProof chars [])
  | '+' :: '%' :: chars, word => emitProofToken word ("+%" :: tokenizeProof chars [])
  | '*' :: '%' :: chars, word => emitProofToken word ("*%" :: tokenizeProof chars [])
  | '<' :: '<' :: chars, word => emitProofToken word ("<<" :: tokenizeProof chars [])
  | '>' :: '>' :: chars, word => emitProofToken word (">>" :: tokenizeProof chars [])
  | '=' :: '=' :: chars, word => emitProofToken word ("==" :: tokenizeProof chars [])
  | '!' :: '=' :: chars, word => emitProofToken word ("!=" :: tokenizeProof chars [])
  | '<' :: '=' :: chars, word => emitProofToken word ("<=" :: tokenizeProof chars [])
  | '>' :: '=' :: chars, word => emitProofToken word (">=" :: tokenizeProof chars [])
  | '&' :: '&' :: chars, word => emitProofToken word ("&&" :: tokenizeProof chars [])
  | '|' :: '|' :: chars, word => emitProofToken word ("||" :: tokenizeProof chars [])
  | '~' :: '>' :: chars, word => emitProofToken word ("~>" :: tokenizeProof chars [])
  | '=' :: '>' :: chars, word => emitProofToken word ("=>" :: tokenizeProof chars [])
  | '.' :: '.' :: chars, word => emitProofToken word (".." :: tokenizeProof chars [])
  | c :: chars, word =>
    if c.isWhitespace then
      emitProofToken word (tokenizeProof chars [])
    else if "{}[]().,:=;<>+-*!/%&|^".contains c then
      emitProofToken word (String.singleton c :: tokenizeProof chars [])
    else
      tokenizeProof chars (c :: word)
termination_by chars _ => chars.length
decreasing_by
  all_goals simp_wf <;> try omega
  exact Nat.lt_of_le_of_lt (List.dropWhile_sublist _).length_le (by omega)

def proofTokens (input : String) : List String :=
  tokenizeProof input.toList []

/-- Derive visibility from the caller's own source. The remaining tokens
    are passed to source elaboration. -/
def Source.imports (src : Source) : Except String (List Import × List String) :=
  let input := proofTokens src.source
  parseImports (input.length + 1) input

def Import.exposes (item : Import) (qualifier : Option String) (member : String) : Option String :=
  match item, qualifier with
  | .qualified key visible, some requested =>
    if visible == requested then some key else none
  | .selective key members, none =>
    if members.contains member then some key else none
  | _, _ => none

/-- Only the caller and its direct imports are candidates. A source
    elaborator must still check that the requested law exists and is public. -/
def Source.candidates (caller : Source) (qualifier : Option String) (member : String) :
    Except String (List String) := do
  let (imports, _) ← caller.imports
  let external := imports.filterMap (fun item => item.exposes qualifier member)
  return (if qualifier.isNone then caller.key :: external else external).eraseDups

structure LawSource where
  moduleKey : String
  name : String
  exported : Bool
  parameters : List String
  clauses : List String
  deriving BEq, Repr

private def parseLawSource (key : String) (exported : Bool) (name : String)
    (rest : List String) : Except String (LawSource × List String) := do
  unless identifier name do throw "invalid law name"
  let parameters := rest.takeWhile (· != "{")
  let "{" :: body := rest.dropWhile (· != "{") | throw "expected law clause block"
  let clauses := body.takeWhile (· != "}")
  let "}" :: tail := body.dropWhile (· != "}") | throw "unterminated law clause block"
  if clauses.contains "{" then throw "nested blocks in named laws are unsupported"
  return (⟨key, name, exported, parameters, clauses⟩, tail)

private def collectLaws (key : String) : Nat → Nat → List String → Except String (List LawSource)
  | _, _, [] => .ok []
  | 0, _, _ => .error "law declaration scan exceeds parser budget"
  | fuel + 1, 0, "pub" :: "law" :: name :: rest => do
    let (law, tail) ← parseLawSource key true name rest
    return law :: (← collectLaws key fuel 0 tail)
  | fuel + 1, 0, "law" :: "{" :: rest => collectLaws key fuel 1 rest
  | fuel + 1, 0, "law" :: name :: rest => do
    let (law, tail) ← parseLawSource key false name rest
    return law :: (← collectLaws key fuel 0 tail)
  | fuel + 1, depth, "{" :: rest => collectLaws key fuel (depth + 1) rest
  | fuel + 1, depth, "}" :: rest => collectLaws key fuel (depth - 1) rest
  | fuel + 1, depth, _ :: rest => collectLaws key fuel depth rest

def Source.laws (src : Source) : Except String (List LawSource) := do
  let (_, body) ← src.imports
  collectLaws src.key (body.length + 1) 0 body

/-- Look up a declaration in the original source for each visible candidate.
    A snapshot entry alone does not grant visibility. -/
def CheckedSnapshot.resolveLaw (checked : CheckedSnapshot) (callerKey : String)
    (qualifier : Option String) (name : String) : Except String LawSource := do
  let some caller := checked.snapshot.find callerKey | throw "unknown law caller module"
  let keys ← caller.candidates qualifier name
  let mut found := []
  for key in keys do
    let some source := checked.snapshot.find key | throw s!"missing imported module '{key}'"
    let laws ← source.laws
    for law in laws do
      if law.name == name && (key == caller.key || law.exported) then
        found := law :: found
  match found with
  | [law] => return law
  | [] => throw s!"law '{name}' is not visible from '{callerKey}'"
  | _ => throw s!"ambiguous law '{name}' in '{callerKey}'"

private def exampleSource : Source :=
  ⟨"main", "import Combat as C; import geometry/vec2.{law_a, law_b}; fn main() {}"⟩


private def hasCandidates (qualifier : Option String) (member : String) (expected : List String) : Bool :=
  match exampleSource.candidates qualifier member with
  | .ok actual => actual == expected
  | .error _ => false

#guard hasCandidates (some "C") "damage" ["Combat"]
#guard hasCandidates (some "Combat") "damage" []
#guard hasCandidates none "law_a" ["main", "geometry/vec2"]
#guard hasCandidates none "unimported" ["main"]

private def resolveExample (source : String) (qualifier : Option String) (law : String) : Bool :=
  let snapshot : Snapshot := ⟨1, "main", [
    ⟨"Combat", "pub law damage(hp: u32) { always hp <= hp } law secret() { always true }"⟩,
    ⟨"Backup", "pub law damage(hp: u32) { always hp <= hp }"⟩,
    ⟨"main", source⟩]⟩
  let checked : CheckedSnapshot := ⟨snapshot, rfl, by change (["Combat", "Backup", "main"] : List String).Nodup; decide,
    by change "main" ∈ (["Combat", "Backup", "main"] : List String); decide, []⟩
  match checked.resolveLaw "main" qualifier law with
  | .ok found => found.moduleKey == "Combat" && found.name == law
  | .error _ => false

#guard resolveExample "import Combat as C" (some "C") "damage"
#guard resolveExample "import Combat.{damage}" none "damage"
#guard !resolveExample "fn main() {}" (some "Combat") "damage"
#guard !resolveExample "import Combat" (some "Combat") "secret"
#guard !resolveExample "import Combat.{damage}; import Backup.{damage}" none "damage"

end Aethel.PointPackage

import Aethel.Source.ContainerTrace
import Aethel.Source.SourceSyntax

namespace Aethel.ContainerTrace

open Lean Aethel.StdContainers

private def byte (token : String) : Except String Nat := do
  let some value := token.toNat? | throw "expected a byte literal"
  if value < 256 then return value else throw "byte literal out of range"

private def operations (kind : ContainerKind) (ns root : String) :
    Nat → List String → Except String (List (Operation Nat Nat))
  | _, ["0", "}"] => .ok []
  | budget + 1, "let" :: "_" :: "=" :: q :: "." :: method :: "(" :: receiver :: ","
      :: key :: tail => do
    unless q == ns && receiver == root do throw "unexpected container receiver"
    let k ← byte key
    let (op, rest) : Operation Nat Nat × List String ← match kind, method, tail with
      | .map, "insert", "," :: value :: ")" :: ";" :: rest =>
        (byte value).map fun v => (.insert k v, rest)
      | .set, "insert", ")" :: ";" :: rest => pure (.insert k 0, rest)
      | .map, "get", ")" :: ";" :: rest => pure (.lookup k, rest)
      | .set, "contains", ")" :: ";" :: rest => pure (.lookup k, rest)
      | _, "remove", ")" :: ";" :: rest => pure (.remove k, rest)
      | _, _, _ => throw "unsupported container trace operation"
    return op :: (← operations kind ns root budget rest)
  | _, _ => .error "expected a literal container operation or final 0"

def elaborateContainer (source : String) : Except String Program := do
  let "import" :: moduleName :: "as" :: ns :: ";" :: "import" :: "std/cmp" :: "as" ::
    cmp :: ";" :: "fn" :: "main" :: "(" :: ")" :: "->" :: "u8" :: "{" ::
    "let" :: "mut" :: root :: ":" :: container :: "(" :: "u8" :: tail :=
    SourceVerification.tokens source | throw "expected a standalone byte Map or Set program"
  unless [ns, cmp, root].all (fun id => (SourceVerification.readName false [id]).isOk) &&
      ns != cmp && root != ns && root != cmp do throw "invalid trace binding names"
  let (kind, body) ← match moduleName, container, tail with
    | "std/map", "Map", "," :: "u8" :: ")" :: "=" :: q :: "." :: "new" :: "("
        :: ")" :: ";" :: body =>
      if q == ns then pure (.map, body) else throw "unexpected map constructor"
    | "std/set", "Set", ")" :: "=" :: q :: "." :: "new" :: "(" :: ")" :: ";" :: body =>
      if q == ns then pure (.set, body) else throw "unexpected set constructor"
    | _, _, _ => throw "expected a matching byte container constructor"
  return ⟨1, kind, 0, ← operations kind ns root body.length body⟩

structure Slot where
  ctrl : Nat
  key : Option Nat
  value : Option Nat
  deriving Repr, ToJson, FromJson

structure Snapshot where
  live : Nat
  used : Nat
  slots : List Slot
  deriving Repr, ToJson, FromJson

structure StorageArtifact where
  version : Nat
  observations : List (Option Nat)
  snapshots : List Snapshot
  deriving Repr, ToJson, FromJson

/-- The selected std/cmp byte instance hashes the widened key by wrapping multiplication. -/
def byteHash (key : Nat) : Nat := (key * 11400714819323198485) % (2 ^ 64)

private def validPath (slots : Array Slot) (home dest : Nat) : Bool :=
  let distance := (dest + slots.size - home) % slots.size
  (List.range distance).all fun offset =>
    slots[(home + offset) % slots.size]?.any (·.ctrl != 0)

private def slotValid (slots : Array Slot) (index : Nat) (slot : Slot) : Bool :=
  match slot.key, slot.value with
  | none, none => slot.ctrl ≤ 1
  | some key, some value =>
    let hash := byteHash key
    key < 256 && value < 256 && slot.ctrl == 128 + (hash / 2 ^ 57) % 128 &&
      validPath slots (hash % slots.size) index
  | _, _ => false

private def entries (snapshot : Snapshot) : List (Nat × Nat) :=
  snapshot.slots.filterMap fun slot => do return (← slot.key, ← slot.value)

def snapshotValid (snapshot : Snapshot) (table : FlatMap Nat Nat) : Bool :=
  let slots := snapshot.slots.toArray
  let capacity := slots.size
  let contents := entries snapshot
  let order := fun (x y : Nat × Nat) => decide (x.1 ≤ y.1)
  let used := (snapshot.slots.filter (·.ctrl != 0)).length
  snapshot.live == contents.length && snapshot.used == used &&
    (if capacity == 0 then used == 0 else
      capacity ≥ 8 && (capacity &&& (capacity - 1)) == 0 && used * 8 ≤ capacity * 7) &&
    snapshot.slots.zipIdx.all (fun (slot, index) => slotValid slots index slot) &&
    contents.mergeSort order == table.entries.mergeSort order

theorem snapshotContents_agree (snapshot : Snapshot) (table : FlatMap Nat Nat)
    (accepted : snapshotValid snapshot table = true) :
    (entries snapshot).Perm table.entries := by
  let order := fun (x y : Nat × Nat) => decide (x.1 ≤ y.1)
  have sorted : (entries snapshot).mergeSort order = table.entries.mergeSort order :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp accepted).2
  apply (List.mergeSort_perm (entries snapshot) order).symm.trans
  rw [sorted]
  exact List.mergeSort_perm _ _

/-- Linear probing can reach an admitted occupied slot without crossing an empty control byte. -/
theorem snapshotProbePath (snapshot : Snapshot) (table : FlatMap Nat Nat)
    (accepted : snapshotValid snapshot table = true) {slot : Slot} {index key value offset : Nat}
    (member : (slot, index) ∈ snapshot.slots.zipIdx)
    (hasKey : slot.key = some key) (hasValue : slot.value = some value)
    (before : offset < (index + snapshot.slots.length - byteHash key % snapshot.slots.length) %
      snapshot.slots.length) :
    ∃ prior, snapshot.slots.toArray[(byteHash key % snapshot.slots.length + offset) %
      snapshot.slots.length]? = some prior ∧ prior.ctrl ≠ 0 := by
  have allSlots := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  have valid := List.all_eq_true.mp allSlots (slot, index) member
  change slotValid snapshot.slots.toArray index slot = true at valid
  rw [slotValid, hasKey, hasValue] at valid
  have path := (Bool.and_eq_true_iff.mp valid).2
  unfold validPath at path
  have prior := List.all_eq_true.mp path offset (List.mem_range.mpr (by simpa using before))
  change (snapshot.slots.toArray[(byteHash key % snapshot.slots.length + offset) %
    snapshot.slots.length]?.any (·.ctrl != 0)) = true at prior
  cases found : snapshot.slots.toArray[(byteHash key % snapshot.slots.length + offset) %
      snapshot.slots.length]? with
  | none =>
    rw [found] at prior
    contradiction
  | some earlier =>
    rw [found] at prior
    exact ⟨earlier, rfl, by simpa using prior⟩

private def stepTable (table : FlatMap Nat Nat) (op : Operation Nat Nat) : FlatMap Nat Nat :=
  match op with
  | .insert key value => table.insert key value
  | .remove key => table.remove key
  | .lookup _ => table

/-- Each observation has one corresponding storage state after the operation. -/
inductive StorageAgrees : FlatMap Nat Nat → List (Operation Nat Nat) → List Snapshot → Prop
  | done : StorageAgrees table [] []
  | step (checked : snapshotValid snapshot (stepTable table op) = true)
      (contents : (entries snapshot).Perm (stepTable table op).entries)
      (rest : StorageAgrees (stepTable table op) ops snapshots) :
      StorageAgrees table (op :: ops) (snapshot :: snapshots)

private def checkStates (table : FlatMap Nat Nat) :
    (ops : List (Operation Nat Nat)) → (snapshots : List Snapshot) →
      Option (PLift (StorageAgrees table ops snapshots))
  | [], [] => some ⟨.done⟩
  | op :: ops, snapshot :: snapshots => do
    let state := stepTable table op
    if ok : snapshotValid snapshot state then
      let tail ← checkStates state ops snapshots
      return ⟨.step ok (snapshotContents_agree snapshot state ok) tail.down⟩
    else none
  | _, _ => none

structure SourceStorageAdmission (source : String) (artifact : StorageArtifact) where
  program : Program
  sourceChecked : elaborateContainer source = .ok program
  observationsChecked : Admitted program ⟨artifact.version, artifact.observations⟩
  storageChecked : StorageAgrees FlatMap.empty program.operations artifact.snapshots

def checkSourceStorage (source : String) (artifact : StorageArtifact) :
    Option (SourceStorageAdmission source artifact) := do
  match checked : elaborateContainer source with
  | .error _ => none
  | .ok program =>
    let observations ← certifyTrace program ⟨artifact.version, artifact.observations⟩
    let storage ← checkStates FlatMap.empty program.operations artifact.snapshots
    return ⟨program, checked, observations.down, storage.down⟩

def checkSourceStorageText (source text : String) : Except String Unit := do
  let artifact : StorageArtifact ← (Json.parse text).bind fromJson?
  let some _ := checkSourceStorage source artifact
    | throw "container trace or storage snapshot disagrees with source"

private structure NativeObservation where
  observation : Option Nat
  snapshot : Snapshot
  deriving FromJson

def checkNativeStorageText (source text : String) : Except String Unit := do
  let lines := (text.splitOn "\n").filter (!·.isEmpty)
  let observations : List NativeObservation ← lines.mapM fun line => (Json.parse line).bind fromJson?
  let artifact : StorageArtifact :=
    ⟨1, observations.map NativeObservation.observation, observations.map NativeObservation.snapshot⟩
  let some _ := checkSourceStorage source artifact
    | throw "native container trace or storage snapshot disagrees with source"

end Aethel.ContainerTrace

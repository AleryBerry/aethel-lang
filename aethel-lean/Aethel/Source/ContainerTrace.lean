import Aethel.Math.ComparisonLaws
import Aethel.Math.StdContainers
import Lean.Data.Json

namespace Aethel.ContainerTrace

open Aethel.ComparisonLaws Aethel.StdContainers

structure Dictionary (K : Type) where
  eq : Equality K
  hash : K → UInt64
  lawfulEq : EqLaw eq
  lawfulHash : HashLaw eq hash

inductive Operation (K V : Type) where
  | insert (key : K) (value : V)
  | lookup (key : K)
  | remove (key : K)
  deriving Repr, Lean.ToJson, Lean.FromJson

private def probe (dictionary : Dictionary K) (table : FlatMap K V) (key : K) : Option V :=
  (table.entries.find? fun entry =>
    dictionary.hash entry.1 == dictionary.hash key && dictionary.eq entry.1 key).map Prod.snd

theorem probe_agrees (dictionary : Dictionary K) (table : FlatMap K V) (key : K) :
    probe dictionary table key = @FlatMap.lookup K V ⟨dictionary.eq⟩ table key := by
  have predicate (entry : K × V) :
      ((dictionary.hash entry.1 == dictionary.hash key) && dictionary.eq entry.1 key) =
        dictionary.eq entry.1 key := by
    cases h : dictionary.eq entry.1 key
    · simp
    · simp [dictionary.lawfulHash _ _ h]
  unfold probe FlatMap.lookup
  rw [show (fun entry : K × V =>
    (dictionary.hash entry.1 == dictionary.hash key) && dictionary.eq entry.1 key) =
      (fun entry => dictionary.eq entry.1 key) from funext predicate]
  cases table.entries.find? (fun entry => dictionary.eq entry.1 key) <;> rfl

/-- Logical meaning independent of hashing and candidate observations. -/
inductive Executes {K V : Type} (dictionary : Dictionary K) :
    FlatMap K V → List (Operation K V) → List (Option V) → Prop
  | done : Executes dictionary table [] []
  | insert (rest : Executes dictionary (@FlatMap.insert K V ⟨dictionary.eq⟩ table key value) ops out) :
      Executes dictionary table (.insert key value :: ops)
        (@FlatMap.lookup K V ⟨dictionary.eq⟩ table key :: out)
  | lookup (rest : Executes dictionary table ops out) :
      Executes dictionary table (.lookup key :: ops)
        (@FlatMap.lookup K V ⟨dictionary.eq⟩ table key :: out)
  | remove (rest : Executes dictionary (@FlatMap.remove K V ⟨dictionary.eq⟩ table key) ops out) :
      Executes dictionary table (.remove key :: ops)
        (@FlatMap.lookup K V ⟨dictionary.eq⟩ table key :: out)

private def run (dictionary : Dictionary K) (table : FlatMap K V) :
    List (Operation K V) → List (Option V)
  | [] => []
  | .insert key value :: rest =>
    probe dictionary table key :: run dictionary (@FlatMap.insert K V ⟨dictionary.eq⟩ table key value) rest
  | .lookup key :: rest => probe dictionary table key :: run dictionary table rest
  | .remove key :: rest =>
    probe dictionary table key :: run dictionary (@FlatMap.remove K V ⟨dictionary.eq⟩ table key) rest

private theorem run_sound (dictionary : Dictionary K) (table : FlatMap K V)
    (ops : List (Operation K V)) : Executes dictionary table ops (run dictionary table ops) := by
  induction ops generalizing table with
  | nil => exact .done
  | cons op rest ih =>
    cases op with
    | insert key value =>
      simp only [run, probe_agrees]
      exact .insert (ih _)
    | lookup key =>
      simp only [run, probe_agrees]
      exact .lookup (ih _)
    | remove key =>
      simp only [run, probe_agrees]
      exact .remove (ih _)

def check [DecidableEq V] (dictionary : Dictionary K) (ops : List (Operation K V))
    (candidate : List (Option V)) : Bool :=
  decide (run dictionary FlatMap.empty ops = candidate)

theorem check_sound [DecidableEq V] (dictionary : Dictionary K) (ops : List (Operation K V))
    (candidate : List (Option V)) (accepted : check dictionary ops candidate = true) :
    Executes dictionary FlatMap.empty ops candidate := by
  have equal := of_decide_eq_true accepted
  rw [← equal]
  exact run_sound dictionary FlatMap.empty ops

inductive ContainerKind where
  | map
  | set
  deriving Lean.ToJson, Lean.FromJson, DecidableEq

structure Program where
  version : Nat
  kind : ContainerKind
  modulus : Nat
  operations : List (Operation Nat Nat)
  deriving Lean.ToJson, Lean.FromJson

structure Artifact where
  version : Nat
  observations : List (Option Nat)
  deriving Lean.ToJson, Lean.FromJson

def keyDictionary (modulus : Nat) : Dictionary Nat where
  eq x y := decide (Int.ofNat (x % modulus) = Int.ofNat (y % modulus))
  hash x := UInt64.ofNat (x % modulus)
  lawfulEq := (integerKeyOrder (fun x : Nat => Int.ofNat (x % modulus))).equality
  lawfulHash := integerKeyHash (fun x : Nat => Int.ofNat (x % modulus))
    (fun key => UInt64.ofNat key.toNat)

private def hasSetValues (ops : List (Operation Nat Nat)) : Bool :=
  ops.all fun op => match op with
    | .insert _ value => value == 0
    | _ => true

structure Admitted (program : Program) (artifact : Artifact) : Prop where
  version : program.version = 1 ∧ artifact.version = 1
  setValues : program.kind = .set → hasSetValues program.operations = true
  executes : Executes (keyDictionary program.modulus) FlatMap.empty
    program.operations artifact.observations

def certifyTrace (program : Program) (artifact : Artifact) : Option (PLift (Admitted program artifact)) :=
  if ver : program.version = 1 ∧ artifact.version = 1 then
    if setValues : program.kind = .set → hasSetValues program.operations = true then
      if accepted : check (keyDictionary program.modulus) program.operations artifact.observations then
        some ⟨⟨ver, setValues, check_sound _ _ _ accepted⟩⟩
      else none
    else none
  else none

def checkText (programText artifactText : String) : Except String Unit := do
  let program : Program ← (Lean.Json.parse programText).bind Lean.fromJson?
  let artifact : Artifact ← (Lean.Json.parse artifactText).bind Lean.fromJson?
  let some _ := certifyTrace program artifact | throw "container trace disagrees with logical execution"

end Aethel.ContainerTrace

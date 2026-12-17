import Aethel.Native.DynamicELF
import Aethel.Laws.TypedExpression
import Aethel.Laws.TypedValuesABI

/-! A source bridge for the dynamic `u32` identity ABI profile. The native
adapter returns status and writes the logical result through its out pointer;
the source-side function is an admitted `TypedExpression` function returning
the corresponding `u32` value. -/

namespace Aethel.NativeDynamicX86.TypedSource

open Aethel.Laws.TypedValues
open Aethel.Laws.TypedExpression
open Aethel.PointPackage

def u32Kind : Aethel.IntegerType := .unsigned .w32
def u32Type : Ty := .integer u32Kind

def identityExpression : Expr u32Type := .variable u32Type "value"

def identitySignature : TypedSignature :=
  { name := "identity"
    parameters := [{ name := "value", type := u32Type }]
    result := u32Type
    body := ["value"]
    laws := ["always", "result", "==", "value"] }

def identityFunction : AdmittedFunction :=
  ⟨identitySignature, identityExpression, identityExpression,
    fun env valid => Expr.EnvironmentValid_of_usesOnlyParameters identityExpression
      identitySignature.parameters env (by decide) valid,
    fun _ _ => rfl⟩

/-- The source signature is admitted to this exact typed function.  This
equation makes parser output part of the proof term; native callers cannot
substitute a separately constructed function while relying only on parser
success. -/
private def variableName? {ty : Ty} : Expr ty → Option String
  | .variable _ name => some name
  | _ => none

private def identityAdmissionMatches (parsed : AdmittedFunction) : Bool :=
  decide (parsed.signature = identitySignature) &&
    decide (variableName? parsed.body = some "value") &&
    decide (variableName? parsed.law = some "value")

private theorem variableName_eq_some {ty : Ty} (expression : Expr ty)
    (name : String) (named : variableName? expression = some name) :
    expression = Expr.variable ty name := by
  cases expression <;> simp_all [variableName?]

private theorem identityAdmissionMatches_exact (parsed : AdmittedFunction)
    (guardProof : identityAdmissionMatches parsed = true) :
    parsed = identityFunction := by
  cases parsed with
  | mk signature body law _lawEquivalent =>
    unfold identityAdmissionMatches at guardProof
    have fields :
        ((decide (signature = identitySignature) = true) ∧
          (decide (variableName? body = some "value") = true)) ∧
          (decide (variableName? law = some "value") = true) := by
      simpa using guardProof
    have signatureEq : signature = identitySignature := of_decide_eq_true fields.1.1
    subst signature
    have named : variableName? body = some "value" := of_decide_eq_true fields.1.2
    have bodyEq : body = identityExpression := variableName_eq_some body "value" named
    have lawNamed : variableName? law = some "value" := of_decide_eq_true fields.2
    have lawEq : law = identityExpression := variableName_eq_some law "value" lawNamed
    cases bodyEq
    cases lawEq
    rfl

/-- Source evidence consumed by the native bridge. `function` is an admitted
typed function; these equalities restrict it to the exact source signature
and body whose value is passed through the C ABI out pointer. -/
structure U32IdentitySource where
  function : AdmittedFunction
  isIdentity : function = identityFunction
  typeGuard : (u32Type == u32Type) = true
  admission : admitFunction identitySignature = .ok function

private def admitGuardedSignature (signature : TypedSignature)
    (signatureEq : signature = identitySignature) : Except String U32IdentitySource := by
  cases signatureEq
  match admitted : admitFunction identitySignature with
  | .error error => exact .error error
  | .ok parsed =>
    if sourceMatches : identityAdmissionMatches parsed = true then
      if typeGuard : (u32Type == u32Type) = true then
        have parsedEq := identityAdmissionMatches_exact parsed sourceMatches
        exact .ok ⟨parsed, parsedEq, typeGuard, admitted⟩
      else exact .error "u32 source type equality guard rejected"
    else exact .error "typed parser output did not match the identity ABI source"

/-- Consume an actual module with the typed declaration parser. The only
accepted module has one function, with the exact guarded signature and body
used by the native ABI profile. -/
def admitSource (sourceText : String) : Except String U32IdentitySource := do
  let declarations ← (⟨"dynamic_identity", sourceText⟩ : Aethel.PointPackage.Source).typedDeclarations
  let [.function signature] := declarations
    | throw "typed native identity source must contain exactly one function"
  if signatureGuard : decide (signature = identitySignature) = true then
    have signatureEq : signature = identitySignature := of_decide_eq_true signatureGuard
    admitGuardedSignature signature signatureEq
  else throw "typed native identity signature does not match the u32 ABI"

/-- Successful canonical admission carries the exact parser result selected by
the source signature and body guard. -/
theorem identitySignature_admitted_exactly (source : U32IdentitySource) :
    admitFunction identitySignature = .ok source.function := by
  exact source.admission

def rawValue (value : UInt32) : RawValue :=
  .integer u32Kind (Int.ofNat value.toNat)

def typedValue (value : UInt32) : Value u32Type :=
  ⟨rawValue value, HasType.integer u32Kind (Int.ofNat value.toNat) (by
    constructor
    · simp
    · change (Int.ofNat value.toNat) < (2 : Int) ^ 32
      apply Int.ofNat_lt.mpr
      simpa using value.toNat_lt)⟩

def inputBinding (value : UInt32) : Binding :=
  ⟨"value", u32Type, rawValue value⟩

def inputEnvironment (value : UInt32) : Environment := [inputBinding value]

theorem inputEnvironment_valid (value : UInt32) :
    (u32Type == u32Type) = true → identityExpression.EnvironmentValid (inputEnvironment value) := by
  intro typeGuard
  refine ⟨inputBinding value, ?_, ?_, ?_⟩
  · simp [inputEnvironment, inputBinding]
  · exact typeGuard
  · change validateFuel (u32Type.depth + 1) u32Type (rawValue value) = true
    simp [u32Type, rawValue, validateFuel, u32Kind, IntegerType.Fits]
    exact Int.ofNat_lt.mpr (by simpa using value.toNat_lt)

theorem identityExpression_evaluates (value : UInt32) :
    (u32Type == u32Type) = true →
      identityExpression.eval (inputEnvironment value) = some (typedValue value) := by
  intro typeGuard
  have valid := inputEnvironment_valid value typeGuard
  rcases valid with ⟨binding, found, sameType, checked⟩
  have bindingEq : inputBinding value = binding := by
    simpa [inputEnvironment, inputBinding] using found
  cases bindingEq
  have evaluated := Expr.eval_variable_of_binding (ty := u32Type)
    (inputEnvironment value) "value"
    (inputBinding value) (by simp [inputEnvironment, inputBinding])
    sameType (by exact checked)
  simpa [identityExpression, typedValue, inputBinding, rawValue, u32Type, u32Kind] using evaluated

set_option maxRecDepth 4096 in
private theorem typedValue_abi_matches_scalarSpec (value : UInt32) :
    Aethel.Laws.TypedValuesABI.encodeValue u32Type (typedValue value).val =
      some ((NativeDynamicX86.scalarSpec
        { value := value, outputAddress := 4096, outputBytes := #[] }).outputBytes.toList.map UInt8.toNat) := by
  have fits : u32Kind.Fits (Int.ofNat value.toNat) := by
    change 0 ≤ (Int.ofNat value.toNat) ∧ (Int.ofNat value.toNat) < 2 ^ 32
    constructor
    · exact Int.natCast_nonneg _
    · apply Int.ofNat_lt.mpr
      simpa using value.toNat_lt
  have residue :
      (Int.ofNat value.toNat).emod (2 ^ u32Kind.bits) = Int.ofNat value.toNat := by
    apply Int.emod_eq_of_lt
    · exact Int.natCast_nonneg _
    · change (Int.ofNat value.toNat) < (2 : Int) ^ 32
      exact Int.ofNat_lt.mpr (by simpa using value.toNat_lt)
  have rawEq : (typedValue value).val = .integer u32Kind (Int.ofNat value.toNat) := rfl
  rw [rawEq]
  rw [Aethel.Laws.TypedValuesABI.encodeValue,
    ]
  simp only [u32Type, Aethel.Laws.TypedValuesABI.encodeValueFuel.eq_3,
    ite_true]
  rw [Aethel.Laws.TypedValuesABI.encodeInteger, dite_eq_left fits]
  simp only [Aethel.Laws.TypedValuesABI.encodedByteCount, u32Kind,
    Aethel.Laws.TypedValuesABI.unsignedResidue]
  have residue' :
      (Int.ofNat value.toNat).emod
          (2 ^ (IntegerType.unsigned .w32).bits) = Int.ofNat value.toNat := by
    simpa [u32Kind] using residue
  rw [residue']
  change some (Aethel.Laws.TypedValuesABI.encodeLE 4 value.toNat) =
    some ((NativeDynamicX86.scalarSpec
      { value := value, outputAddress := 4096, outputBytes := #[] }).outputBytes.toList.map UInt8.toNat)
  congr 1
  simp [Aethel.Laws.TypedValuesABI.encodeLE, NativeDynamicX86.scalarSpec,
    NativeDynamicX86.u32Bytes, List.range', Nat.div_div_eq_div_mul]

theorem U32IdentitySource.run (source : U32IdentitySource) (value : UInt32) :
    ∃ result, source.function.run (inputEnvironment value) = some result ∧
      HEq result (typedValue value) := by
  cases source with
  | mk function isIdentity typeGuard admission =>
    cases isIdentity
    refine ⟨typedValue value, ?_, HEq.rfl⟩
    simpa [AdmittedFunction.run, identityFunction, identitySignature] using
      identityExpression_evaluates value typeGuard

/-- The value produced by source evaluation has the exact four-byte encoding
specified for the native out pointer. The theorem uses the executable typed
value ABI codec, not the native machine checker. -/
theorem U32IdentitySource.run_encodes (source : U32IdentitySource) (value : UInt32) :
    ∃ result, source.function.run (inputEnvironment value) = some result ∧
      HEq result (typedValue value) ∧
      Aethel.Laws.TypedValuesABI.encodeValue u32Type result.val =
        some ((NativeDynamicX86.scalarSpec
          { value := value, outputAddress := 4096, outputBytes := #[] }).outputBytes.toList.map UInt8.toNat) := by
  cases source with
  | mk function isIdentity typeGuard admission =>
    cases isIdentity
    refine ⟨typedValue value, ?_, HEq.rfl, typedValue_abi_matches_scalarSpec value⟩
    simpa [AdmittedFunction.run, identityFunction, identitySignature] using
      identityExpression_evaluates value typeGuard

theorem Accepted.correspondence_with_typed_source
    {file : ByteArray} {symbol : String}
    (native : NativeDynamicX86.Accepted file symbol)
    (source : U32IdentitySource) (input : CallInput)
    (valid : NativeDynamicX86.validScalarInput input) :
    (∃ result, source.function.run (inputEnvironment input.value) = some result ∧
      HEq result (typedValue input.value) ∧
      Aethel.Laws.TypedValuesABI.encodeValue u32Type result.val =
        some ((NativeDynamicX86.scalarSpec input).outputBytes.toList.map UInt8.toNat)) ∧
      NativeDynamicX86.MachineRuns native.instructions
        (NativeDynamicX86.initialMachineState input)
        (NativeDynamicX86.scalarSpec input) := by
  obtain ⟨result, evaluates, same, encoded⟩ := source.run_encodes input.value
  have encodedInput :
      Aethel.Laws.TypedValuesABI.encodeValue u32Type result.val =
        some ((NativeDynamicX86.scalarSpec input).outputBytes.toList.map UInt8.toNat) := by
    simpa [NativeDynamicX86.scalarSpec] using encoded
  have nativeProof := native.correspondence input valid
  exact ⟨⟨result, evaluates, same, encodedInput⟩, nativeProof.1⟩

end Aethel.NativeDynamicX86.TypedSource

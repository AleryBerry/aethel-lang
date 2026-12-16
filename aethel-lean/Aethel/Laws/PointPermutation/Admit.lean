import Aethel.Laws.PointPermutation.ExactBuilder
import Aethel.Laws.PointPermutation.WidthExamples

namespace Aethel.PointCollections

open LawAutoProver PointLaws CacheLayout Core

def admitCollectionProofSourceWithEvidence (package : PointPackage.CheckedSnapshot)
    (retEvidence : ArrEvidenceProvider) :
    Except String (AdmittedCollection package) := do
  let entrySrc := match package.snapshot.modules.find? (·.key == package.snapshot.entry) with
    | some m => m.source
    | none => ""
  let fns ← CollSource.parseFunctions (CollSource.tokenize entrySrc)
  let widthArtifact ← CollSource.mergeArrFnWidths fns
  if !fns.all (CollSource.widthMetadataSupported widthArtifact) then
    throw "unknown or incompatible function width metadata"
  match fns with
  | [] => throw "no functions found in collection proof source"
  | headFn :: _ =>
    let mut certs : List ArrFunctionCertificate := []
    for f in fns do
      let ⟨widthEntryEvidence⟩ ← CollSource.functionWidthEntryEvidence widthArtifact f
      let scalarParams := f.params.filter (!·.isArray)
      let paramNames := scalarParams.map (·.name)
      let paramWidths := scalarParams.map (·.bits)
      let paramBounds := scalarParams.map fun p =>
        ArrProp.lt (.var p.id) (.const (2 ^ p.bits))
      let arrayLengthPosts : List ArrProp := (f.params.filter (fun p => p.isArray && p.isMut)).map fun p =>
        let finalId := ((f.arrayParamResults.find? (·.1 == p.id)).map Prod.snd).getD p.id
        ArrProp.eq (.arrLen finalId) (.arrLen p.id)
      let contractPosts := f.postconditions ++ arrayLengthPosts ++
        [.lt (.var f.resultId) (.const (2 ^ f.resultBits))]
      let retEnsures := fun (_ : ArrExpr) => contractPosts
      let facts := paramBounds ++ f.preconditions
      let ⟨out, accepted⟩ ← f.flow.checkBlockWithEvidence certs paramNames paramWidths
        retEnsures retEvidence facts
      match hOut : out with
      | some _ => throw s!"function '{f.name}' may continue without returning"
      | none =>
        have accepted' : ArrAccepted (fun _ => contractPosts) facts f.flow none := by
          simpa [retEnsures] using (hOut ▸ accepted)
        let ⟨widthMeta⟩ : PLift (ArrAccepted.WidthMetadata widthArtifact.toCtx accepted') ←
          match CollSource.buildFlowOKs widthArtifact certs paramNames paramWidths
              (fun _ => contractPosts) facts facts f.flow with
          | .ok ⟨hFlowOK⟩ =>
            pure ⟨buildWidthMetadata (fun c _ => c.widthMetadata) accepted' facts facts
              (fun p hp => hp) (fun p hp => hp) hFlowOK⟩
          | .error e =>
            match CollSource.buildExact widthArtifact (CollSource.collectionBound fns) certs
                paramNames paramWidths retEnsures facts f.flow with
            | .ok ⟨out2, accepted2, _, widthMeta2, _⟩ =>
              match hOut2 : out2 with
              | some _ => throw s!"function '{f.name}' may continue without returning"
              | none =>
                have accepted2' : ArrAccepted (fun _ => contractPosts) facts f.flow none := by
                  simpa [retEnsures] using (hOut2 ▸ accepted2)
                have widthMeta2' : ArrAccepted.WidthMetadata widthArtifact.toCtx accepted2' := by
                  cases hOut2; exact widthMeta2
                have hEq : accepted' = accepted2' := proof_irrel accepted' accepted2'
                pure ⟨hEq ▸ widthMeta2'⟩
            | .error _ => throw e
        certs := certs ++ [⟨f.name, scalarParams.map (·.id),
          (f.params.filter (·.isArray)).map (·.id), f.arrayParamResults,
          f.resultId, f.preconditions, contractPosts, facts, f.flow, none,
          widthArtifact, f.scalarWidthEntries, f.arrayWidthEntries,
          widthEntryEvidence, f.scalarCopies, f.arrayCopies,
          accepted',
          fun fuel st hValid => accepted'.safe_and_cont fuel st hValid,
          fun fuel st st' result hValid hRun =>
            accepted'.return_posts fuel st st' result hValid hRun, widthMeta⟩]
    let mainFn := (fns.find? (·.name == "main")).getD headFn
    return ⟨mainFn, fns, widthArtifact, certs⟩

/-- Source-only collection admission keeps the historical behavior: only the
    built-in prover can discharge return postconditions. -/
def admitCollectionProofSource (package : PointPackage.CheckedSnapshot) :
    Except String (AdmittedCollection package) :=
  admitCollectionProofSourceWithEvidence package (fun _ _ => none)

/-! ## Task 3 fix round 1: admission-level tests

Certificates returned by `admitCollectionProofSource` must carry
proof-producing width metadata, so admitted functions (including
parsed call graphs) directly yield width contracts. -/

def task3TestPackage (src : String) : PointPackage.CheckedSnapshot :=
  PointPackage.CheckedSnapshot.mk
    { version := 1, entry := "main", modules := [{ key := "main", source := src }] }
    rfl (by simp) (by simp) []

theorem admitted_certificates_widthContracts {package : PointPackage.CheckedSnapshot}
    (adm : AdmittedCollection package) {cert : ArrFunctionCertificate}
    (_hCert : cert ∈ adm.certificates) :
    ArrAccepted.WidthContracts cert.widths.toCtx cert.accepted :=
  ArrAccepted.WidthContracts.of_metadata cert.widthMetadata

theorem admitted_certificates_preserve {package : PointPackage.CheckedSnapshot}
    (adm : AdmittedCollection package) {cert : ArrFunctionCertificate}
    (_hCert : cert ∈ adm.certificates)
    (fuel : Nat) (st st' : ArrState) (result : Option Nat)
    (hTyped : WellTypedArrState cert.widths.toCtx st)
    (hValid : ∀ f ∈ cert.facts, f.Holds st)
    (hRun : cert.flow.runAux fuel st = some (st', result)) :
    WellTypedArrState cert.widths.toCtx st' :=
  ArrFunctionCertificate.preserves_wellTyped_of_metadata cert cert.widthMetadata
    fuel st st' result hTyped hValid hRun


end Aethel.PointCollections

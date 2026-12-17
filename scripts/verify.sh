#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
python3 scripts/audit_proofs.py
cd aethel-lean
lake build Aethel.Native.PointCollectionELF Aethel.Native.PointELF Aethel.Native.PointRecordELF Aethel.Laws.ArrAdequacy Aethel.Laws.ZigArrCorrect \
  Aethel.Tests.FunctionCompanionTests Aethel.Tests.DomainVerifyTests Aethel.Tests.ModularDescentTests Aethel.Tests.TypedValuesTests Aethel.Tests.TypedExpressionTests Aethel.Tests.CompanionEvidenceTests Aethel.Tests.CompanionReturnTests \
  Aethel.Laws.TypedValuesABI Aethel.Tests.TypedValuesABITests Aethel.Laws.TypedEnvironment \
  Aethel aethel-check Aethel.Tests.EntityTests \
  Aethel.Entities.PoolVerified Aethel.Entities.PoolRuntime Aethel.Entities.PoolAllocation \
  Aethel.Entities.PoolLayout Aethel.Entities.PoolRuntimeImage Aethel.Entities.PoolByteCodecs \
  Aethel.Entities.PoolByteRefinement Aethel.Tests.PoolLayoutTests Aethel.Tests.PoolRuntimeImageTests \
  Aethel.Tests.PoolByteCodecTests Aethel.Tests.PoolByteRefinementTests Aethel.Tests.EntityMIRTests \
  Aethel.Native.CollectionTrace Aethel.Native.FixedKernel Aethel.Native.FixedRuntimeArm \
  Aethel.Native.DynamicELF Aethel.Native.DynamicSlice \
  Aethel.Native.DynamicTypedExpression \
  Aethel.Source.EntityMIR Aethel.Laws.StrictFloat Aethel.Tests.Fixed64Tests \
  Aethel.Tests.PointPermutationTests Aethel.Tests.ArrFlowEvaluatesTests Aethel.Math.FixedDeterminism
lake exe aethel-check
python3 ../scripts/test_typed_companion.py .lake/build/bin/aethel-check
python3 ../scripts/test_source_verification.py .lake/build/bin/aethel-check
python3 ../scripts/verify_litmus_source.py --checker .lake/build/bin/aethel-check
lake env lean Audit.lean | python3 ../scripts/audit_proofs.py --axioms

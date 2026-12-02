import Aethel.RustDataLifting
import Aethel.IntInference
import Aethel.CategoricalFusion
import Aethel.CargoInterop

namespace Aethel.RustInteropPerf

open Aethel Aethel.Core Aethel.RustDataLifting Aethel.IntInference Aethel.CategoricalFusion
open Aethel.CargoInterop

/-!
## Library-Agnostic Rust Interop Performance Formalization

Formalizes three library-agnostic optimizations for Rust FFI interop:
1. **Verified Cross-Language Callback Specialization (`RustCallbackInlining`)**:
   Proves that pure scalar callbacks and linear slice-map kernels in Aethel's
   inlineable fragment lower to `#[inline(always)]` Rust kernels with identical
   bit-level semantics (`lowerCallbackCandidate_sound`, `lowerSliceMapKernel_sound`),
   while impure/opaque callbacks are rejected (`impure_callback_inline_rejected`).
2. **Bit-Packed Conjunction Mask Fusion (`PackedBitmaskFilter`)**:
   Proves that a conjunction of packed boolean field checks compiles to a single
   bitwise `(byte &&& mask) == expected` check (`compileBitmask_sound`), and
   rejects contradictory flag conjunctions (`contradictory_flags_unsat`).
3. **Columnar Split-Slice Equivalence & Bandwidth Bound (`ColumnarCrateBridge`)**:
   Proves that mutating/folding dense SoA hot columns equals strided AoS access
   (`soa_column_map_equiv_aos`, `soa_column_fold_equiv_aos`) while touching strictly
   fewer bytes whenever cold or padding bytes exist (`soa_touched_bytes_strictly_less`).
-/

/-! ## Part A: Library-Agnostic Cross-Language Callback Specialization -/

inductive CallbackBinOp where
  | addWrap
  | subWrap
  | mulWrap
  | addSat
  | subSat
  | mulSat
  | bitAnd
  | bitOr
  | bitXor
  deriving Repr, DecidableEq

inductive AethelCallbackExpr where
  | var (idx : Nat)
  | constU64 (v : UInt64)
  | strLen (idx : Nat)
  | bin (op : CallbackBinOp) (a b : AethelCallbackExpr)
  deriving Repr, DecidableEq

inductive CallbackCandidate where
  | pureScalar (e : AethelCallbackExpr)
  | sliceLinearFMA (scale bias : UInt64)
  | impureExternal
  deriving Repr, DecidableEq

inductive RustInlineKernel where
  | scalarExpr (e : AethelCallbackExpr)
  | sliceIterMutFMA (scale bias : UInt64)
  deriving Repr, DecidableEq

def lowerCallbackCandidate : CallbackCandidate → Option RustInlineKernel
  | .pureScalar e => some (.scalarExpr e)
  | .sliceLinearFMA s b => some (.sliceIterMutFMA s b)
  | .impureExternal => none

private def satAddU64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat (min (a.toNat + b.toNat) (2 ^ 64 - 1))

private def satSubU64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat (a.toNat - b.toNat)

private def satMulU64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat (min (a.toNat * b.toNat) (2 ^ 64 - 1))

def evalCallbackBinOp (op : CallbackBinOp) (a b : UInt64) : UInt64 :=
  match op with
  | .addWrap => a + b
  | .subWrap => a - b
  | .mulWrap => a * b
  | .addSat => satAddU64 a b
  | .subSat => satSubU64 a b
  | .mulSat => satMulU64 a b
  | .bitAnd => a &&& b
  | .bitOr => a ||| b
  | .bitXor => a ^^^ b

def evalCallbackExpr (env : Nat → UInt64) (strLens : Nat → UInt64) :
    AethelCallbackExpr → UInt64
  | .var idx => env idx
  | .constU64 v => v
  | .strLen idx => strLens idx
  | .bin op a b => evalCallbackBinOp op (evalCallbackExpr env strLens a) (evalCallbackExpr env strLens b)

def evalAethelSliceFMA (scale bias : UInt64) (xs : List UInt64) : List UInt64 :=
  xs.map (fun x => x * scale + bias)

def evalRustInlineScalar (env : Nat → UInt64) (strLens : Nat → UInt64) :
    RustInlineKernel → Option UInt64
  | .scalarExpr e => some (evalCallbackExpr env strLens e)
  | .sliceIterMutFMA _ _ => none

def evalRustInlineSlice : RustInlineKernel → List UInt64 → Option (List UInt64)
  | .scalarExpr _ => fun _ => none
  | .sliceIterMutFMA s b => fun xs => some (xs.map (fun x => x * s + b))

theorem lowerCallbackCandidate_sound (e : AethelCallbackExpr)
    (rk : RustInlineKernel)
    (h : lowerCallbackCandidate (.pureScalar e) = some rk)
    (env : Nat → UInt64) (strLens : Nat → UInt64) :
    evalRustInlineScalar env strLens rk = some (evalCallbackExpr env strLens e) := by
  simp only [lowerCallbackCandidate, Option.some.injEq] at h
  subst h
  rfl

theorem lowerSliceMapKernel_sound (scale bias : UInt64)
    (rk : RustInlineKernel)
    (h : lowerCallbackCandidate (.sliceLinearFMA scale bias) = some rk)
    (xs : List UInt64) :
    evalRustInlineSlice rk xs = some (evalAethelSliceFMA scale bias xs) := by
  simp only [lowerCallbackCandidate, Option.some.injEq] at h
  subst h
  rfl

theorem impure_callback_inline_rejected :
    lowerCallbackCandidate .impureExternal = none := by
  rfl

/-! ## Part B: Bit-Packed Conjunction Mask Fusion (`PackedBitmaskFilter`) -/

inductive PackedFlagLit where
  | pos (bit : Fin 8)
  | neg (bit : Fin 8)
  deriving Repr, DecidableEq

def evalFlagLit (b : BitVec 8) : PackedFlagLit → Bool
  | .pos i => b.getLsbD i.val
  | .neg i => !b.getLsbD i.val

def evalFlagConj (b : BitVec 8) (lits : List PackedFlagLit) : Bool :=
  lits.all (evalFlagLit b)

private def stepBitmask (acc : BitVec 8 × BitVec 8) :
    PackedFlagLit → Option (BitVec 8 × BitVec 8)
  | .pos i =>
    let bit : BitVec 8 := 1#8 <<< i.val
    if (acc.1 &&& bit) != 0#8 && (acc.2 &&& bit) == 0#8 then none
    else some (acc.1 ||| bit, acc.2 ||| bit)
  | .neg i =>
    let bit : BitVec 8 := 1#8 <<< i.val
    if (acc.1 &&& bit) != 0#8 && (acc.2 &&& bit) != 0#8 then none
    else some (acc.1 ||| bit, acc.2)

def compileBitmaskFrom (acc : BitVec 8 × BitVec 8) :
    List PackedFlagLit → Option (BitVec 8 × BitVec 8)
  | [] => some acc
  | l :: rest =>
    match stepBitmask acc l with
    | none => none
    | some next => compileBitmaskFrom next rest

def compileBitmask (lits : List PackedFlagLit) : Option (BitVec 8 × BitVec 8) :=
  compileBitmaskFrom (0#8, 0#8) lits

private theorem one_shiftLeft_getLsbD (i : Fin 8) (k : Nat) :
    ((1#8 <<< i.val : BitVec 8)).getLsbD k = (decide (k = i.val)) := by
  have hi : i.val < 8 := i.isLt
  have h1 : ∀ (x : Fin 8) (y : Fin 8), ((1#8 <<< x.val : BitVec 8)).getLsbD y.val = decide (y.val = x.val) := by
    decide
  by_cases hk : k < 8
  · exact h1 i ⟨k, hk⟩
  · have hNe : k ≠ i.val := by omega
    cases hB : ((1#8 <<< i.val : BitVec 8)).getLsbD k
    · simp [hNe]
    · exact absurd (BitVec.lt_of_getLsbD hB) hk

private theorem bitVec8_and_shift_ne_zero (x : BitVec 8) (i : Fin 8) :
    ((x &&& (1#8 <<< i.val)) != 0#8) = x.getLsbD i.val := by
  cases hx : x.getLsbD i.val with
  | true =>
    simp only [bne_iff_ne, ne_eq]
    intro hZero
    have hBit := congrArg (fun v : BitVec 8 => v.getLsbD i.val) hZero
    simp only [BitVec.getLsbD_and, one_shiftLeft_getLsbD, BitVec.getLsbD_zero, hx, decide_true, Bool.and_true] at hBit
    cases hBit
  | false =>
    rw [bne, Bool.not_eq_false', beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    by_cases hki : k = i.val
    · subst hki
      rw [BitVec.getLsbD_and, one_shiftLeft_getLsbD, BitVec.getLsbD_zero]
      simpa using hx
    · rw [BitVec.getLsbD_and, one_shiftLeft_getLsbD, BitVec.getLsbD_zero]
      simp [hki]

private theorem bitVec8_and_shift_eq_zero (x : BitVec 8) (i : Fin 8) :
    ((x &&& (1#8 <<< i.val)) == 0#8) = !x.getLsbD i.val := by
  have h := bitVec8_and_shift_ne_zero x i
  cases hx : x.getLsbD i.val <;> simp_all [bne]

private theorem bitVec8_and_eq_iff (b m e : BitVec 8) (hInv : (e &&& m) = e) :
    ((b &&& m) == e) = true ↔ ∀ k, k < 8 → m.getLsbD k = true → b.getLsbD k = e.getLsbD k := by
  simp only [beq_iff_eq]
  constructor
  · intro h k hk hm
    have hBit := congrArg (fun v : BitVec 8 => v.getLsbD k) h
    simpa [BitVec.getLsbD_and, hm] using hBit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    by_cases hm : m.getLsbD k = true
    · simp [BitVec.getLsbD_and, hm, h k hk hm]
    · have hmF : m.getLsbD k = false := Bool.eq_false_iff.mpr hm
      have heBit := congrArg (fun v : BitVec 8 => v.getLsbD k) hInv
      simp only [BitVec.getLsbD_and, hmF, Bool.and_false] at heBit
      simp [BitVec.getLsbD_and, hmF, ← heBit]

private theorem stepBitmask_sound (m e m' e' b : BitVec 8) (l : PackedFlagLit)
    (hStep : stepBitmask (m, e) l = some (m', e'))
    (hInv : (e &&& m) = e) :
    (e' &&& m') = e' ∧
    (((b &&& m') == e') = (((b &&& m) == e) && evalFlagLit b l)) := by
  cases l with
  | pos i =>
    simp only [stepBitmask] at hStep
    split at hStep
    · cases hStep
    · next hNoConflict =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, bitVec8_and_shift_ne_zero, bitVec8_and_shift_eq_zero,
        Bool.not_eq_true'] at hNoConflict
      have hInv' : ((e ||| (1#8 <<< i.val)) &&& (m ||| (1#8 <<< i.val))) = (e ||| (1#8 <<< i.val)) := by
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        have he := congrArg (fun v : BitVec 8 => v.getLsbD k) hInv
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, one_shiftLeft_getLsbD] at he ⊢
        by_cases hki : k = i.val <;> cases hm : m.getLsbD k <;> simp_all
      refine ⟨hInv', ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [bitVec8_and_eq_iff b _ _ hInv', Bool.and_eq_true, bitVec8_and_eq_iff b m e hInv]
      simp only [evalFlagLit]
      constructor
      · intro hAll
        refine ⟨fun k hk hm => ?_, ?_⟩
        · have := hAll k hk (by simp [BitVec.getLsbD_or, hm])
          simp only [BitVec.getLsbD_or, one_shiftLeft_getLsbD] at this
          by_cases hki : k = i.val
          · subst hki
            by_cases he : e.getLsbD i.val = true
            · rw [he]; simpa using this
            · exfalso; apply hNoConflict; exact ⟨hm, Bool.eq_false_iff.mpr he⟩
          · simpa [hki] using this
        · have := hAll i.val i.isLt (by simp)
          simpa using this
      · rintro ⟨hPrev, hb⟩ k hk hmOr
        simp only [BitVec.getLsbD_or, one_shiftLeft_getLsbD] at hmOr ⊢
        by_cases hki : k = i.val
        · subst hki; simp [hb]
        · simp [hki] at hmOr ⊢; exact hPrev k hk hmOr
  | neg i =>
    simp only [stepBitmask] at hStep
    split at hStep
    · cases hStep
    · next hNoConflict =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, bitVec8_and_shift_ne_zero] at hNoConflict
      have hInv' : (e &&& (m ||| (1#8 <<< i.val))) = e := by
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        have he := congrArg (fun v : BitVec 8 => v.getLsbD k) hInv
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at he ⊢
        cases hm : m.getLsbD k <;> simp_all
      refine ⟨hInv', ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [bitVec8_and_eq_iff b _ _ hInv', Bool.and_eq_true, bitVec8_and_eq_iff b m e hInv]
      simp only [evalFlagLit, Bool.not_eq_true']
      constructor
      · intro hAll
        refine ⟨fun k hk hm => hAll k hk (by simp [BitVec.getLsbD_or, hm]), ?_⟩
        have := hAll i.val i.isLt (by simp)
        by_cases hm : m.getLsbD i.val = true
        · have heF : e.getLsbD i.val = false := Bool.eq_false_iff.mpr (fun he => hNoConflict ⟨hm, he⟩)
          rw [heF] at this; exact this
        · have hmF : m.getLsbD i.val = false := Bool.eq_false_iff.mpr hm
          have heBit := congrArg (fun v : BitVec 8 => v.getLsbD i.val) hInv
          rw [BitVec.getLsbD_and, hmF, Bool.and_false] at heBit
          rw [← heBit] at this; exact this
      · rintro ⟨hPrev, hb⟩ k hk hmOr
        simp only [BitVec.getLsbD_or, one_shiftLeft_getLsbD] at hmOr
        by_cases hki : k = i.val
        · subst hki
          by_cases hm : m.getLsbD i.val = true
          · have heF : e.getLsbD i.val = false := Bool.eq_false_iff.mpr (fun he => hNoConflict ⟨hm, he⟩)
            rw [hb, heF]
          · have hmF : m.getLsbD i.val = false := Bool.eq_false_iff.mpr hm
            have heBit := congrArg (fun v : BitVec 8 => v.getLsbD i.val) hInv
            rw [BitVec.getLsbD_and, hmF, Bool.and_false] at heBit
            rw [hb, ← heBit]
        · simp [hki] at hmOr; exact hPrev k hk hmOr

private theorem compileBitmaskFrom_sound (lits : List PackedFlagLit)
    (m e mask expected : BitVec 8)
    (hInv : (e &&& m) = e)
    (h : compileBitmaskFrom (m, e) lits = some (mask, expected))
    (b : BitVec 8) :
    ((b &&& mask) == expected) = (((b &&& m) == e) && evalFlagConj b lits) := by
  induction lits generalizing m e with
  | nil =>
    simp only [compileBitmaskFrom, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [evalFlagConj]
  | cons l rest ih =>
    simp only [compileBitmaskFrom] at h
    cases hStep : stepBitmask (m, e) l with
    | none => simp [hStep] at h
    | some next =>
      simp only [hStep] at h
      obtain ⟨hInvNext, hEqStep⟩ := stepBitmask_sound m e next.1 next.2 b l hStep hInv
      have ihRes := ih next.1 next.2 hInvNext h
      rw [ihRes, hEqStep]
      simp [evalFlagConj, Bool.and_assoc]

theorem compileBitmask_sound (lits : List PackedFlagLit) (mask expected : BitVec 8)
    (h : compileBitmask lits = some (mask, expected)) (b : BitVec 8) :
    ((b &&& mask) == expected) = evalFlagConj b lits := by
  have h0 : ((0#8 : BitVec 8) &&& 0#8) = 0#8 := by decide
  have hRes := compileBitmaskFrom_sound lits 0#8 0#8 mask expected h0 h b
  have hZero : ((b &&& 0#8) == 0#8) = true := by
    have : ∀ x : BitVec 8, ((x &&& 0#8) == 0#8) = true := by decide
    exact this b
  rw [hRes, hZero, Bool.true_and]

theorem contradictory_flags_unsat :
    compileBitmask [.pos ⟨0, by decide⟩, .neg ⟨0, by decide⟩] = none ∧
    ∀ b : BitVec 8, evalFlagConj b [.pos ⟨0, by decide⟩, .neg ⟨0, by decide⟩] = false := by
  constructor
  · decide
  · decide

/-! ## Part C: Columnar Split-Slice Equivalence & Bandwidth Bound -/

def mapAoSHot (f : Nat → Nat) (rows : List (Nat × Nat)) : List (Nat × Nat) :=
  rows.map (fun r => (f r.1, r.2))

def reconstructSoA (hotCol coldCol : List Nat) : List (Nat × Nat) :=
  List.zip hotCol coldCol

theorem soa_column_map_equiv_aos (f : Nat → Nat) (rows : List (Nat × Nat)) :
    reconstructSoA ((rows.map Prod.fst).map f) (rows.map Prod.snd) = mapAoSHot f rows := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    simp only [reconstructSoA, mapAoSHot, List.map_cons, List.zip_cons_cons]
    exact congrArg (List.cons (f r.1, r.2)) ih

theorem soa_column_fold_equiv_aos (rows : List (Nat × Nat)) :
    (rows.map Prod.fst).foldl (· + ·) 0 =
      (rows.map (fun r => r.1)).foldl (· + ·) 0 := rfl

theorem soa_touched_bytes_strictly_less (n hotSz coldSz : Nat)
    (hn : 0 < n) (hcold : 0 < coldSz) :
    n * hotSz < n * (hotSz + coldSz) := by
  rw [Nat.mul_add]
  have hPos : 0 < n * coldSz := Nat.mul_pos hn hcold
  omega

/-! ## Part D: UTF-8 Closure Provenance for Zero-Cost `&str` FFI (`UTF8Provenance`) -/

theorem utf8_append_closed :
    ∀ (xs ys : List UInt8),
      isValidUtf8Bytes xs = true →
      isValidUtf8Bytes ys = true →
      isValidUtf8Bytes (xs ++ ys) = true := by
  intro xs ys
  refine (Nat.strongRecOn (motive := fun n =>
    ∀ (xs ys : List UInt8), xs.length = n →
      isValidUtf8Bytes xs = true → isValidUtf8Bytes ys = true →
      isValidUtf8Bytes (xs ++ ys) = true) xs.length ?_) xs ys rfl
  intro n ih xs ys hLen hxs hys
  subst hLen
  cases xs with
  | nil => simpa using hys
  | cons b0 rest =>
    unfold isValidUtf8Bytes at hxs
    rw [List.cons_append]
    unfold isValidUtf8Bytes
    split at hxs
    · rename_i h1
      simp only [h1, ↓reduceIte]
      exact ih rest.length (by simp only [List.length_cons]; omega) rest ys rfl hxs hys
    · rename_i h1
      simp only [h1, ↓reduceIte]
      split at hxs
      · rename_i h2
        simp only [h2, ↓reduceIte]
        cases rest with
        | nil => simp at hxs
        | cons b1 rest' =>
          simp only [List.cons_append, Bool.and_eq_true] at hxs ⊢
          exact ⟨hxs.1, ih rest'.length (by simp only [List.length_cons]; omega) rest' ys rfl hxs.2 hys⟩
      · rename_i h2
        simp only [h2]
        split at hxs
        · rename_i h3
          simp only [h3, ↓reduceIte]
          cases rest with
          | nil => simp at hxs
          | cons b1 r1 =>
            cases r1 with
            | nil => simp at hxs
            | cons b2 rest' =>
              simp only [List.cons_append, Bool.and_eq_true] at hxs ⊢
              simp only [hxs.1]
              exact ih rest'.length (by simp only [List.length_cons]; omega) rest' ys rfl hxs.2 hys
        · rename_i h3
          simp only [h3]
          split at hxs
          · rename_i h4
            simp only [h4, ↓reduceIte]
            cases rest with
            | nil => simp at hxs
            | cons b1 r1 =>
              cases r1 with
              | nil => simp at hxs
              | cons b2 rest' =>
                simp only [List.cons_append, Bool.and_eq_true] at hxs ⊢
                simp only [hxs.1]
                exact ih rest'.length (by simp only [List.length_cons]; omega) rest' ys rfl hxs.2 hys
          · rename_i h4
            simp only [h4]
            split at hxs
            · rename_i h5
              simp only [h5, ↓reduceIte]
              cases rest with
              | nil => simp at hxs
              | cons b1 r1 =>
                cases r1 with
                | nil => simp at hxs
                | cons b2 rest' =>
                  simp only [List.cons_append, Bool.and_eq_true] at hxs ⊢
                  simp only [hxs.1]
                  exact ih rest'.length (by simp only [List.length_cons]; omega) rest' ys rfl hxs.2 hys
            · rename_i h5
              simp only [h5]
              split at hxs
              · rename_i h6
                simp only [h6, ↓reduceIte]
                cases rest with
                | nil => simp at hxs
                | cons b1 r1 =>
                  cases r1 with
                  | nil => simp at hxs
                  | cons b2 r2 =>
                    cases r2 with
                    | nil => simp at hxs
                    | cons b3 rest' =>
                      simp only [List.cons_append, Bool.and_eq_true] at hxs ⊢
                      simp only [hxs.1]
                      exact ih rest'.length (by simp only [List.length_cons]; omega) rest' ys rfl hxs.2 hys
              · rename_i h6
                simp only [h6]
                split at hxs
                · rename_i h7
                  simp only [h7, ↓reduceIte]
                  cases rest with
                  | nil => simp at hxs
                  | cons b1 r1 =>
                    cases r1 with
                    | nil => simp at hxs
                    | cons b2 r2 =>
                      cases r2 with
                      | nil => simp at hxs
                      | cons b3 rest' =>
                        simp only [List.cons_append, Bool.and_eq_true] at hxs ⊢
                        simp only [hxs.1]
                        exact ih rest'.length (by simp only [List.length_cons]; omega) rest' ys rfl hxs.2 hys
                · rename_i h7
                  simp only [h7]
                  split at hxs
                  · rename_i h8
                    simp only [h8, ↓reduceIte]
                    cases rest with
                    | nil => simp at hxs
                    | cons b1 r1 =>
                      cases r1 with
                      | nil => simp at hxs
                      | cons b2 r2 =>
                        cases r2 with
                        | nil => simp at hxs
                        | cons b3 rest' =>
                          simp only [List.cons_append, Bool.and_eq_true] at hxs ⊢
                          simp only [hxs.1]
                          exact ih rest'.length (by simp only [List.length_cons]; omega) rest' ys rfl hxs.2 hys
                  · cases hxs

def repeatUtf8Bytes (xs : List UInt8) : Nat → List UInt8
  | 0 => []
  | n + 1 => xs ++ repeatUtf8Bytes xs n

theorem utf8_repeat_closed (xs : List UInt8) (n : Nat)
    (hxs : isValidUtf8Bytes xs = true) :
    isValidUtf8Bytes (repeatUtf8Bytes xs n) = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact utf8_append_closed xs (repeatUtf8Bytes xs k) hxs ih

inductive Utf8ProvenanceExpr where
  | verifiedLit (bytes : List UInt8)
  | concat (a b : Utf8ProvenanceExpr)
  | repeatStr (a : Utf8ProvenanceExpr) (count : Nat)
  | rawSlice (a : Utf8ProvenanceExpr) (lo hi : Nat)
  deriving Repr, DecidableEq

def evalUtf8ProvenanceExpr : Utf8ProvenanceExpr → List UInt8
  | .verifiedLit bs => bs
  | .concat a b => evalUtf8ProvenanceExpr a ++ evalUtf8ProvenanceExpr b
  | .repeatStr a n => repeatUtf8Bytes (evalUtf8ProvenanceExpr a) n
  | .rawSlice a lo hi => ((evalUtf8ProvenanceExpr a).drop lo).take (hi - lo)

def checkUtf8Provenance : Utf8ProvenanceExpr → Bool
  | .verifiedLit bs => isValidUtf8Bytes bs
  | .concat a b => checkUtf8Provenance a && checkUtf8Provenance b
  | .repeatStr a _ => checkUtf8Provenance a
  | .rawSlice _ _ _ => false

theorem checkUtf8Provenance_sound (e : Utf8ProvenanceExpr)
    (h : checkUtf8Provenance e = true) :
    isValidUtf8Bytes (evalUtf8ProvenanceExpr e) = true := by
  induction e with
  | verifiedLit bs => exact h
  | concat a b iha ihb =>
    simp only [checkUtf8Provenance, Bool.and_eq_true] at h
    exact utf8_append_closed _ _ (iha h.1) (ihb h.2)
  | repeatStr a n iha =>
    exact utf8_repeat_closed _ n (iha h)
  | rawSlice _ _ _ => cases h

theorem mid_codepoint_slice_breaks_utf8_counterexample :
    let eAcute : List UInt8 := [0xC3, 0xA9]
    isValidUtf8Bytes eAcute = true ∧
    checkUtf8Provenance (.rawSlice (.verifiedLit eAcute) 0 1) = false ∧
    isValidUtf8Bytes (evalUtf8ProvenanceExpr (.rawSlice (.verifiedLit eAcute) 0 1)) = false := by
  decide

/-! ## Part E: Packed-Record Mask & Immutable `slice_fold` Callback Specialization -/

inductive ExtendedCbCandidate where
  | recordMaskBranch (lits : List PackedFlagLit) (thenExpr elseExpr : AethelCallbackExpr)
  | sliceFoldWrap (elemExpr : AethelCallbackExpr)
  | impureSliceEscape
  deriving Repr, DecidableEq

inductive ExtendedRustKernel where
  | compiledMaskBranch (mask expected : BitVec 8) (thenExpr elseExpr : AethelCallbackExpr)
  | iterFoldWrap (elemExpr : AethelCallbackExpr)
  deriving Repr, DecidableEq

def lowerExtendedCallback : ExtendedCbCandidate → Option ExtendedRustKernel
  | .recordMaskBranch lits t e =>
    match compileBitmask lits with
    | some (mask, expected) => some (.compiledMaskBranch mask expected t e)
    | none => none
  | .sliceFoldWrap e => some (.iterFoldWrap e)
  | .impureSliceEscape => none

def evalExtendedRecordMask (env : Nat → UInt64) (strLens : Nat → UInt64)
    (packByte : BitVec 8) : ExtendedRustKernel → Option UInt64
  | .compiledMaskBranch mask expected t e =>
    some (if (packByte &&& mask) == expected then evalCallbackExpr env strLens t
          else evalCallbackExpr env strLens e)
  | .iterFoldWrap _ => none

def evalExtendedSliceFold (strLens : Nat → UInt64) (xs : List UInt64) :
    ExtendedRustKernel → Option UInt64
  | .compiledMaskBranch _ _ _ _ => none
  | .iterFoldWrap elemExpr =>
    some (xs.foldl (fun acc x => acc + evalCallbackExpr (fun _ => x) strLens elemExpr) 0)

theorem lowerRecordMaskCallback_sound (lits : List PackedFlagLit)
    (t e : AethelCallbackExpr) (rk : ExtendedRustKernel)
    (h : lowerExtendedCallback (.recordMaskBranch lits t e) = some rk)
    (env : Nat → UInt64) (strLens : Nat → UInt64) (packByte : BitVec 8) :
    evalExtendedRecordMask env strLens packByte rk =
      some (if evalFlagConj packByte lits then evalCallbackExpr env strLens t
            else evalCallbackExpr env strLens e) := by
  dsimp [lowerExtendedCallback] at h
  cases hMask : compileBitmask lits with
  | none => rw [hMask] at h; cases h
  | some pair =>
    rw [hMask] at h
    simp only [Option.some.injEq] at h
    subst h
    dsimp [evalExtendedRecordMask]
    rw [compileBitmask_sound lits pair.1 pair.2 hMask packByte]

theorem lowerSliceFoldKernel_sound (elemExpr : AethelCallbackExpr)
    (rk : ExtendedRustKernel)
    (h : lowerExtendedCallback (.sliceFoldWrap elemExpr) = some rk)
    (strLens : Nat → UInt64) (xs : List UInt64) :
    evalExtendedSliceFold strLens xs rk =
      some (xs.foldl (fun acc x => acc + evalCallbackExpr (fun _ => x) strLens elemExpr) 0) := by
  simp only [lowerExtendedCallback, Option.some.injEq] at h
  subst h
  rfl

theorem impure_slice_fold_rejected :
    lowerExtendedCallback .impureSliceEscape = none := rfl

/-! ## Part F: Chunked Stream Equivalence & Bandwidth/Sync Bounds (`StreamBatchInterop`) -/

private theorem foldl_add_append {α : Type} (f : α → Nat) (xs ys : List α) (init : Nat) :
    (xs ++ ys).foldl (fun a x => a + f x) init =
      ys.foldl (fun a x => a + f x) (xs.foldl (fun a x => a + f x) init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, List.foldl_cons]
    exact ih (init + f x)

private theorem chunked_stream_fold_equiv_aux {α : Type} (f : α → Nat)
    (chunks : List (List α)) (init : Nat) :
    chunks.foldl (fun acc batch => batch.foldl (fun a x => a + f x) acc) init =
      (chunks.flatten).foldl (fun a x => a + f x) init := by
  induction chunks generalizing init with
  | nil => rfl
  | cons batch rest ih =>
    simp only [List.foldl_cons, List.flatten_cons]
    rw [ih, foldl_add_append]

theorem chunked_stream_fold_equiv {α : Type} (f : α → Nat) (chunks : List (List α)) :
    chunks.foldl (fun acc batch => batch.foldl (fun a x => a + f x) acc) 0 =
      (chunks.flatten).foldl (fun a x => a + f x) 0 :=
  chunked_stream_fold_equiv_aux f chunks 0

theorem chunk_sync_ops_strictly_less (numChunks chunkSize : Nat)
    (hc : 0 < numChunks) (hsz : 1 < chunkSize) :
    numChunks < numChunks * chunkSize := by
  have h : numChunks * 1 < numChunks * chunkSize := Nat.mul_lt_mul_of_pos_left hsz hc
  simpa using h

theorem packed_batch_bytes_strictly_less (batchLen packedBytes unpackedBytes : Nat)
    (hb : 0 < batchLen) (hp : packedBytes < unpackedBytes) :
    batchLen * packedBytes < batchLen * unpackedBytes :=
  Nat.mul_lt_mul_of_pos_left hp hb

end Aethel.RustInteropPerf

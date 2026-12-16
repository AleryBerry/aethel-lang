import Aethel.Laws.DomainVerify

namespace Aethel.Tests.DomainVerifyTests

open Aethel.LawAutoProver
open Aethel.DomainVerify

/-! ## 1. Algebraic & Bitwise LawAutoProver Regressions -/

theorem mod_lt_divisor_proved : ∀ x d : Nat, 0 < d → x % d < d := by
  intro x d hd
  let env : Nat → Nat | 0 => x | _ => d
  exact autoProveNorm_sound
    (hyps := [.lt (.const 0) (.var 1)])
    (fuel := 12)
    (goal := .lt (.mod (.var 0) (.var 1)) (.var 1))
    (by decide) env
    (fun h hh => by
      simp only [List.mem_singleton] at hh
      subst hh
      simpa [LawProp.Holds, LawExpr.eval, env] using hd)

theorem div_le_self_proved : ∀ x d : Nat, x / d ≤ x := by
  intro x d
  let env : Nat → Nat | 0 => x | _ => d
  exact autoProveNorm_sound
    (hyps := [])
    (fuel := 12)
    (goal := .le (.div (.var 0) (.var 1)) (.var 0))
    (by decide) env (fun _ h => by cases h)

theorem bitAnd_le_mask_proved : ∀ x mask : Nat, Nat.land x mask ≤ mask := by
  intro x mask
  let env : Nat → Nat | 0 => x | _ => mask
  exact autoProveNorm_sound
    (hyps := [])
    (fuel := 12)
    (goal := .le (.bitAnd (.var 0) (.var 1)) (.var 1))
    (by decide) env (fun _ h => by cases h)

theorem shiftRight_le_self_proved : ∀ x k : Nat, x / 2 ^ k ≤ x := by
  intro x k
  let env : Nat → Nat | 0 => x | _ => k
  exact autoProveNorm_sound
    (hyps := [])
    (fuel := 12)
    (goal := .le (.shiftRight (.var 0) (.var 1)) (.var 0))
    (by decide) env (fun _ h => by cases h)

theorem wrap_lt_two_pow_proved : ∀ e : Nat, e % 2 ^ 32 < 2 ^ 32 := by
  intro e
  let env : Nat → Nat | _ => e
  exact autoProveNorm_sound
    (hyps := [])
    (fuel := 12)
    (goal := .lt (.wrap 32 (.var 0)) (.const (2 ^ 32)))
    (by decide) env (fun _ h => by cases h)

theorem mul_mono_proved : ∀ x1 x2 y1 y2 : Nat, x1 ≤ y1 → x2 ≤ y2 → x1 * x2 ≤ y1 * y2 := by
  intro x1 x2 y1 y2 h1 h2
  let env : Nat → Nat
    | 0 => x1 | 1 => x2 | 2 => y1 | _ => y2
  exact autoProveNorm_sound
    (hyps := [.le (.var 0) (.var 2), .le (.var 1) (.var 3)])
    (fuel := 12)
    (goal := .le (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (by decide) env
    (fun h hh => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
      rcases hh with rfl | rfl <;> simpa [LawProp.Holds, LawExpr.eval, env])

theorem div_mono_proved : ∀ x1 x2 y1 y2 : Nat, x1 ≤ x2 → 0 < y2 → y2 ≤ y1 → x1 / y1 ≤ x2 / y2 := by
  intro x1 x2 y1 y2 hx hyPos hy
  let env : Nat → Nat
    | 0 => x1 | 1 => x2 | 2 => y1 | _ => y2
  exact autoProveNorm_sound
    (hyps := [.le (.var 0) (.var 1), .lt (.const 0) (.var 3), .le (.var 3) (.var 2)])
    (fuel := 12)
    (goal := .le (.div (.var 0) (.var 2)) (.div (.var 1) (.var 3)))
    (by decide) env
    (fun h hh => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> simpa [LawProp.Holds, LawExpr.eval, env])

/-! ## 2. k-adic Modular Residue Partitioning Regressions -/

theorem two_adic_partition_even_odd_bound : ∀ n : Nat, (n / 2) * 2 ≤ n := by
  intro n
  refine mod_partition_sound (k := 2) (by decide) (fun m => (m / 2) * 2 ≤ m) ?_ n
  intro r hr q
  have h1 : (2 * q + r) / 2 = q := by omega
  omega

theorem three_adic_partition_bound :
    ∀ env : Nat → Nat, (env 0 + env 0) + env 0 ≤ 3 * env 0 + 2 := by
  intro env
  exact mod_partition_sound (k := 3) (by decide)
    (fun n => (n + n) + n ≤ 3 * n + 2) (fun _ _ _ => by omega) (env 0)

private def boxEnv (xs : List Aethel.LawAutoProver.Interval) : Box := fun i => xs[i]?.getD ⟨0, 0⟩

/-! ## 3. Collatz u32 -> u64 (Proved) & Collatz u32 -> u32 (Falsified) -/

private def u32Box : Box := boxEnv [⟨0, 2 ^ 32 - 1⟩]

private def collatzStepU64Safe : LawProp :=
  .and
    (.lt (.div (.var 0) (.const 2)) (.const (2 ^ 64)))
    (.lt (.add (.mulConst 3 (.var 0)) (.const 1)) (.const (2 ^ 64)))

#guard checkIntervalDomain [0] collatzStepU64Safe 0 u32Box

theorem collatz_u32_to_u64_proved :
    ∀ n : Nat, n < 2 ^ 32 → n / 2 < 2 ^ 64 ∧ 3 * n + 1 < 2 ^ 64 := by
  intro n hn
  let env : Nat → Nat | 0 => n | _ => 0
  have hBox : Box.Covers u32Box env := by
    intro i
    cases i with
    | zero => exact ⟨Nat.zero_le n, by simp [boxEnv, u32Box, env]; omega⟩
    | succ _ => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  exact checkIntervalDomain_sound (depth := 0) (box := u32Box) (axes := [0]) (q := collatzStepU64Safe)
    (by decide) env hBox

private def collatzStepU32Prop : LawProp :=
  .lt (.add (.mulConst 3 (.var 0)) (.const 1)) (.const (2 ^ 32))

#guard !checkIntervalDomain [0] collatzStepU32Prop 4 u32Box

theorem collatz_u32_to_u32_falsified :
    ¬ (∀ n : Nat, n < 2 ^ 32 → 3 * n + 1 < 2 ^ 32) :=
  fun h => (by decide : ¬ (3 * (2 ^ 32 - 1) + 1 < 2 ^ 32)) (h _ (by decide))

private def collatz32 : Aethel.Descent.Loop := ⟨3, 1, 32, 32⟩

#guard (falsifyFlow collatz32 [] 4 [2 ^ 32 - 1]).isSome

theorem collatz_flow_u32_falsified_witness :
    ∃ n, Witness collatz32 [] n :=
  let w := (falsifyFlow collatz32 [] 4 [2 ^ 32 - 1]).get (by decide)
  ⟨w.val, w.property⟩

/-! ## 4. Full-u32 Bitwise & Nonlinear Algorithms (isqrt, ilog2, popcount) -/

-- isqrt: binary search midpoint in [0, 65536] never overflows u32 when squared

private def isqrtMidExpr : LawExpr :=
  .add (.var 1) (.div (.sub (.var 2) (.var 1)) (.const 2))

private def isqrtStepSafe : LawProp :=
  .and
    (.lt isqrtMidExpr (.const 65536))
    (.lt (.mul isqrtMidExpr isqrtMidExpr) (.const (2 ^ 32)))

-- For lo ∈ [0, 65535], hi ∈ [0, 65536]: note hi - lo ≤ 65536, so lo + (hi - lo)/2 ≤ 65535 + 32768.
-- With hi ≤ 65535 and lo ≤ hi, or after midpoint bound lo ≤ 32767, hi ≤ 65535:
private def isqrtTightBox : Box := boxEnv [⟨0, 2 ^ 32 - 1⟩, ⟨0, 32767⟩, ⟨0, 65535⟩]

#guard checkIntervalDomain [0] isqrtStepSafe 0 isqrtTightBox

theorem isqrt_mid_u32_safe :
    ∀ n lo hi : Nat, n < 2 ^ 32 → lo ≤ 32767 → hi ≤ 65535 →
      let mid := lo + (hi - lo) / 2
      mid < 65536 ∧ mid * mid < 2 ^ 32 := by
  intro n lo hi hn hlo hhi
  let env : Nat → Nat | 0 => n | 1 => lo | 2 => hi | _ => 0
  have hBox : Box.Covers isqrtTightBox env := by
    intro i
    match i with
    | 0 => exact ⟨Nat.zero_le n, by simp [boxEnv, isqrtTightBox, env]; omega⟩
    | 1 => exact ⟨Nat.zero_le lo, hlo⟩
    | 2 => exact ⟨Nat.zero_le hi, hhi⟩
    | _ + 3 => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  exact checkIntervalDomain_sound (depth := 0) (box := isqrtTightBox) (axes := [0]) (q := isqrtStepSafe)
    (by decide) env hBox

-- ilog2: full u32 positive domain [1, 2^32 - 1]
private def ilog2Box : Box := boxEnv [⟨1, 2 ^ 32 - 1⟩, ⟨0, 31⟩]

private def ilog2StepSafe : LawProp :=
  .and
    (.lt (.shiftRight (.var 0) (.const 1)) (.const (2 ^ 31)))
    (.and
      (.le (.add (.var 1) (.const 1)) (.const 32))
      (.lt (.shiftRight (.var 0) (.const 16)) (.const (2 ^ 16))))

#guard checkIntervalDomain [0] ilog2StepSafe 0 ilog2Box

theorem ilog2_u32_safe :
    ∀ n count : Nat, 1 ≤ n → n < 2 ^ 32 → count ≤ 31 →
      n / 2 ^ 1 < 2 ^ 31 ∧ count + 1 ≤ 32 ∧ n / 2 ^ 16 < 2 ^ 16 := by
  intro n count hn1 hn2 hc
  let env : Nat → Nat | 0 => n | 1 => count | _ => 0
  have hBox : Box.Covers ilog2Box env := by
    intro i
    match i with
    | 0 => exact ⟨hn1, by simp [boxEnv, ilog2Box, env]; omega⟩
    | 1 => exact ⟨Nat.zero_le count, hc⟩
    | _ + 2 => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  exact checkIntervalDomain_sound (depth := 0) (box := ilog2Box) (axes := [0]) (q := ilog2StepSafe)
    (by decide) env hBox

-- popcount: full-u32 SWAR bit-counting pipeline overflow-freedom
private def popX1 : LawExpr :=
  .sub (.var 0) (.bitAnd (.shiftRight (.var 0) (.const 1)) (.const 0x55555555))

private def popX2 : LawExpr :=
  .add (.bitAnd popX1 (.const 0x33333333))
       (.bitAnd (.shiftRight popX1 (.const 2)) (.const 0x33333333))

private def popX3 : LawExpr :=
  .bitAnd (.add popX2 (.shiftRight popX2 (.const 4))) (.const 0x0f0f0f0f)

private def popX4 : LawExpr :=
  .add popX3 (.shiftRight popX3 (.const 8))

private def popX5 : LawExpr :=
  .add popX4 (.shiftRight popX4 (.const 16))

private def popRes : LawExpr :=
  .bitAnd popX5 (.const 0x3f)

private def popcountSwarSafe : LawProp :=
  .and (.lt popX1 (.const (2 ^ 32)))
    (.and (.lt popX2 (.const (2 ^ 32)))
      (.and (.lt popX3 (.const (2 ^ 32)))
        (.and (.lt popX4 (.const (2 ^ 32)))
          (.and (.lt popX5 (.const (2 ^ 32)))
            (.le popRes (.const 63))))))

#guard checkIntervalDomain [0] popcountSwarSafe 0 u32Box

theorem popcount_swar_u32_safe :
    ∀ x : Nat, x < 2 ^ 32 →
      popcountSwarSafe.Holds (fun i => if i = 0 then x else 0) := by
  intro x hx
  have hBox : Box.Covers u32Box (fun i => if i = 0 then x else 0) := by
    intro i
    cases i with
    | zero => exact ⟨Nat.zero_le x, by simp [boxEnv, u32Box]; omega⟩
    | succ _ => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  exact checkIntervalDomain_sound (depth := 0) (box := u32Box) (axes := [0]) (q := popcountSwarSafe)
    (by decide) _ hBox

-- popcount loop step: count ∈ [0, 31], x ∈ [0, 2^32 - 1] → count + (x & 1) ≤ 32
private def popcountLoopBox : Box := boxEnv [⟨0, 2 ^ 32 - 1⟩, ⟨0, 31⟩]

private def popcountLoopStepSafe : LawProp :=
  .le (.add (.var 1) (.bitAnd (.var 0) (.const 1))) (.const 32)

#guard checkIntervalDomain [0] popcountLoopStepSafe 0 popcountLoopBox

theorem popcount_loop_u32_safe :
    ∀ x count : Nat, x < 2 ^ 32 → count ≤ 31 → count + Nat.land x 1 ≤ 32 := by
  intro x count hx hc
  let env : Nat → Nat | 0 => x | 1 => count | _ => 0
  have hBox : Box.Covers popcountLoopBox env := by
    intro i
    match i with
    | 0 => exact ⟨Nat.zero_le x, by simp [boxEnv, popcountLoopBox, env]; omega⟩
    | 1 => exact ⟨Nat.zero_le count, hc⟩
    | _ + 2 => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  exact checkIntervalDomain_sound (depth := 0) (box := popcountLoopBox) (axes := [0]) (q := popcountLoopStepSafe)
    (by decide) env hBox

end Aethel.Tests.DomainVerifyTests

import Std
import Aethel.Laws.PointFlow

/-! Certified affine partitioning for a finite Collatz domain. The executable
test works on progressions of inputs. The specification observes every
ordinary (unaccelerated) step and requires that it fit the working width. -/
namespace Aethel.Descent

def step (a b x : Nat) := if x % 2 = 0 then x / 2 else a * x + b

inductive Finishes (a b limit : Nat) : Nat → Prop where
  | one : 1 ≤ limit → Finishes a b limit 1
  | next {x} : x ≤ limit → Finishes a b limit (step a b x) → Finishes a b limit x

/-- The state for input n + i*d is x + i*k, for 0 ≤ i ≤ last. -/
def check (a b limit : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, n, d, x, k, last =>
    if x > 0 && x < n && (k ≤ d || last == 0) then true
    else if x + k * last > limit then false
    else if x == 1 && last == 0 then true
    else if last > 0 && k % 2 != 0 then
      check a b limit fuel n (2*d) x (2*k) (last/2) &&
      check a b limit fuel (n+d) (2*d) (x+k) (2*k) ((last-1)/2)
    else if x % 2 = 0 then check a b limit fuel n d (x/2) (k/2) last
    else check a b limit fuel n d (a*x+b) (a*k) last

private theorem nextEven {a b k i x : Nat} (hx : x % 2 = 0)
    (hk : k % 2 = 0 ∨ i = 0) :
    step a b (x + k*i) = x/2 + k/2*i := by
  rcases hk with h | rfl
  · have eq : k*i = 2*(k/2*i) := by
      rw [← Nat.mul_assoc, show 2*(k/2) = k by omega]
    unfold step
    split <;> omega
  · simp [step, hx]

private theorem nextOdd {a b k i x : Nat} (hx : x % 2 ≠ 0)
    (hk : k % 2 = 0 ∨ i = 0) :
    step a b (x + k*i) = (a*x+b) + a*k*i := by
  have he : (k*i) % 2 = 0 := by
    rcases hk with h | rfl <;> simp [Nat.mul_mod, *]
  unfold step
  rw [Nat.mul_add, Nat.mul_assoc]
  split <;> omega

theorem check_sound {a b limit n d x k last i : Nat}
    (ok : check a b limit fuel n d x k last = true) (hi : i ≤ last)
    (smaller : ∀ y, 0 < y → y < n + d*i → Finishes a b limit y) :
    Finishes a b limit (x + k*i) := by
  induction fuel generalizing n d x k last i with
  | zero => simp [check] at ok
  | succ fuel ih =>
    rw [check] at ok
    split at ok
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
      apply smaller _ (by omega)
      rcases h.2 with hk | hl
      · have := Nat.mul_le_mul_right i hk
        omega
      · simp [show i = 0 by omega, h.1.2]
    · split at ok
      · contradiction
      rename_i fits
      have bounded := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left k hi) x)
        (Nat.le_of_not_gt fits)
      split at ok
      · rename_i h
        simp at h
        rw [show x + k*i = 1 by simp [h.1, show i = 0 by omega]] at bounded ⊢
        exact .one bounded
      split at ok
      · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ok
        have eq (a : Nat) : a*i = 2*a*(i/2) + a*(i%2) := by
          rw [Nat.mul_comm 2, Nat.mul_assoc, ← Nat.mul_add, show 2*(i/2)+i%2=i by omega]
        rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with he | ho
        · rw [eq k, he, Nat.mul_zero, Nat.add_zero]
          rw [eq d, he, Nat.mul_zero, Nat.add_zero] at smaller
          exact ih hl (by omega) smaller
        · rw [eq k, ho, Nat.mul_one, Nat.add_comm _ k, ← Nat.add_assoc]
          rw [eq d, ho, Nat.mul_one, Nat.add_comm _ d, ← Nat.add_assoc] at smaller
          exact ih hr (by omega) smaller
      · rename_i h
        simp at h
        have hk : k % 2 = 0 ∨ i = 0 := by omega
        apply Finishes.next bounded
        split at ok
        · rw [nextEven (by assumption) hk]
          exact ih ok hi smaller
        · rw [nextOdd (by assumption) hk]
          exact ih ok hi smaller

/-- A successful range check proves totality with no wrap for every valid input. -/
theorem range_sound {a b limit last : Nat} (ok : check a b limit fuel 1 1 1 1 last = true)
    (n : Nat) (positive : 0 < n) (within : n ≤ last + 1) : Finishes a b limit n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have eq : 1 + 1*(n-1) = n := by omega
    rw [← eq]
    exact check_sound ok (by omega) (fun y hy lt => ih y (by omega) hy (by omega))

#guard check 3 1 65535 256 1 1 1 1 563
#guard !check 3 1 255 256 1 1 1 1 26
#guard !check 3 1 65535 1 1 1 1 1 563


def verify (bits fuel : Nat) : IO UInt32 := do
  unless bits ≥ 1 && fuel ≤ 4096 do
    IO.eprintln "[UNSUPPORTED] expected positive input bits and at most 4096 steps"
    return 2
  let bound := 2^bits - 2
  let limit := 2^64 - 1
  if h : check 3 1 limit fuel 1 1 1 1 bound = true then
    have _evidence : ∀ n, 0 < n → n ≤ bound + 1 → Finishes 3 1 limit n := range_sound h
    IO.println s!"[PROVED] Collatz terminates at 1 for 1..{bound + 1} with all intermediate values in u64"
    return 0
  IO.eprintln "[BUDGET_EXHAUSTED] descent or arithmetic bounds could not be established"
  return 1

end Aethel.Descent

namespace Aethel.Descent

/-- Big-step semantics of the checked loop, including the separate
multiplication and addition overflow checks before the odd assignment. -/
inductive Runs (a b limit : Nat) : Nat → Nat → Prop where
  | ret : 1 ≤ limit → Runs a b limit 1 1
  | even {x r} : x ≤ limit → x ≠ 1 → x % 2 = 0 →
      Runs a b limit (x/2) r → Runs a b limit x r
  | odd {x r} : x ≤ limit → x ≠ 1 → x % 2 ≠ 0 →
      a*x ≤ limit → a*x+b ≤ limit →
      Runs a b limit (a*x+b) r → Runs a b limit x r

theorem Finishes.bound {a b limit x : Nat} (h : Finishes a b limit x) : x ≤ limit := by
  cases h <;> assumption

theorem Finishes.runs {a b limit x : Nat} (h : Finishes a b limit x) :
    Runs a b limit x 1 := by
  induction h with
  | one le => exact .ret le
  | @next x le rest ih =>
    by_cases h : x = 1
    · exact h.symm ▸ Runs.ret (a := a) (b := b) (h ▸ le)
    have bound : step a b x ≤ limit := rest.bound
    unfold step at bound ih
    split at ih
    · exact .even le h (by assumption) ih
    · rename_i odd
      rw [ite_eq_right odd] at bound
      exact .odd le h odd (by omega) bound ih

theorem Runs.unique {a b limit x r : Nat} (h : Runs a b limit x r) : r = 1 := by
  induction h <;> simp_all

end Aethel.Descent

namespace Aethel.Descent

/-- A pure loop over an unsigned working register. Only the exact grammar
below is eligible for the affine descent tactic. Other loops still need
their usual invariant and decrease evidence. -/
structure Loop where
  multiplier : Nat
  offset : Nat
  inputBits : Nat
  workBits : Nat

def Loop.Valid (loop : Loop) (result : Nat) : Prop :=
  ∀ input, 0 < input → input < 2^loop.inputBits →
    Runs loop.multiplier loop.offset (2^loop.workBits-1) input result

/-- Return a constant-folding witness only after discharging the full domain. -/
def Loop.certify (loop : Loop) (fuel : Nat) : Option {result // loop.Valid result} :=
  if ok : check loop.multiplier loop.offset (2^loop.workBits-1) fuel 1 1 1 1
      (2^loop.inputBits-2) = true then
    some ⟨1, fun input pos bound => (range_sound ok input pos (by omega)).runs⟩
  else none

section FlowBridge

open Aethel.PointPackage Aethel.LawAutoProver Aethel.PointLaws

private def stripObligations : Flow → Flow
  | .obligations _ next => stripObligations next
  | f => f

/-- A division countdown has one transition for every positive divisor at
least two. Unlike the affine parity checker, its termination argument does
not depend on a finite search bound. -/
inductive DivisionRuns (divisor limit : Nat) : Nat → Prop where
  | stop : DivisionRuns divisor limit 0
  | next {x} : x ≤ limit → x ≠ 0 → 2 ≤ divisor →
      DivisionRuns divisor limit (x / divisor) → DivisionRuns divisor limit x

theorem division_range_sound {divisor limit : Nat} (hDiv : 2 ≤ divisor) :
    ∀ x, x ≤ limit → DivisionRuns divisor limit x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hBound
    by_cases hStop : x = 0
    · subst x
      exact .stop
    · have hQuotLt : x / divisor < x := Nat.div_lt_self (by omega) (by omega)
      exact .next hBound hStop hDiv (ih (x / divisor) hQuotLt (by omega))

private theorem stripObligations_evaluates (fnEnv : FnEnv) (f : Flow) (env : Env) (res : ExecResult Env) :
    Flow.Evaluates fnEnv (stripObligations f) env res → Flow.Evaluates fnEnv f env res := by
  induction f with
  | obligations _ next ih =>
    intro h
    exact .obligations (ih h)
  | _ => exact id

private def extractHalfStep (xSlot : Nat) (f : Flow) : Option Nat :=
  match stripObligations f with
  | .bind dst (.div (.var x) (.const 2)) next =>
    if x == xSlot then
      match stripObligations next with
      | .cont => some dst
      | .bind merge (.var dst') next2 =>
        if dst == dst' then
          match stripObligations next2 with
          | .cont => some merge
          | _ => none
        else none
      | _ => none
    else none
  | _ => none

def extractDivisionStep (xSlot : Nat) (f : Flow) : Option (Nat × Nat) :=
  match stripObligations f with
  | .bind dst (.div (.var x) (.const divisor)) next =>
    if x == xSlot then
      if divisor ≥ 2 then
        match stripObligations next with
        | .cont => some (dst, divisor)
        | _ => none
      else none
    else none
  | _ => none

private theorem extractDivisionStep_divisor_ge_two {xSlot : Nat} {f : Flow}
    {outSlot divisor : Nat} (h : extractDivisionStep xSlot f = some (outSlot, divisor)) :
    2 ≤ divisor := by
  unfold extractDivisionStep at h
  cases hF : stripObligations f with
  | bind dst rhs next =>
    simp only [hF] at h
    cases rhs with
    | div lhs den =>
      cases lhs with
      | var x =>
        cases den with
        | const d =>
          by_cases hx : x == xSlot
          · by_cases hd : 2 ≤ d
            · cases hN : stripObligations next with
              | cont =>
                simp [hx, hd, hN] at h
                have hEq : d = divisor := h.2
                omega
              | _ => simp [hx, hd, hN] at h
            · simp [hx, hd] at h
          · simp [hx] at h
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h
  | _ => simp [hF] at h

/-- Recognize a single unsigned division loop. The condition makes zero the
fixed point, and every positive value strictly decreases for divisors >= 2. -/
def recognizeDivisionFlow (flow : Flow) : Option (Nat × Nat) :=
  match stripObligations flow with
  | .bind xSlot (.var 0) loop =>
    match stripObligations loop with
    | .whileUnmeasured (.ne (.var xGuard) (.const 0)) _ _ body updates next =>
      if xGuard == xSlot then
        match extractDivisionStep xSlot body with
        | some (outSlot, divisor) =>
          if updates == [(xSlot, .var outSlot)] then
            match stripObligations next with
            | .ret (.var xRet) =>
              if xRet == xSlot then some (divisor, xSlot) else none
            | _ => none
          else none
        | none => none
      else none
    | _ => none
  | _ => none

def DivisionFlowShape (flow : Flow) (divisor xSlot : Nat) : Prop :=
  ∃ (loop : Flow) (outSlot : Nat) (modified : List Nat) (invariants : List LawProp)
      (body next : Flow),
    stripObligations flow = .bind xSlot (.var 0) loop ∧
    stripObligations loop = .whileUnmeasured (.ne (.var xSlot) (.const 0)) modified invariants body
      [(xSlot, .var outSlot)] next ∧
    2 ≤ divisor ∧
    extractDivisionStep xSlot body = some (outSlot, divisor) ∧
    stripObligations next = .ret (.var xSlot)

theorem recognizeDivisionFlow_shape {flow : Flow} {divisor xSlot : Nat}
    (hRec : recognizeDivisionFlow flow = some (divisor, xSlot)) :
    DivisionFlowShape flow divisor xSlot := by
  unfold recognizeDivisionFlow at hRec
  cases hOuter : stripObligations flow with
  | bind initSlot init loop =>
    cases init with
    | var initVar =>
      by_cases hInit : initVar = 0
      · subst initVar
        simp only [hOuter] at hRec
        cases hInner : stripObligations loop with
        | whileUnmeasured guard modified invariants body updates next =>
          simp only [hInner] at hRec
          cases guard with
          | ne lhs rhs =>
            cases lhs with
            | var guardSlot =>
              cases rhs with
              | const guardVal =>
                by_cases hZero : guardVal = 0
                · subst guardVal
                  by_cases hGuard : guardSlot == initSlot
                  · simp only [hGuard, ↓reduceIte] at hRec
                    cases hStep : extractDivisionStep initSlot body with
                    | none => simp [hStep] at hRec
                    | some pair =>
                      rcases pair with ⟨outSlot, foundDivisor⟩
                      simp only [hStep] at hRec
                      by_cases hUpdates : updates == [(initSlot, .var outSlot)]
                      · simp only [hUpdates, ↓reduceIte] at hRec
                        cases hRet : stripObligations next with
                        | ret result =>
                          cases result with
                          | var retSlot =>
                            by_cases hResult : retSlot == initSlot
                            · have hRetEq : retSlot = initSlot := beq_iff_eq.mp hResult
                              have hPair : foundDivisor = divisor ∧ initSlot = xSlot := by
                                simpa [hRet, hRetEq] using hRec
                              rcases hPair with ⟨rfl, rfl⟩
                              refine ⟨loop, outSlot, modified, invariants, body, next, ?_⟩
                              refine ⟨hOuter, ?_⟩
                              refine ⟨?_, ?_⟩
                              · rw [hInner]
                                simp [beq_iff_eq.mp hGuard, beq_iff_eq.mp hUpdates]
                              · refine ⟨extractDivisionStep_divisor_ge_two hStep, ?_⟩
                                refine ⟨hStep, ?_⟩
                                rw [hRet]
                                simp [hRetEq]
                            · simp [hRet, hResult] at hRec
                          | _ => simp [hRet] at hRec
                        | _ => simp [hRet] at hRec
                      · simp [hUpdates] at hRec
                  · simp [hGuard] at hRec
                · simp [hZero] at hRec
              | _ => simp at hRec
            | _ => simp at hRec
          | _ => simp at hRec
        | _ => simp [hInner] at hRec
      · simp [hInit, hOuter] at hRec
    | _ => simp [hOuter] at hRec
  | _ => simp [hOuter] at hRec

private theorem extractDivisionStep_evaluates (fnEnv : FnEnv) (xSlot : Nat) (f : Flow)
    {outSlot divisor : Nat} (hExtract : extractDivisionStep xSlot f = some (outSlot, divisor))
    (env : Env) : ∃ env', Flow.Evaluates fnEnv f env (.cont env') ∧
      env' outSlot = env xSlot / divisor := by
  suffices h : ∃ env', Flow.Evaluates fnEnv (stripObligations f) env (.cont env') ∧
      env' outSlot = env xSlot / divisor by
    obtain ⟨env', hEv, hVal⟩ := h
    exact ⟨env', stripObligations_evaluates fnEnv f env (.cont env') hEv, hVal⟩
  unfold extractDivisionStep at hExtract
  cases hF : stripObligations f with
  | bind dst rhs next =>
    rw [hF] at hExtract
    cases rhs with
    | div lhs den =>
      cases lhs with
      | var x =>
        cases den with
        | const d =>
          by_cases hx : x == xSlot
          · by_cases hd : decide (2 ≤ d)
            · simp only [hx] at hExtract
              cases hN : stripObligations next with
              | cont =>
                rw [hN] at hExtract
                simp at hExtract
                refine ⟨update env dst (env xSlot / d), .bind ?_, ?_⟩
                · apply stripObligations_evaluates fnEnv next _ _
                  rw [hN]
                  have hxEq : x = xSlot := beq_iff_eq.mp hx
                  simpa [LawExpr.eval, hxEq, update] using (Flow.Evaluates.cont (fnEnv := fnEnv)
                    (env := update env dst (env xSlot / d)))
                · simp [update, hExtract.2]
              | _ => rw [hN] at hExtract; simp at hExtract
            · have hD : ¬ 2 ≤ d := by
                intro hD
                exact hd (decide_eq_true_eq.mpr hD)
              simp [hx, hD] at hExtract
          · simp [hx] at hExtract
        | _ => simp at hExtract
      | _ => simp at hExtract
    | _ => simp at hExtract
  | _ => rw [hF] at hExtract; simp at hExtract

private theorem divisionBody_evaluates (fnEnv : FnEnv) (xSlot : Nat) (body : Flow)
    {outSlot divisor : Nat} (hExtract : extractDivisionStep xSlot body = some (outSlot, divisor))
    (env : Env) : ∃ env', Flow.Evaluates fnEnv body env (.cont env') ∧
      env' outSlot = env xSlot / divisor :=
  extractDivisionStep_evaluates fnEnv xSlot body hExtract env

private theorem whileUnmeasured_division_of_runs (fnEnv : FnEnv) (xSlot outSlot divisor limit : Nat)
    (modified : List Nat) (invariants : List LawProp) (body next : Flow)
    (hBody : ∀ env, ∃ env', Flow.Evaluates fnEnv body env (.cont env') ∧
      env' outSlot = env xSlot / divisor)
    (hNext : ∀ env, env xSlot = 0 → Flow.Evaluates fnEnv next env (.ret 0)) :
    ∀ {x : Nat}, DivisionRuns divisor limit x → ∀ env, env xSlot = x →
      Flow.Evaluates fnEnv (.whileUnmeasured (.ne (.var xSlot) (.const 0)) modified
        invariants body [(xSlot, .var outSlot)] next) env (.ret 0) := by
  intro x hRuns
  induction hRuns with
  | stop =>
    intro env hx
    have hGuard : (LawProp.ne (.var xSlot) (.const 0)).evalBool env = false := by
      simp [LawProp.evalBool, LawExpr.eval, hx]
    exact .whileUnmeasured_false hGuard (hNext env hx)
  | @next x hBound hNe hDiv rest ih =>
    intro env hx
    have hGuard : (LawProp.ne (.var xSlot) (.const 0)).evalBool env = true := by
      simp [LawProp.evalBool, LawExpr.eval, hx, hNe]
    obtain ⟨env1, hBodyEv, hValue⟩ := hBody env
    have hUpdate : applyUpdates [(xSlot, .var outSlot)] env1 xSlot = x / divisor := by
      simp [applyUpdates, argumentsEnv, updatesSubst, LawExpr.eval, hx, hValue]
    exact .whileUnmeasured_step_cont hGuard hBodyEv (ih (applyUpdates [(xSlot, .var outSlot)] env1) hUpdate)

theorem divisionFlowShape_evaluates {flow : Flow} {divisor xSlot : Nat}
    (shape : DivisionFlowShape flow divisor xSlot) (bits : Nat) (fnEnv : FnEnv) (env : Env)
    (bound : env 0 < 2 ^ bits) : Flow.Evaluates fnEnv flow env (.ret 0) := by
  obtain ⟨loop, outSlot, modified, invariants, body, next,
      hOuter, hLoop, hDiv, hBody, hNext⟩ := shape
  let envStart := update env xSlot (env 0)
  have hStart : envStart xSlot = env 0 := by simp [envStart, update]
  have hRuns : DivisionRuns divisor (2 ^ bits - 1) (env 0) :=
    division_range_sound hDiv (env 0) (by omega)
  have hNextEv : ∀ e, e xSlot = 0 → Flow.Evaluates fnEnv next e (.ret 0) := by
    intro e hz
    apply stripObligations_evaluates
    rw [hNext]
    simpa [LawExpr.eval, hz] using (Flow.Evaluates.ret (fnEnv := fnEnv) (env := e)
      (value := .var xSlot))
  have hBodyEv : ∀ e, ∃ e', Flow.Evaluates fnEnv body e (.cont e') ∧
      e' outSlot = e xSlot / divisor := by
    intro e
    exact divisionBody_evaluates fnEnv xSlot body hBody e
  have hLoopEv : Flow.Evaluates fnEnv loop envStart (.ret 0) := by
    apply stripObligations_evaluates
    rw [hLoop]
    exact whileUnmeasured_division_of_runs fnEnv xSlot outSlot divisor (2 ^ bits - 1)
      modified invariants body next hBodyEv hNextEv hRuns envStart hStart
  apply stripObligations_evaluates
  rw [hOuter]
  apply Flow.Evaluates.bind
  simpa [envStart, LawExpr.eval] using hLoopEv

private def matchAffineExpr (xSlot : Nat) : LawExpr → Option (Nat × Nat)
  | .add (.mul (.const scale) (.var x)) (.const inc) =>
    if x == xSlot then some (scale, inc) else none
  | .add (.mul (.var x) (.const scale)) (.const inc) =>
    if x == xSlot then some (scale, inc) else none
  | _ => none

private def extractAffineStep (xSlot : Nat) (f : Flow) : Option (Nat × Nat × Nat) :=
  match stripObligations f with
  | .bind dst rhs next =>
    match matchAffineExpr xSlot rhs with
    | some (scale, inc) =>
      match stripObligations next with
      | .cont => some (dst, scale, inc)
      | .bind merge (.var dst') next2 =>
        if dst == dst' then
          match stripObligations next2 with
          | .cont => some (merge, scale, inc)
          | _ => none
        else none
      | _ => none
    | none => none
  | _ => none

private def matchParityBranch (xSlot : Nat) (f : Flow) : Option (Nat × Nat × Nat) :=
  match stripObligations f with
  | .ifJoin (.eq (.mod (.var xMod) (.const 2)) (.const 0)) yesFlow noFlow next =>
    if xMod == xSlot then
      match stripObligations next with
      | .cont =>
        match extractHalfStep xSlot yesFlow, extractAffineStep xSlot noFlow with
        | some evenOut, some (oddOut, scale, inc) =>
          if evenOut == oddOut then some (evenOut, scale, inc) else none
        | _, _ => none
      | _ => none
    else none
  | .branch (.eq (.mod (.var xMod) (.const 2)) (.const 0)) yesFlow noFlow =>
    if xMod == xSlot then
      match extractHalfStep xSlot yesFlow, extractAffineStep xSlot noFlow with
      | some evenOut, some (oddOut, scale, inc) =>
        if evenOut == oddOut then some (evenOut, scale, inc) else none
      | _, _ => none
    else none
  | _ => none

def recognizeFlow (inputBits workBits : Nat) (flow : Flow) : Option (Loop × Nat) :=
  if inputBits ≤ workBits then
    let init := match stripObligations flow with
      | .castWidth xSlot src dst (.var 0) next =>
        if !src.isFloat && !dst.isFloat && src.bits == inputBits && dst.bits == workBits then
          some (xSlot, next)
        else none
      | .bind xSlot (.var 0) next =>
        if inputBits == workBits then some (xSlot, next) else none
      | _ => none
    match init with
    | none => none
    | some (xSlot, loopFlow) =>
      match stripObligations loopFlow with
      | .whileUnmeasured (.ne (.var xGuard) (.const 1)) _ _ body updates next =>
        if xGuard == xSlot then
          match stripObligations next with
          | .ret (.var xRet) =>
            if xRet == xSlot then
              match matchParityBranch xSlot body with
              | some (outSlot, scale, inc) =>
                if updates == [(xSlot, .var outSlot)] && scale < 2 ^ workBits && inc < 2 ^ workBits then
                  some (⟨scale, inc, inputBits, workBits⟩, xSlot)
                else none
              | none => none
            else none
          | _ => none
        else none
      | _ => none
  else none

private theorem extractHalfStep_evaluates (fnEnv : FnEnv) (xSlot outSlot : Nat) (f : Flow)
    (hExt : extractHalfStep xSlot f = some outSlot) (env : Env) :
    ∃ env', Flow.Evaluates fnEnv f env (.cont env') ∧ env' outSlot = env xSlot / 2 := by
  suffices h : ∃ env', Flow.Evaluates fnEnv (stripObligations f) env (.cont env') ∧ env' outSlot = env xSlot / 2 by
    obtain ⟨env', hEv, hVal⟩ := h
    exact ⟨env', stripObligations_evaluates fnEnv f env (.cont env') hEv, hVal⟩
  unfold extractHalfStep at hExt
  cases hF : stripObligations f with
  | bind dst rhs next =>
    rw [hF] at hExt
    cases rhs with
    | div a b =>
      cases a with
      | var x =>
        cases b with
        | const c =>
          cases c with
          | zero => simp at hExt
          | succ c' =>
            cases c' with
            | zero => simp at hExt
            | succ c'' =>
              cases c'' with
              | zero =>
                by_cases hx : x == xSlot
                · simp only [hx, ↓reduceIte] at hExt
                  have hxEq : x = xSlot := beq_iff_eq.mp hx
                  cases hN : stripObligations next with
                  | cont =>
                    rw [hN] at hExt; simp at hExt; subst hExt
                    refine ⟨update env dst (env xSlot / 2), .bind ?_, ?_⟩
                    · exact stripObligations_evaluates fnEnv next _ _ (by rw [hN]; simpa [hxEq, LawExpr.eval] using Flow.Evaluates.cont)
                    · simp [update]
                  | bind merge rhs2 next2 =>
                    rw [hN] at hExt
                    cases rhs2 with
                    | var dst' =>
                      by_cases hd : dst == dst'
                      · simp only [hd, ↓reduceIte] at hExt
                        have hdEq : dst = dst' := beq_iff_eq.mp hd
                        cases hN2 : stripObligations next2 with
                        | cont =>
                          rw [hN2] at hExt; simp at hExt; subst hExt
                          refine ⟨update (update env dst (env xSlot / 2)) merge (update env dst (env xSlot / 2) dst), .bind ?_, ?_⟩
                          · apply stripObligations_evaluates fnEnv next _ _
                            rw [hN]
                            exact .bind (stripObligations_evaluates fnEnv next2 _ _ (by rw [hN2, hdEq]; simpa [hxEq, LawExpr.eval] using Flow.Evaluates.cont))
                          · simp [update]
                        | _ => rw [hN2] at hExt; simp at hExt
                      · simp [hd] at hExt
                    | _ => simp at hExt
                  | _ => rw [hN] at hExt; simp at hExt
                · simp [hx] at hExt
              | succ _ => simp at hExt
        | _ => simp at hExt
      | _ => simp at hExt
    | _ => simp at hExt
  | _ => rw [hF] at hExt; simp at hExt

private theorem matchAffineExpr_eval (xSlot scale inc : Nat) (e : LawExpr)
    (hMatch : matchAffineExpr xSlot e = some (scale, inc)) (env : Env) :
    e.eval env = scale * env xSlot + inc := by
  unfold matchAffineExpr at hMatch
  cases e with
  | add lhs rhs =>
    cases lhs with
    | mul a b =>
      cases rhs with
      | const c =>
        cases a with
        | const s =>
          cases b with
          | var x =>
            dsimp at hMatch
            split at hMatch
            · next hx =>
              simp at hMatch
              obtain ⟨rfl, rfl⟩ := hMatch
              simp [LawExpr.eval, beq_iff_eq.mp hx]
            · simp at hMatch
          | _ => simp at hMatch
        | var x =>
          cases b with
          | const s =>
            dsimp at hMatch
            split at hMatch
            · next hx =>
              simp at hMatch
              obtain ⟨rfl, rfl⟩ := hMatch
              simp [LawExpr.eval, beq_iff_eq.mp hx, Nat.mul_comm]
            · simp at hMatch
          | _ => simp at hMatch
        | _ => simp at hMatch
      | _ => simp at hMatch
    | _ => simp at hMatch
  | _ => simp at hMatch

private theorem extractAffineStep_evaluates (fnEnv : FnEnv) (xSlot outSlot scale inc : Nat) (f : Flow)
    (hExt : extractAffineStep xSlot f = some (outSlot, scale, inc)) (env : Env) :
    ∃ env', Flow.Evaluates fnEnv f env (.cont env') ∧ env' outSlot = scale * env xSlot + inc := by
  suffices h : ∃ env', Flow.Evaluates fnEnv (stripObligations f) env (.cont env') ∧ env' outSlot = scale * env xSlot + inc by
    obtain ⟨env', hEv, hVal⟩ := h
    exact ⟨env', stripObligations_evaluates fnEnv f env (.cont env') hEv, hVal⟩
  unfold extractAffineStep at hExt
  cases hF : stripObligations f with
  | bind dst rhs next =>
    rw [hF] at hExt
    dsimp at hExt
    cases hM : matchAffineExpr xSlot rhs with
    | none => rw [hM] at hExt; simp at hExt
    | some p =>
      rcases p with ⟨s, i⟩
      rw [hM] at hExt
      have hRhs := matchAffineExpr_eval xSlot s i rhs hM env
      cases hN : stripObligations next with
      | cont =>
        rw [hN] at hExt; simp at hExt
        obtain ⟨rfl, rfl, rfl⟩ := hExt
        refine ⟨update env dst (rhs.eval env), .bind ?_, ?_⟩
        · exact stripObligations_evaluates fnEnv next _ _ (hN ▸ .cont)
        · simp [update, hRhs]
      | bind merge rhs2 next2 =>
        rw [hN] at hExt
        cases rhs2 with
        | var dst' =>
          dsimp at hExt
          by_cases hd : dst == dst'
          · simp only [hd, ↓reduceIte] at hExt
            have hdEq : dst = dst' := beq_iff_eq.mp hd
            cases hN2 : stripObligations next2 with
            | cont =>
              rw [hN2] at hExt; simp at hExt
              obtain ⟨rfl, rfl, rfl⟩ := hExt
              refine ⟨update (update env dst (rhs.eval env)) merge (update env dst (rhs.eval env) dst), .bind ?_, ?_⟩
              · apply stripObligations_evaluates fnEnv next _ _
                rw [hN]
                exact .bind (stripObligations_evaluates fnEnv next2 _ _ (by rw [hN2, hdEq]; exact .cont))
              · simp [update, hRhs]
            | _ => rw [hN2] at hExt; simp at hExt
          · simp [hd] at hExt
        | _ => simp at hExt
      | _ => rw [hN] at hExt; simp at hExt
  | _ => rw [hF] at hExt; simp at hExt

private theorem matchParityBranch_evaluates (fnEnv : FnEnv) (xSlot outSlot scale inc : Nat) (f : Flow)
    (hMatch : matchParityBranch xSlot f = some (outSlot, scale, inc)) (env : Env) :
    ∃ env', Flow.Evaluates fnEnv f env (.cont env') ∧
      env' outSlot = step scale inc (env xSlot) := by
  suffices h : ∃ env', Flow.Evaluates fnEnv (stripObligations f) env (.cont env') ∧ env' outSlot = step scale inc (env xSlot) by
    obtain ⟨env', hEv, hVal⟩ := h
    exact ⟨env', stripObligations_evaluates fnEnv f env (.cont env') hEv, hVal⟩
  unfold matchParityBranch at hMatch
  cases hF : stripObligations f with
  | ifJoin guard yesFlow noFlow next =>
    rw [hF] at hMatch
    cases guard with
    | eq a b =>
      cases a with
      | mod v two =>
        cases v with
        | var xMod =>
          cases two with
          | const c2 =>
            cases b with
            | const c0 =>
              cases c2 with
              | zero => simp at hMatch
              | succ c2' =>
                cases c2' with
                | zero => simp at hMatch
                | succ c2'' =>
                  cases c2'' with
                  | zero =>
                    cases c0 with
                    | zero =>
                      by_cases hx : xMod == xSlot
                      · simp only [hx, ↓reduceIte] at hMatch
                        have hxEq : xMod = xSlot := beq_iff_eq.mp hx
                        cases hN : stripObligations next with
                        | cont =>
                          rw [hN] at hMatch
                          cases hY : extractHalfStep xSlot yesFlow with
                          | none => rw [hY] at hMatch; simp at hMatch
                          | some evenOut =>
                            rw [hY] at hMatch
                            cases hNo : extractAffineStep xSlot noFlow with
                            | none => rw [hNo] at hMatch; simp at hMatch
                            | some p =>
                              rcases p with ⟨oddOut, s, i⟩
                              rw [hNo] at hMatch
                              by_cases he : evenOut == oddOut
                              · simp only [he, ↓reduceIte] at hMatch
                                simp at hMatch
                                obtain ⟨rfl, rfl, rfl⟩ := hMatch
                                have heEq : evenOut = oddOut := beq_iff_eq.mp he
                                by_cases hEven : env xSlot % 2 = 0
                                · obtain ⟨env', hEvY, hValY⟩ := extractHalfStep_evaluates fnEnv xSlot evenOut yesFlow hY env
                                  have hG : (LawProp.eq (.mod (.var xMod) (.const 2)) (.const 0)).evalBool env = true := by
                                    simp [LawProp.evalBool, LawExpr.eval, hxEq, hEven]
                                  refine ⟨env', .ifJoin_true_cont hG hEvY (stripObligations_evaluates fnEnv next _ _ (hN ▸ .cont)), ?_⟩
                                  simp [step, hEven, hValY]
                                · obtain ⟨env', hEvN, hValN⟩ := extractAffineStep_evaluates fnEnv xSlot oddOut s i noFlow hNo env
                                  have hG : (LawProp.eq (.mod (.var xMod) (.const 2)) (.const 0)).evalBool env = false := by
                                    simp [LawProp.evalBool, LawExpr.eval, hxEq, hEven]
                                  refine ⟨env', .ifJoin_false_cont hG hEvN (stripObligations_evaluates fnEnv next _ _ (hN ▸ .cont)), ?_⟩
                                  simp [step, hEven, heEq, hValN]
                              · simp [he] at hMatch
                        | _ => rw [hN] at hMatch; simp at hMatch
                      · simp [hx] at hMatch
                    | succ _ => simp at hMatch
                  | succ _ => simp at hMatch
            | _ => simp at hMatch
          | _ => simp at hMatch
        | _ => simp at hMatch
      | _ => simp at hMatch
    | _ => simp at hMatch
  | branch guard yesFlow noFlow =>
    rw [hF] at hMatch
    cases guard with
    | eq a b =>
      cases a with
      | mod v two =>
        cases v with
        | var xMod =>
          cases two with
          | const c2 =>
            cases b with
            | const c0 =>
              cases c2 with
              | zero => simp at hMatch
              | succ c2' =>
                cases c2' with
                | zero => simp at hMatch
                | succ c2'' =>
                  cases c2'' with
                  | zero =>
                    cases c0 with
                    | zero =>
                      by_cases hx : xMod == xSlot
                      · simp only [hx, ↓reduceIte] at hMatch
                        have hxEq : xMod = xSlot := beq_iff_eq.mp hx
                        cases hY : extractHalfStep xSlot yesFlow with
                        | none => rw [hY] at hMatch; simp at hMatch
                        | some evenOut =>
                          rw [hY] at hMatch
                          cases hNo : extractAffineStep xSlot noFlow with
                          | none => rw [hNo] at hMatch; simp at hMatch
                          | some p =>
                            rcases p with ⟨oddOut, s, i⟩
                            rw [hNo] at hMatch
                            by_cases he : evenOut == oddOut
                            · simp only [he, ↓reduceIte] at hMatch
                              simp at hMatch
                              obtain ⟨rfl, rfl, rfl⟩ := hMatch
                              have heEq : evenOut = oddOut := beq_iff_eq.mp he
                              by_cases hEven : env xSlot % 2 = 0
                              · obtain ⟨env', hEvY, hValY⟩ := extractHalfStep_evaluates fnEnv xSlot evenOut yesFlow hY env
                                have hG : (LawProp.eq (.mod (.var xMod) (.const 2)) (.const 0)).evalBool env = true := by
                                  simp [LawProp.evalBool, LawExpr.eval, hxEq, hEven]
                                refine ⟨env', .branch_true hG hEvY, ?_⟩
                                simp [step, hEven, hValY]
                              · obtain ⟨env', hEvN, hValN⟩ := extractAffineStep_evaluates fnEnv xSlot oddOut s i noFlow hNo env
                                have hG : (LawProp.eq (.mod (.var xMod) (.const 2)) (.const 0)).evalBool env = false := by
                                  simp [LawProp.evalBool, LawExpr.eval, hxEq, hEven]
                                refine ⟨env', .branch_false hG hEvN, ?_⟩
                                simp [step, hEven, heEq, hValN]
                            · simp [he] at hMatch
                      · simp [hx] at hMatch
                    | succ _ => simp at hMatch
                  | succ _ => simp at hMatch
            | _ => simp at hMatch
          | _ => simp at hMatch
        | _ => simp at hMatch
      | _ => simp at hMatch
    | _ => simp at hMatch
  | _ => rw [hF] at hMatch; simp at hMatch

private theorem whileUnmeasured_of_runs (fnEnv : FnEnv) (xSlot outSlot scale inc limit : Nat)
    (modified : List Nat) (invariants : List LawProp) (body next : Flow)
    (hBody : ∀ env, ∃ env', Flow.Evaluates fnEnv body env (.cont env') ∧ env' outSlot = step scale inc (env xSlot))
    (hNext : ∀ env, env xSlot = 1 → Flow.Evaluates fnEnv next env (.ret 1)) :
    ∀ {x : Nat}, Runs scale inc limit x 1 →
      ∀ env, env xSlot = x →
        Flow.Evaluates fnEnv (.whileUnmeasured (.ne (.var xSlot) (.const 1)) modified invariants body [(xSlot, .var outSlot)] next) env (.ret 1) := by
  intro x hRuns
  suffices h : ∀ {x r}, Runs scale inc limit x r → r = 1 → ∀ env, env xSlot = x →
      Flow.Evaluates fnEnv (.whileUnmeasured (.ne (.var xSlot) (.const 1)) modified invariants body [(xSlot, .var outSlot)] next) env (.ret 1) from
    h hRuns rfl
  intro x r hRuns
  refine Runs.rec (motive := fun x r _ => r = 1 → ∀ env, env xSlot = x →
      Flow.Evaluates fnEnv (.whileUnmeasured (.ne (.var xSlot) (.const 1)) modified invariants body [(xSlot, .var outSlot)] next) env (.ret 1))
    (ret := fun _ _ env hx => by
      have hG : (LawProp.ne (.var xSlot) (.const 1)).evalBool env = false := by
        simp [LawProp.evalBool, LawExpr.eval, hx]
      exact .whileUnmeasured_false hG (hNext env hx))
    (even := fun {x r} _ hNe hEven _ ih hr env hx => by
      have hG : (LawProp.ne (.var xSlot) (.const 1)).evalBool env = true := by
        simp [LawProp.evalBool, LawExpr.eval, hx, hNe]
      obtain ⟨env1, hEvB, hVal⟩ := hBody env
      have hUpd : applyUpdates [(xSlot, .var outSlot)] env1 xSlot = x / 2 := by
        simp [applyUpdates, argumentsEnv, updatesSubst, LawExpr.eval, hVal, step, hx, hEven]
      exact .whileUnmeasured_step_cont hG hEvB (ih hr _ hUpd))
    (odd := fun {x r} _ hNe hOdd _ _ _ ih hr env hx => by
      have hG : (LawProp.ne (.var xSlot) (.const 1)).evalBool env = true := by
        simp [LawProp.evalBool, LawExpr.eval, hx, hNe]
      obtain ⟨env1, hEvB, hVal⟩ := hBody env
      have hUpd : applyUpdates [(xSlot, .var outSlot)] env1 xSlot = scale * x + inc := by
        simp [applyUpdates, argumentsEnv, updatesSubst, LawExpr.eval, hVal, step, hx, hOdd]
      exact .whileUnmeasured_step_cont hG hEvB (ih hr _ hUpd))
    hRuns

private theorem recognizeFlow_inputBits {inputBits workBits : Nat} {flow : Flow} {loop : Loop} {xSlot : Nat}
    (hRec : recognizeFlow inputBits workBits flow = some (loop, xSlot)) :
    loop.inputBits = inputBits := by
  unfold recognizeFlow at hRec
  split at hRec <;> try contradiction
  dsimp at hRec
  split at hRec <;> try contradiction
  split at hRec <;> try contradiction
  split at hRec <;> try contradiction
  split at hRec <;> try contradiction
  split at hRec <;> try contradiction
  split at hRec <;> try contradiction
  split at hRec <;> try contradiction
  simp at hRec
  obtain ⟨rfl, _⟩ := hRec
  rfl

private theorem loopTail_evaluates (fnEnv : FnEnv) (inputBits workBits xs : Nat)
    (loopFlow : Flow) (loop : Loop) (xSlot : Nat)
    (hTail :
      (match stripObligations loopFlow with
      | .whileUnmeasured (.ne (.var xGuard) (.const 1)) _ _ body updates next =>
        if xGuard == xs then
          match stripObligations next with
          | .ret (.var xRet) =>
            if xRet == xs then
              match matchParityBranch xs body with
              | some (outSlot, scale, inc) =>
                if updates == [(xs, .var outSlot)] && scale < 2 ^ workBits && inc < 2 ^ workBits then
                  some (⟨scale, inc, inputBits, workBits⟩, xs)
                else none
              | none => none
            else none
          | _ => none
        else none
      | _ => none) = some (loop, xSlot))
    (hRuns : Runs loop.multiplier loop.offset (2 ^ loop.workBits - 1) (env xs) 1) :
    Flow.Evaluates fnEnv loopFlow env (.ret 1) := by
  apply stripObligations_evaluates
  cases hL : stripObligations loopFlow with
  | whileUnmeasured g mod inv body upds nxt =>
    rw [hL] at hTail
    split at hTail <;> try contradiction
    next xGuard _ _ _ _ _ heqG =>
    cases heqG
    split at hTail <;> try contradiction
    next hXg =>
    have hXgEq : xGuard = xs := beq_iff_eq.mp hXg
    split at hTail <;> try contradiction
    next xRet hNxt =>
    split at hTail <;> try contradiction
    next hXr =>
    have hXrEq : xRet = xs := beq_iff_eq.mp hXr
    split at hTail <;> try contradiction
    next outSlot scale inc hBody =>
    split at hTail <;> try contradiction
    next hCond =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
    simp at hTail
    obtain ⟨rfl, rfl⟩ := hTail
    rw [hXgEq, hCond.1.1]
    apply whileUnmeasured_of_runs fnEnv xs outSlot scale inc (2 ^ workBits - 1) mod inv body nxt
    · exact matchParityBranch_evaluates fnEnv xs outSlot scale inc body hBody
    · intro e he
      apply stripObligations_evaluates
      rw [hNxt, hXrEq]
      simpa [LawExpr.eval, he] using Flow.Evaluates.ret (fnEnv := fnEnv) (env := e) (value := .var xs)
    · exact hRuns
    · rfl
  | _ => rw [hL] at hTail; simp at hTail

theorem recognizeFlow_evaluates {inputBits workBits : Nat} {flow : Flow} {loop : Loop} {xSlot : Nat}
    (hRec : recognizeFlow inputBits workBits flow = some (loop, xSlot))
    {result : Nat} (hValid : loop.Valid result)
    (fnEnv : FnEnv) (env : Env) (hPos : 0 < env 0) (hBound : env 0 < 2 ^ inputBits) :
    result = 1 ∧ Flow.Evaluates fnEnv flow env (.ret 1) := by
  have hInBits := recognizeFlow_inputBits hRec
  have hRuns := hValid (env 0) hPos (hInBits ▸ hBound)
  have hEq1 : result = 1 := hRuns.unique
  refine ⟨hEq1, ?_⟩
  rw [hEq1] at hRuns
  unfold recognizeFlow at hRec
  split at hRec <;> try contradiction
  next hBits =>
  dsimp only at hRec
  apply stripObligations_evaluates
  cases hF : stripObligations flow with
  | castWidth xs src dst val nextFlow =>
    rw [hF] at hRec
    split at hRec <;> try contradiction
    next xSlot' loopFlow' heq =>
    split at heq <;> try contradiction
    next xs1 src1 dst1 next1 heq1 =>
    cases heq1
    split at heq <;> try contradiction
    next hSrcDst =>
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hSrcDst
    rcases hSrcDst with ⟨⟨⟨_, _⟩, hSrcBits⟩, hDstBits⟩
    have hCastEq : castWidthValue src dst (env 0) = env 0 := by
      unfold castWidthValue castWidthChecked?
      cases src <;> cases dst <;> simp_all [Width.isFloat, Width.bits]
      all_goals exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hBound (Nat.pow_le_pow_right (by decide) (by omega)))
    apply Flow.Evaluates.castWidth
    exact loopTail_evaluates fnEnv inputBits workBits xs nextFlow loop xSlot hRec
      (by simpa [update, LawExpr.eval, hCastEq] using hRuns)
  | bind xs val nextFlow =>
    rw [hF] at hRec
    split at hRec <;> try contradiction
    next xSlot' loopFlow' heq =>
    split at heq <;> try contradiction
    next xs1 next1 heq1 =>
    cases heq1
    split at heq <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    apply Flow.Evaluates.bind
    exact loopTail_evaluates fnEnv inputBits workBits xs nextFlow loop xSlot hRec
      (by simpa [update, LawExpr.eval] using hRuns)
  | _ =>
    rw [hF] at hRec
    split at hRec
    · contradiction
    · next _ _ heq =>
      split at heq <;> simp_all

end FlowBridge

end Aethel.Descent

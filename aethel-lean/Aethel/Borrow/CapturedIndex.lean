import Aethel.Borrow.AffineIndex
import Aethel.Borrow.IndexedBorrow

namespace Aethel.CacheLayout

open Core Functional Structured

/-- Captures refer to immutable typed locals. Literal operands and every addition execute at byte width. -/
inductive CapturedIndex (ctx : List Ty) where
  | literal (value : Nat)
  | localByte (localVar : Var ctx .byte)
  | add (left right : CapturedIndex ctx)

def CapturedIndex.expr : CapturedIndex ctx → IdxExpr
  | .literal value => .const value
  | .localByte slot => .value slot.index
  | .add left right => .add left.expr right.expr

def CapturedIndex.byte (env : Env ctx) : CapturedIndex ctx → UInt8
  | .literal value => UInt8.ofNat value
  | .localByte slot => env.get slot
  | .add left right => left.byte env + right.byte env

/-- The value identity is the de Bruijn position in the same environment as the machine operand. -/
def captureValuation : {ctx : List Ty} → Env ctx → Nat → Nat
  | [], _, _ => 0
  | .byte :: _, env, 0 => (env.get (.here : Var _ .byte)).toNat
  | _ :: _, _, 0 => 0
  | _ :: _, env, i+1 => captureValuation ⟨fun v => env.get (.there v)⟩ i

theorem captureValuation_at (slot : Var ctx .byte) (env : Env ctx) :
    captureValuation env slot.index = (env.get slot).toNat := by
  induction ctx with
  | nil => cases slot
  | cons ty ctx ih =>
    cases slot with
    | here => rfl
    | there outer =>
      simpa only [Var.index, captureValuation] using ih outer ⟨fun v => env.get (.there v)⟩

abbrev CapturedIndex.nat (env : Env ctx) (index : CapturedIndex ctx) : Nat :=
  index.expr.eval (captureValuation env)

theorem CapturedIndex.byte_exact {index : CapturedIndex ctx} {env : Env ctx}
    (fits : index.nat env < 256) : (index.byte env).toNat = index.nat env := by
  induction index with
  | literal value => exact Nat.mod_eq_of_lt fits
  | localByte slot => exact (captureValuation_at slot env).symm
  | add left right ihLeft ihRight =>
    change left.nat env + right.nat env < 256 at fits
    change (left.byte env + right.byte env).toNat = left.nat env + right.nat env
    rw [UInt8.toNat_add, ihLeft (by omega), ihRight (by omega), Nat.mod_eq_of_lt fits]

def CapturedIndex.upper (facts : BranchFacts ctx) : CapturedIndex ctx → Nat
  | .literal value => value
  | .localByte slot => (((facts.byteCandidates (.var slot)).map Fin.val).max?).getD 0
  | .add left right => left.upper facts + right.upper facts

theorem CapturedIndex.le_upper {facts : BranchFacts ctx} {env : Env ctx}
    (valid : facts.Valid env) (index : CapturedIndex ctx) : index.nat env ≤ index.upper facts := by
  induction index with
  | literal _ => exact Nat.le_refl _
  | localByte slot =>
    have possible := BranchFacts.byteCandidates_contains valid (.var slot)
    simpa only [nat, expr, IdxExpr.eval, captureValuation_at, upper, Term.eval, UInt8.toFin_val] using
      List.le_max?_getD_of_mem (k := 0) (List.mem_map_of_mem (f := Fin.val) possible)
  | add _ _ ihLeft ihRight => exact Nat.add_le_add ihLeft ihRight

structure CapturedFacts (ctx : List Ty) where
  guards : BranchFacts ctx := []
  order : OrderFactEnv := {}

def CapturedFacts.Valid (facts : CapturedFacts ctx) (env : Env ctx) : Prop :=
  facts.guards.Valid env ∧ facts.order.Valid (captureValuation env)

theorem CapturedFacts.empty_valid (env : Env ctx) : ({} : CapturedFacts ctx).Valid env := by
  simp [Valid, BranchFacts.Valid, OrderFactEnv.Valid, FactEnv.Valid]

private def CapturedFacts.learnOrder (order : OrderFactEnv) : Term ctx .bool → Bool → OrderFactEnv
  | .byteLt (.var x) (.var y), true => order.assumeLt x.index y.index
  | .byteLt (.var x) (.var y), false => order.assumeLe y.index x.index
  | .byteLe (.var x) (.var y), true => order.assumeLe x.index y.index
  | .byteLe (.var x) (.var y), false => order.assumeLt y.index x.index
  | .byteEq (.var x) (.var y), false =>
    { order with base := order.base.assumeNe (.value x.index) (.value y.index) }
  | .byteEq (.var x) (.var y), true => (order.assumeLe x.index y.index).assumeLe y.index x.index
  | _, _ => order

private theorem CapturedFacts.learnOrder_valid {order : OrderFactEnv} {env : Env ctx}
    {condition : Term ctx .bool} {result : Bool} (valid : order.Valid (captureValuation env))
    (observed : condition.eval env = result) :
    (learnOrder order condition result).Valid (captureValuation env) := by
  unfold learnOrder
  split
  · rename_i x y
    change decide ((env.get x).toNat < (env.get y).toNat) = true at observed
    exact OrderFactEnv.assumeLt_valid valid (by simpa only [captureValuation_at] using of_decide_eq_true observed)
  · rename_i x y
    change decide ((env.get x).toNat < (env.get y).toNat) = false at observed
    apply OrderFactEnv.assumeLe_valid valid
    simpa only [captureValuation_at] using Nat.le_of_not_lt (of_decide_eq_false observed)
  · rename_i x y
    change decide ((env.get x).toNat ≤ (env.get y).toNat) = true at observed
    exact OrderFactEnv.assumeLe_valid valid (by simpa only [captureValuation_at] using of_decide_eq_true observed)
  · rename_i x y
    change decide ((env.get x).toNat ≤ (env.get y).toNat) = false at observed
    apply OrderFactEnv.assumeLt_valid valid
    simpa only [captureValuation_at] using Nat.lt_of_not_ge (of_decide_eq_false observed)
  · rename_i x y
    change (env.get x == env.get y) = false at observed
    refine ⟨FactEnv.assumeNe_valid valid.1 ?_, valid.2⟩
    simpa only [IdxExpr.eval, captureValuation_at, ne_eq, UInt8.toNat_inj] using (beq_eq_false_iff_ne.mp observed)
  · rename_i x y
    change (env.get x == env.get y) = true at observed
    have equal := congrArg UInt8.toNat (beq_iff_eq.mp observed)
    apply OrderFactEnv.assumeLe_valid (OrderFactEnv.assumeLe_valid valid ?_) <;>
      simp only [captureValuation_at] <;> omega
  · exact valid

def CapturedFacts.learn (facts : CapturedFacts ctx) (condition : Term ctx .bool) (result : Bool) :
    CapturedFacts ctx :=
  ⟨facts.guards.learn condition result, learnOrder facts.order condition result⟩

theorem CapturedFacts.Valid.learn {facts : CapturedFacts ctx} {env : Env ctx}
    (valid : facts.Valid env) {condition : Term ctx .bool} {result : Bool} (observed : condition.eval env = result) :
    (facts.learn condition result).Valid env :=
  ⟨valid.1.learn observed, learnOrder_valid valid.2 observed⟩

def CapturedFacts.join (left right : CapturedFacts ctx) : CapturedFacts ctx :=
  ⟨left.guards.filter (· ∈ right.guards), left.order.join right.order⟩

theorem CapturedFacts.join_valid_left {left right : CapturedFacts ctx} {env : Env ctx}
    (valid : left.Valid env) : (left.join right).Valid env :=
  ⟨fun _ member => valid.1 _ (List.mem_filter.mp member).1, OrderFactEnv.join_valid_left valid.2⟩

theorem CapturedFacts.join_valid_right {left right : CapturedFacts ctx} {env : Env ctx}
    (valid : right.Valid env) : (left.join right).Valid env :=
  ⟨fun _ member => valid.1 _ (of_decide_eq_true (List.mem_filter.mp member).2),
    OrderFactEnv.join_valid_right valid.2⟩


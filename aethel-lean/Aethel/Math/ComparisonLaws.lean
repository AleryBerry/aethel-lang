import Std

namespace Aethel.ComparisonLaws

abbrev Equality (α : Type u) := α → α → Bool
abbrev Comparator (α : Type u) := α → α → Ordering

structure EqLaw {α : Type u} (eq : Equality α) : Prop where
  refl : ∀ x, eq x x = true
  symm : ∀ x y, eq x y = eq y x
  trans : ∀ x y z, eq x y = true → eq y z = true → eq x z = true

/-- A total preorder on values that induces a total order on Eq classes. -/
structure OrdLaw {α : Type u} (eq : Equality α) (compare : Comparator α) : Prop where
  equality : EqLaw eq
  equal_iff : ∀ x y, compare x y = .eq ↔ eq x y = true
  reverse : ∀ x y, compare x y = (compare y x).swap
  trans : ∀ x y z, compare x y ≠ .gt → compare y z ≠ .gt → compare x z ≠ .gt

def HashLaw {α : Type u} (eq : Equality α) (hash : α → UInt64) : Prop :=
  ∀ x y, eq x y = true → hash x = hash y

def selectMin {α : Type u} (compare : Comparator α) (x y : α) : α :=
  match compare x y with
  | .gt => y
  | _ => x

def selectMax {α : Type u} (compare : Comparator α) (x y : α) : α :=
  match compare x y with
  | .gt => x
  | _ => y

theorem selectMin_equal {α : Type u} {eq : Equality α} {compare : Comparator α}
    (law : OrdLaw eq compare) {x y : α} (equal : eq x y = true) :
    selectMin compare x y = x := by
  simp [selectMin, (law.equal_iff x y).mpr equal]

theorem selectMax_equal {α : Type u} {eq : Equality α} {compare : Comparator α}
    (law : OrdLaw eq compare) {x y : α} (equal : eq x y = true) :
    selectMax compare x y = y := by
  simp [selectMax, (law.equal_iff x y).mpr equal]

/-- The order on integer keys, with equality induced by the same key. -/
def compareInt (x y : Int) : Ordering :=
  if x < y then .lt else if y < x then .gt else .eq

private theorem compareInt_not_gt (x y : Int) :
    compareInt x y ≠ .gt ↔ x ≤ y := by
  by_cases lt : x < y <;> by_cases gt : y < x <;>
    simp [compareInt, lt, gt] <;> omega

theorem integerKeyOrder (key : α → Int) :
    OrdLaw (fun x y => decide (key x = key y)) (fun x y => compareInt (key x) (key y)) := by
  constructor
  · constructor
    · simp
    · intro x y
      by_cases h : key x = key y <;> simp [h, Ne.symm, Eq.symm]
    · intro x y z xy yz
      simp_all
  · intro x y
    by_cases lt : key x < key y <;> by_cases gt : key y < key x <;>
      simp [compareInt, lt, gt] <;> omega
  · intro x y
    by_cases lt : key x < key y <;> by_cases gt : key y < key x <;>
      simp [compareInt, lt, gt, Ordering.swap] <;> omega
  · intro x y z xy yz
    rw [compareInt_not_gt] at xy yz ⊢
    exact Int.le_trans xy yz

def sumEquality (left : Equality α) (right : Equality β) : Equality (Sum α β)
  | .inl x, .inl y => left x y
  | .inr x, .inr y => right x y
  | _, _ => false

def sumCompare (left : Comparator α) (right : Comparator β) : Comparator (Sum α β)
  | .inl x, .inl y => left x y
  | .inr x, .inr y => right x y
  | .inl _, .inr _ => .lt
  | .inr _, .inl _ => .gt

theorem sumEquality_law {left : Equality α} {right : Equality β}
    (l : EqLaw left) (r : EqLaw right) : EqLaw (sumEquality left right) := by
  constructor
  · intro x
    cases x <;> simp [sumEquality, l.refl, r.refl]
  · intro x y
    cases x <;> cases y <;> simp [sumEquality, l.symm, r.symm]
  · intro x y z xy yz
    cases x <;> cases y <;> cases z <;> simp_all [sumEquality]
    · exact l.trans _ _ _ xy yz
    · exact r.trans _ _ _ xy yz

theorem sumCompare_law {el : Equality α} {er : Equality β}
    {cl : Comparator α} {cr : Comparator β} (l : OrdLaw el cl) (r : OrdLaw er cr) :
    OrdLaw (sumEquality el er) (sumCompare cl cr) := by
  constructor
  · exact sumEquality_law l.equality r.equality
  · intro x y
    cases x <;> cases y <;> simp [sumCompare, sumEquality, l.equal_iff, r.equal_iff]
  · intro x y
    cases x <;> cases y
    · exact l.reverse _ _
    · rfl
    · rfl
    · exact r.reverse _ _
  · intro x y z xy yz
    cases x <;> cases y <;> cases z <;> simp_all [sumCompare]
    · exact l.trans _ _ _ xy yz
    · exact r.trans _ _ _ xy yz

theorem integerKeyHash (key : α → Int) (hash : Int → UInt64) :
    HashLaw (fun x y => decide (key x = key y)) (fun x => hash (key x)) := by
  intro x y eq
  exact congrArg hash (of_decide_eq_true eq)

theorem HashLaw.map {eq : Equality α} {hash : α → UInt64}
    (law : HashLaw eq hash) (mix : UInt64 → UInt64) :
    HashLaw eq (fun x => mix (hash x)) := by
  intro x y h
  exact congrArg mix (law x y h)

def sumHash (left : α → UInt64) (right : β → UInt64) : Sum α β → UInt64
  | .inl x => left x
  | .inr y => right y

theorem sumHash_law {el : Equality α} {er : Equality β}
    {hl : α → UInt64} {hr : β → UInt64} (l : HashLaw el hl) (r : HashLaw er hr) :
    HashLaw (sumEquality el er) (sumHash hl hr) := by
  intro x y eq
  cases x <;> cases y
  · exact l _ _ eq
  · contradiction
  · contradiction
  · exact r _ _ eq

end Aethel.ComparisonLaws

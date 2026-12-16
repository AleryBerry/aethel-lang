import Aethel.Math.Fixed64Conversions

/-! Checked semi-implicit Euler motion. Time, acceleration, position and velocity
are signed Q32.32 values. Each product rounds before its corresponding sum. -/
namespace Aethel.FixedMotion

open Fixed64

structure Vec2 where
  x : BitVec 64
  y : BitVec 64
  deriving Repr, DecidableEq

structure State where
  position : Vec2
  velocity : Vec2
  deriving Repr, DecidableEq

structure Input where
  acceleration : Vec2
  dt : BitVec 64
  deriving Repr, DecidableEq

private def advance (base rate dt : BitVec 64) : Except Error (BitVec 64) :=
  match mul rate dt with
  | .error e => .error e
  | .ok delta => add base delta

def integrate (base rate : Vec2) (dt : BitVec 64) : Except Error Vec2 :=
  match advance base.x rate.x dt with
  | .error e => .error e
  | .ok x =>
    match advance base.y rate.y dt with
    | .error e => .error e
    | .ok y => .ok ⟨x, y⟩

def step (s : State) (i : Input) : Except Error State :=
  match integrate s.velocity i.acceleration i.dt with
  | .error e => .error e
  | .ok velocity =>
    match integrate s.position velocity i.dt with
    | .error e => .error e
    | .ok position => .ok ⟨position, velocity⟩

/-- Characterize the displacement by signed integer differences alone. -/
def Integrated (base rate : Vec2) (dt : BitVec 64) (out : Vec2) : Prop :=
  NearestEven (rate.x.toInt * dt.toInt) scale (out.x.toInt - base.x.toInt) ∧
  NearestEven (rate.y.toInt * dt.toInt) scale (out.y.toInt - base.y.toInt)

def EulerStep (s : State) (i : Input) (out : State) : Prop :=
  Integrated s.velocity i.acceleration i.dt out.velocity ∧
  Integrated s.position out.velocity i.dt out.position

private theorem advance_correct {b r dt z : BitVec 64} (h : advance b r dt = .ok z) :
    NearestEven (r.toInt * dt.toInt) scale (z.toInt - b.toInt) := by
  unfold advance at h
  split at h <;> try contradiction
  rw [(add_ok_iff _ _ _).mp h, Int.add_comm, Int.add_sub_cancel]
  exact mul_nearest (by assumption)

theorem integrate_correct {base rate dt out} (h : integrate base rate dt = .ok out) :
    Integrated base rate dt out := by
  unfold integrate at h
  repeat' split at h <;> try contradiction
  cases h
  exact ⟨advance_correct (by assumption), advance_correct (by assumption)⟩

theorem step_correct {s i out} (h : step s i = .ok out) : EulerStep s i out := by
  unfold step at h
  repeat' split at h <;> try contradiction
  cases h
  exact ⟨integrate_correct (by assumption), integrate_correct (by assumption)⟩

def resume (start : Except Error State) (events : List Input) : Except Error State :=
  events.foldl (fun current i => current.bind (fun s => step s i)) start

def replay (s : State) (events : List Input) := resume (.ok s) events

theorem replay_append (s : State) (before after : List Input) :
    replay s (before ++ after) = resume (replay s before) after :=
  List.foldl_append

theorem rollback_replay {s saved : State} {before : List Input}
    (snapshot : replay s before = .ok saved) (after : List Input) :
    replay s (before ++ after) = replay saved after := by
  rw [replay_append, snapshot]
  rfl

/-- Round each product first and check every intermediate, even if the
    final magnitude would fit after cancellation or taking a square root. -/
def dot (a b : Vec2) : Except Error (BitVec 64) :=
  match mul a.x b.x with
  | .error e => .error e
  | .ok dx =>
    match mul a.y b.y with
    | .error e => .error e
    | .ok dy => add dx dy

def lengthSquared (v : Vec2) := dot v v

def length (v : Vec2) : Except Error (BitVec 64) :=
  match lengthSquared v with
  | .error e => .error e
  | .ok square => sqrt square

def RoundedDot (a b : Vec2) (z : Int) : Prop :=
  ∃ dx dy : BitVec 64, NearestEven (a.x.toInt * b.x.toInt) scale dx.toInt ∧
    NearestEven (a.y.toInt * b.y.toInt) scale dy.toInt ∧ z = dx.toInt + dy.toInt

theorem dot_correct {a b out} (h : dot a b = .ok out) : RoundedDot a b out.toInt := by
  unfold dot at h
  repeat' split at h <;> try contradiction
  rename_i dx hx _ dy hy
  exact ⟨dx, dy, mul_nearest hx, mul_nearest hy, (add_ok_iff _ _ _).mp h⟩

private theorem roundedSquare_nonneg {x z : Int} (h : NearestEven (x * x) scale z) :
    0 ≤ z := by
  have hx : 0 ≤ x * x := Int.natAbs_mul_self (a := x) ▸ Int.natCast_nonneg (x.natAbs * x.natAbs)
  simp only [NearestEven, scale] at h
  omega

theorem lengthSquared_correct {v out} (h : lengthSquared v = .ok out) :
    RoundedDot v v out.toInt ∧ 0 ≤ out.toInt := by
  refine ⟨dot_correct h, ?_⟩
  obtain ⟨_, _, hx, hy, eq⟩ := dot_correct h
  exact eq.symm ▸ Int.add_nonneg (roundedSquare_nonneg hx) (roundedSquare_nonneg hy)

def RoundedLength (v : Vec2) (z : Int) : Prop :=
  ∃ square : BitVec 64, RoundedDot v v square.toInt ∧ 0 ≤ square.toInt ∧ 0 ≤ z ∧
    IsNearestSqrt (square.toInt.toNat * scale) z.toNat

theorem length_correct {v out} (h : length v = .ok out) : RoundedLength v out.toInt := by
  unfold length at h
  split at h <;> try contradiction
  rename_i square hs
  obtain ⟨hd, hn⟩ := lengthSquared_correct hs
  obtain ⟨r, hr, prop⟩ := sqrt_correct square hn
  exact ⟨square, hd, hn, Except.ok.inj (hr.symm.trans h) ▸ prop⟩
end Aethel.FixedMotion

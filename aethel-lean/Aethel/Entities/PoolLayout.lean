import Aethel.Entities.PoolAllocation

/-! Byte addresses for the fixed pool. Field descriptors are supplied in Zig
MultiArrayList.sizes order (descending alignment, retaining declaration IDs).
Only positive-sized fields are dereferenced. A provenance token is scoped to
one successful init/deinit interval. The allocator and target ABI are inputs. -/
namespace Aethel.Entities.Pool.Layout

inductive Region where
  | sparse | dense | payload
  deriving DecidableEq

structure Pointer where
  brand : Nat
  region : Region
  addr : Nat
  deriving DecidableEq

structure View where
  ptr : Pointer
  count : Nat
  stride : Nat
  width : Nat
  alignment : Nat
  deriving DecidableEq

def View.atRow (v : View) (i : Nat) : Pointer :=
  { v.ptr with addr := v.ptr.addr + i * v.stride }

def View.get (v : View) (i : Nat) : Option Pointer :=
  if i < v.count then some (v.atRow i) else none

def View.project (v : View) (offset width alignment : Nat) : View :=
  { v with ptr := { v.ptr with addr := v.ptr.addr + offset }, width, alignment }

def View.Valid (v : View) (lo hi : Nat) : Prop :=
  lo ≤ v.ptr.addr ∧ lo + v.count * v.stride ≤ hi ∧
  0 < v.width ∧ v.ptr.addr + v.width ≤ lo + v.stride ∧ 0 < v.alignment ∧
  v.alignment ∣ v.ptr.addr ∧ v.alignment ∣ v.stride

variable {v : View} {lo hi i j : Nat}

theorem View.row_safe (h : v.Valid lo hi) (idx : i < v.count) :
    v.get i = some (v.atRow i) ∧ (v.atRow i).brand = v.ptr.brand ∧
    (v.atRow i).region = v.ptr.region ∧ lo ≤ (v.atRow i).addr ∧
    (v.atRow i).addr + v.width ≤ hi ∧ v.alignment ∣ (v.atRow i).addr := by
  refine ⟨by simp [get, idx], rfl, rfl, Nat.le_trans h.1 (Nat.le_add_right ..), ?_,
    Nat.dvd_add h.2.2.2.2.2.1 (Nat.dvd_mul_left_of_dvd h.2.2.2.2.2.2 i)⟩
  have bound := Nat.mul_le_mul_right v.stride (Nat.succ_le_of_lt idx)
  simp only [Nat.succ_mul, Valid, atRow] at *
  omega

theorem View.rows_disjoint (h : v.Valid lo hi) (lt : i < j) :
    (v.atRow i).addr + v.width ≤ (v.atRow j).addr := by
  have bound := Nat.mul_le_mul_right v.stride (Nat.succ_le_of_lt lt)
  simp only [Nat.succ_mul, Valid, atRow] at *
  omega

theorem View.project_valid (h : v.Valid lo hi) {o w a : Nat}
    (size : 0 < w) (inside : o + w ≤ v.width) (pos : 0 < a)
    (align : a ∣ v.alignment) (offset : a ∣ o) :
    (v.project o w a).Valid lo hi :=
  ⟨Nat.le_trans h.1 (Nat.le_add_right ..), h.2.1, size,
   Nat.le_trans (Nat.add_assoc .. ▸ Nat.add_le_add_left inside v.ptr.addr) h.2.2.2.1,
   pos, Nat.dvd_add (Nat.dvd_trans align h.2.2.2.2.2.1) offset,
   Nat.dvd_trans align h.2.2.2.2.2.2⟩

theorem View.project_address (o w a : Nat) :
    ((v.project o w a).atRow i).addr = (v.atRow i).addr + o := by
  simp [project, atRow, Nat.add_right_comm]

theorem View.reject (h : v.count ≤ i) : v.get i = none := by
  simp [get, Nat.not_lt.mpr h]

structure Field where
  tag : Nat
  size : Nat
  alignment : Nat
  cached : Nat
  deriving DecidableEq

def colBytes (f : Field) (n : Nat) : Nat := ((f.size * n + 63) / 64) * 64

theorem le_colBytes (f : Field) (n : Nat) : f.size * n ≤ colBytes f n := by
  unfold colBytes
  omega

theorem colBytes_dvd (f : Field) (n : Nat) : 64 ∣ colBytes f n := by
  unfold colBytes
  exact ⟨(f.size * n + 63) / 64, Nat.mul_comm _ _⟩

def bytes (fs : List Field) (n : Nat) := (fs.map (fun f => colBytes f n)).sum

def checkCache (n base : Nat) : List Field → Bool
  | [] => true
  | f :: fs => f.cached == base && checkCache n (base + colBytes f n) fs

def Exact (n base : Nat) (fs : List Field) : Prop :=
  ∀ pre f post, fs = pre ++ f :: post → f.cached = base + bytes pre n

theorem cache_exact {n base : Nat} {fs : List Field} (h : checkCache n base fs = true) :
    Exact n base fs := by
  intro pre f post eq
  subst fs
  induction pre generalizing base with
  | nil => simpa [bytes, checkCache] using (Bool.and_eq_true_iff.mp h).1
  | cons g pre ih =>
    simpa [bytes, Nat.add_assoc] using
      ih (base := base + colBytes g n) (Bool.and_eq_true_iff.mp h).2

private theorem bytes_append (pre post : List Field) (f : Field) (n : Nat) :
    bytes (pre ++ f :: post) n = bytes pre n + colBytes f n + bytes post n := by
  simp [bytes, List.map_append, List.sum_append, Nat.add_assoc]

structure Descriptor extends Allocation.Reservation where
  slots : Nat
  rows : Nat
  payload : Nat
  fields : List Field

def Descriptor.sparse (d : Descriptor) : View :=
  ⟨⟨d.brand, .sparse, d.slots⟩, d.capacity, 8, 8, 8⟩

def Descriptor.dense (d : Descriptor) : View :=
  ⟨⟨d.brand, .dense, d.rows⟩, d.capacity, 4, 4, 4⟩

def Descriptor.column (d : Descriptor) (f : Field) (len : Nat) : View :=
  ⟨⟨d.brand, .payload, f.cached⟩, len, f.size, f.size, f.alignment⟩

def View.stop (v : View) := v.ptr.addr + v.count * v.stride

def Apart (x y : View) : Prop := x.stop ≤ y.ptr.addr ∨ y.stop ≤ x.ptr.addr

def limit : Nat := 18446744073709551615

def Descriptor.block (d : Descriptor) : View :=
  ⟨⟨d.brand, .payload, d.payload⟩, bytes d.fields d.payloadCapacity, 1, 1, 1⟩

def Descriptor.Bounds (d : Descriptor) : Prop :=
  d.capacity ≤ d.payloadCapacity ∧ d.sparse.stop ≤ limit ∧ d.dense.stop ≤ limit ∧
  d.block.stop ≤ limit ∧ 64 ∣ d.slots ∧ 64 ∣ d.rows ∧ 64 ∣ d.payload ∧
  Apart d.sparse d.dense ∧ Apart d.sparse d.block ∧ Apart d.dense d.block

def Suitable (f : Field) : Prop :=
  0 < f.size ∧ 0 < f.alignment ∧ 64 ∣ f.cached ∧ f.alignment ∣ f.cached ∧ f.alignment ∣ f.size

def Ordered (f g : Field) : Prop := f.tag ≠ g.tag ∧ g.alignment ≤ f.alignment

def Descriptor.Valid (d : Descriptor) : Prop :=
  d.Bounds ∧ Exact d.payloadCapacity d.payload d.fields ∧
  d.fields.Pairwise Ordered ∧ ∀ f ∈ d.fields, Suitable f

instance (d : Descriptor) : Decidable d.Bounds := by unfold Descriptor.Bounds Apart; infer_instance
instance (f : Field) : Decidable (Suitable f) := by unfold Suitable; infer_instance
instance (f g : Field) : Decidable (Ordered f g) := by unfold Ordered; infer_instance

def check (d : Descriptor) : Bool :=
  decide d.Bounds && checkCache d.payloadCapacity d.payload d.fields &&
  decide (d.fields.Pairwise Ordered) && d.fields.all (fun f => decide (Suitable f))

variable {d : Descriptor}

theorem check_sound (h : check d = true) : d.Valid := by
  simp [check, List.all_eq_true] at h
  exact ⟨h.1.1.1, cache_exact h.1.1.2, h.1.2, h.2⟩

theorem metadata_valid (h : d.Valid) :
    d.sparse.Valid d.slots d.sparse.stop ∧ d.dense.Valid d.rows d.dense.stop :=
  ⟨⟨Nat.le_refl _, Nat.le_refl _, by simp [Descriptor.sparse], by simp [Descriptor.sparse],
      by simp [Descriptor.sparse], Nat.dvd_trans (by decide : 8 ∣ 64) h.1.2.2.2.2.1,
      by simp [Descriptor.sparse]⟩,
   ⟨Nat.le_refl _, Nat.le_refl _, by simp [Descriptor.dense], by simp [Descriptor.dense],
      by simp [Descriptor.dense], Nat.dvd_trans (by decide : 4 ∣ 64) h.1.2.2.2.2.2.1,
      by simp [Descriptor.dense]⟩⟩

theorem column_valid (h : d.Valid) {f : Field} (mem : f ∈ d.fields)
    {len : Nat} (le : len ≤ d.payloadCapacity) :
    (d.column f len).Valid f.cached (f.cached + d.payloadCapacity * f.size) ∧
    d.payload ≤ f.cached ∧ f.cached + d.payloadCapacity * f.size ≤ d.block.stop := by
  obtain ⟨size, pos, _, addr, stride⟩ := h.2.2.2 f mem
  obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
  have hCached := h.2.1 pre f post eq
  have hBytes := bytes_append pre post f d.payloadCapacity
  have hCol := le_colBytes f d.payloadCapacity
  have hLenMul : len * f.size ≤ d.payloadCapacity * f.size := Nat.mul_le_mul_right f.size le
  have hOneMul : f.size ≤ d.payloadCapacity * f.size + f.size := by omega
  refine ⟨⟨Nat.le_refl _, by simp [Descriptor.column]; omega, size, ?_, pos, addr, stride⟩, ?_, ?_⟩
  · simp [Descriptor.column]
  · rw [hCached]
    exact Nat.le_add_right ..
  · simp only [Descriptor.block, View.stop, Nat.mul_one]
    rw [← eq] at hBytes
    rw [hCached, hBytes]
    rw [Nat.mul_comm d.payloadCapacity f.size]
    omega

def insertDesc (x : Field) : List Field → List Field
  | [] => [x]
  | y :: ys => if y.alignment ≤ x.alignment then x :: y :: ys else y :: insertDesc x ys

def zigOrder (fs : List Field) : List Field :=
  (fs.filter (fun f => decide (0 < f.size))).foldr insertDesc []

def place (n base : Nat) : List Field → List Field
  | [] => []
  | f :: fs => { f with cached := base } :: place n (base + colBytes f n) fs

theorem insertDesc_perm (x : Field) (fs : List Field) :
    (insertDesc x fs).Perm (x :: fs) := by
  induction fs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertDesc
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem zigOrder_perm (fs : List Field) :
    (zigOrder fs).Perm (fs.filter (fun f => decide (0 < f.size))) := by
  unfold zigOrder
  induction fs.filter (fun f => decide (0 < f.size)) with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact (insertDesc_perm x _).trans (ih.cons x)

private theorem mem_insertDesc {x a : Field} {fs : List Field} :
    a ∈ insertDesc x fs ↔ a = x ∨ a ∈ fs :=
  (insertDesc_perm x fs).mem_iff.trans List.mem_cons

theorem insertDesc_sorted (x : Field) {fs : List Field}
    (h : fs.Pairwise (fun f g => g.alignment ≤ f.alignment)) :
    (insertDesc x fs).Pairwise (fun f g => g.alignment ≤ f.alignment) := by
  induction fs with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    unfold insertDesc
    split
    case isTrue hle =>
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hle
      · exact Nat.le_trans ((List.pairwise_cons.mp h).1 z hmem) hle
    case isFalse hgt =>
      have hy : ∀ z ∈ ys, z.alignment ≤ y.alignment := (List.pairwise_cons.mp h).1
      have hys : ys.Pairwise (fun f g => g.alignment ≤ f.alignment) := (List.pairwise_cons.mp h).2
      refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      rcases mem_insertDesc.mp hz with rfl | hmem
      · omega
      · exact hy z hmem

theorem zigOrder_sorted (fs : List Field) :
    (zigOrder fs).Pairwise (fun f g => g.alignment ≤ f.alignment) := by
  unfold zigOrder
  induction fs.filter (fun f => decide (0 < f.size)) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact insertDesc_sorted x ih

theorem zigOrder_ordered {fs : List Field}
    (h : fs.Pairwise (fun f g => f.tag ≠ g.tag)) :
    (zigOrder fs).Pairwise Ordered := by
  have hFilt : (fs.filter (fun f => decide (0 < f.size))).Pairwise (fun f g => f.tag ≠ g.tag) :=
    h.sublist (List.filter_sublist)
  have hTags : (zigOrder fs).Pairwise (fun f g => f.tag ≠ g.tag) :=
    (zigOrder_perm fs).symm.pairwise hFilt (fun hne => hne.symm)
  exact (hTags.and (zigOrder_sorted fs)).imp (fun h => h)

theorem place_checkCache (n base : Nat) (fs : List Field) :
    checkCache n base (place n base fs) = true := by
  induction fs generalizing base with
  | nil => rfl
  | cons f fs ih =>
    simp [place, checkCache, colBytes, ih]

private theorem colBytes_mono (f : Field) {n m : Nat} (h : n ≤ m) :
    colBytes f n ≤ colBytes f m := by
  unfold colBytes
  have hmul : f.size * n ≤ f.size * m := Nat.mul_le_mul_left f.size h
  exact Nat.mul_le_mul_right 64 (Nat.div_le_div_right (Nat.add_le_add_right hmul 63))

private theorem bytes_mono (fs : List Field) {n m : Nat} (h : n ≤ m) :
    bytes fs n ≤ bytes fs m := by
  induction fs with
  | nil => simp [bytes]
  | cons f fs ih =>
    simp only [bytes, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (colBytes_mono f h) ih

theorem place_bounds {n base slotLimit : Nat} {fs : List Field}
    (hCap : n ≤ slotLimit) (hLim : base + bytes fs slotLimit ≤ limit) :
    ∀ f ∈ place n base fs, base ≤ f.cached ∧ f.cached + colBytes f n ≤ limit := by
  have hBytes : base + bytes fs n ≤ limit :=
    Nat.le_trans (Nat.add_le_add_left (bytes_mono fs hCap) base) hLim
  clear hCap hLim
  induction fs generalizing base with
  | nil => simp [place]
  | cons g gs ih =>
    intro f hf
    simp only [place, List.mem_cons] at hf
    rcases hf with rfl | hmem
    · refine ⟨Nat.le_refl _, ?_⟩
      simp only [bytes, List.map_cons, List.sum_cons, colBytes] at hBytes ⊢
      omega
    · have hBytes' : base + colBytes g n + bytes gs n ≤ limit := by
        simp only [bytes, List.map_cons, List.sum_cons] at hBytes ⊢
        omega
      have ⟨h1, h2⟩ := ih hBytes' f hmem
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2⟩

import DegreeFree.Ising.Vector
import DegreeFree.Transport

/-!
On the two children of a scan the same true signed price occurs. Their
solutions are combined with the pass and take probabilities. Allow any
right input if the take does not consult its child.
-/

namespace CriticalCounting.Threshold.Spin
open Finset Slot
noncomputable section

variable {E V D : Type}

def blended (d j : ℕ) (x y : D → ℝ) := fun c => blend d j (x c) (y c)

variable [DecidableEq D] {d j : ℕ} {p : ℝ} {l r : Rule D} {w x y : D → ℝ}

structure Equation (d j : ℕ) (p : ℝ) (w : D → ℝ) (l r : Rule D) (x y : D → ℝ) : Prop where
  left : l.price x = p
  right : r.price y = p
  numerator : ∀ c, (1+p) * (((d:ℝ)-j) * w c) =
    ((d:ℝ)-j-1) * l.base x c + r.base y c

theorem Equation.solved (h : Equation d j p w l r x y) (hp : |p| ≤ 1/3) (hj : j < d) :
    w = blended d j (l.solve x) (r.solve y) := by
  have hn : 0 < 1+p := by linarith [(abs_le.mp hp).1]
  have hk : 0 < (d:ℝ)-j := sub_pos.mpr (by exact_mod_cast hj)
  funext c
  rw [blended,blend,Rule.solve,Rule.solve,h.left,h.right,eq_div_iff hk.ne',
    ← mul_div_assoc,← add_div,eq_div_iff hn.ne']
  linarith only [h.numerator c]

theorem mask_mul {k : ℝ} {x y : D → ℝ} (h : ∀ c, k*x c = y c) (C : Finset D) (c : D) :
    k * mask C x c = mask C y c := by
  unfold mask
  split
  · exact mul_zero _
  · exact h _

variable [DecidableEq E] [Fintype V] [DecidableEq V]
    {A : Finset E} {P : Finset (Slot E)} {edge : E → V × V} {t : E → ℝ}
    {a b : Slot E} {k : ℝ}

def entry (A : Finset E) (edge : E → V × V) (t : E → ℝ) (a : Slot E) (d : ℕ) :=
  visible A {a} edge t (site edge a) d

namespace Layout.Fits
variable {L : Layout E d} (h : L.Fits edge) (ha : a.1 ∉ A)
    {i j : Fin d}

def point (t : E → ℝ) (i : Fin d) (s : ℕ) :=
  visible ((h.order a A ha).graph i s) (L.marks a i s) edge t (site edge a) ((d:ℝ)-s)

theorem point_zero (t : E → ℝ) (i : Fin d) : h.point ha t i 0 = entry A edge t a d := by
  simp [point,Order.graph_start,Layout.marks,entry]

theorem point_end (t : E → ℝ) (i : Fin d) : h.point ha t i d = 0 := by
  funext c
  simp [point,visible]

theorem point_bound (ht : ∀ e ∈ A, |t e| < 1) (i : Fin d) {s : ℕ} (hs : s ≤ d)
    (c : Slot E) : |h.point ha t i s c| ≤ 1 := by
  refine visible_bound (fun e he => ht _ ((h.order a A ha).graph_subset _ _ he)) ?_ _ _ _
  rcases hs.eq_or_lt with rfl|hs
  · exact Or.inl (sub_self _)
  · have hz : (s:ℝ)+1 ≤ d := by exact_mod_cast hs
    right
    linarith

theorem point_next (t : E → ℝ) (i j : Fin d) (c : Slot E) :
    ((d:ℝ)-j.val-1) * h.point ha t i (j.val+1) c =
      raw ((h.order a A ha).graph i (j.val+1)) (L.marks a i (j.val+1)) edge t (site edge a) c := by
  rw [← h.normalize ha t i _ j.isLt c]
  unfold point
  rw [Nat.cast_succ,sub_sub]

def CorrectRight (t : E → ℝ) (i j : Fin d) (Y : Slot E → ℝ) : Prop :=
  ∀ b, L.scan a i j = some b → b.1 ∈ A →
    Y = entry ((h.order a A ha).graph i (j.val+1)) edge t (opp b) d

theorem equation (ht : ∀ e ∈ A, |t e| < 1) (i j : Fin d)
    {Y : Slot E → ℝ} (hy : h.CorrectRight ha t i j Y) :
    Equation d j.val ((h.order a A ha).signed t i j.val) (h.point ha t i j.val)
      (passRule ((h.order a A ha).graph i j.val) a (L.scan a i j) t ((d:ℝ)-j.val))
      (takeRule ((h.order a A ha).graph i j.val) a (L.marks a i j.val) (L.scan a i j) t d)
      (h.point ha t i (j.val+1)) Y := by
  have h0 (c : Slot E) : ((d:ℝ)-j.val) * h.point ha t i j.val c =
      raw ((h.order a A ha).graph i j.val) (L.marks a i j.val) edge t (site edge a) c :=
    h.normalize ha t i _ j.isLt.le c
  have h1 := h.point_next ha t i j
  have ht' : ∀ e ∈ (h.order a A ha).graph i j.val, |t e| < 1 :=
    fun e he => ht _ ((h.order a A ha).graph_subset _ _ he)
  cases hs : L.scan a i j with
  | none =>
    have hm := h.omitted ha hs
    rw [Order.signed,hm,passRule,takeRule]
    constructor
    · simp [Rule.price,Rule.copy]
    · simp [Rule.price,Rule.empty]
    · intro c
      simp only [Rule.base,Rule.copy,Rule.empty,Pi.zero_apply,mask,notMem_empty,
        ite_false,zero_mul,one_mul,zero_add,add_zero,h0,h1]
      rw [(h.order a A ha).graph_fixed hm,L.marks_dummy hs]
  | some b =>
    have hb := h.real hs
    by_cases he : b.1 ∈ A
    · obtain ⟨hn,hi⟩ := h.fresh_active ha hs he
      have hx := (h.graph_here ha hs).mpr he
      rw [h.signed_real ha hs he,passRule,takeRule,ite_eq_left hx,ite_eq_left hx]
      rw [L.marks_real hs] at h1
      have h2 (c : Slot E) : (d:ℝ) * Y c =
          raw ((h.order a A ha).graph i (j.val+1)) {opp b} edge t (site edge (opp b)) c := by
        rw [hy b hs he,entry,visible,mul_div_cancel₀ _ (by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne' : (d:ℝ) ≠ 0)]
      constructor
      · dsimp only [Rule.price]
        rw [mul_comm _ (t b.1),mul_assoc,h1]
        exact congrArg (t b.1 * ·) (raw_opposite hn hb.2.1 (h.simple _)
          (fun _ hc => h.marked_site j.isLt.le hc) t)
      · dsimp only [Rule.price]
        rw [mul_comm _ (t b.1),mul_assoc,h2]
        exact congrArg (t b.1 * ·) (raw_arrival
          (fun h' => ha ((h.order a A ha).graph_subset _ _ h')) hb.2.2 edge t)
      · intro c
        simp only [Rule.base,Pi.zero_apply,one_mul,zero_add,h0,mask_mul h1]
        rw [mul_comm _ (t b.1),mul_assoc,mask_mul h2]
        rw [hi] at ht' ⊢
        exact raw_active ht' hn hb.2.1 _ _
    · have hm := h.missing ha hs he
      have hx := mt (h.graph_here ha hs).mp he
      rw [Order.signed,hm,passRule,takeRule,ite_eq_right hx,ite_eq_right hx]
      constructor
      · simp [Rule.price,Rule.copy]
      · simp [Rule.price,Rule.stop]
      · intro c
        simp only [Rule.base,Rule.copy,Rule.stop,Pi.zero_apply,mask,notMem_empty,
          ite_false,zero_mul,one_mul,zero_add,add_zero,h0,h1]
        rw [← (h.order a A ha).graph_fixed hm,L.marks_real hs]
        exact raw_frozen ht' hx (h.fresh hs) hb.2.1 _

#print axioms equation
end Layout.Fits
end
end CriticalCounting.Threshold.Spin

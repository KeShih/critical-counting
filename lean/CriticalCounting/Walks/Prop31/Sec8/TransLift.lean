import CriticalCounting.Walks.Prop31.Sec8.TransHolo

/-!
# Sec8/TransLift: lifted Hadamard factorization of a transverse row function (B3 S8.10, I-FC)

Lane L8, sub-task "transverse". Paper (§8, tex 634): "The derivative along `𝟏` vanishes at
neutrality and hence factors through the row offsets. Commute the lifted offsets next to the mean
child difference."

Inputs at one row: real symbols `ya k, yb k : ι → ℝ` (`k : Fin d`, the two child tuples), values
in `[0,2]`, lift errors `‖ỹ − y‖ ≤ β` (operator norm, sign `s`), and a transverse row function
`κC` (`TransHyp κC κR r M`). With the functional-calculus interface `LiftFC` (`β ≤ r/8`):

* `lift_kappa_eq`: `κ(ỹa, ỹb) = Σ_i C̃_i (ỹb_i − ỹa_i)` — the lifted factorization (an identity of
  operators, from the pointwise identity `kappa_taylor` and the homomorphism property);
* `lift_Cc_le`: `‖C̃_i‖ ≤ K₀(r/2) · 2M/r` (`LiftFC.family` on `Gc_family`);
* `lift_sumC_le`: `‖(Σ_i C̃_i) v‖ ≤ K₀(r/2)·16dM/r² · 2 Σ_k E_k(v)` where
  `E_k(v) = ‖(ya_k − y_*)v‖ + ‖(yb_k − y_*)v‖ + ‖(ỹa_k − ya_k)v‖ + ‖(ỹb_k − yb_k)v‖`
  (the "factors through the row offsets" step: `Σ_i C_i = ∫₀¹ Φ(seg_t) dt`, and for each `t`,
  `Φ(seg_t) = Σ_l H_l(t)·(seg_t − y_*)_l` with lifted offsets that are affine in the inputs);
* `kappa_pt_le`: `|κ(ya(x), yb(x))| ≤ (2M/r) Σ_i |yb_i(x) − ya_i(x)|` (pointwise).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Set
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport FC

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-- The pair of input families as symbols on `Fin (d+d)`. -/
def Xs (ya yb : Fin d → ι → ℝ) : Fin (d + d) → ι → ℝ :=
  fun l x => Fin.append (fun k => ya k x) (fun k => yb k x) l

/-- The point `(ya(x), yb(x))` of `ℂ^{d+d}`. -/
def ptX (ya yb : Fin d → ι → ℝ) (x : ι) : Fin (d + d) → ℂ :=
  pr2 (fun k => ya k x) (fun k => yb k x)

lemma ptX_eq (ya yb : Fin d → ι → ℝ) (x : ι) : ptX ya yb x = fun l => (Xs ya yb l x : ℂ) := rfl

lemma Xs_box {ya yb : Fin d → ι → ℝ} (ha : ∀ k x, ya k x ∈ Icc (0 : ℝ) 2)
    (hb : ∀ k x, yb k x ∈ Icc (0 : ℝ) 2) : ∀ l x, Xs ya yb l x ∈ Icc (lo2 d l) (hi2 d l) := by
  intro l x
  induction l using Fin.addCases with
  | left k => simp only [Xs, Fin.append_left, lo2, hi2]; exact ha k x
  | right k => simp only [Xs, Fin.append_right, lo2, hi2]; exact hb k x

lemma Xs_err (Λ : LiftSys ι w) (s : Bool) {ya yb : Fin d → ι → ℝ} {β : ℝ}
    (ha : ∀ k, OpLe w (Λ.err s (ya k)) β) (hb : ∀ k, OpLe w (Λ.err s (yb k)) β) :
    ∀ l, OpLe w (Λ.err s (Xs ya yb l)) β := by
  intro l
  induction l using Fin.addCases with
  | left k =>
    have e : Xs ya yb (Fin.castAdd d k) = ya k := by funext x; simp only [Xs, Fin.append_left]
    rw [e]; exact ha k
  | right k =>
    have e : Xs ya yb (Fin.natAdd d k) = yb k := by funext x; simp only [Xs, Fin.append_right]
    rw [e]; exact hb k

/-- `‖Σ_k v_k‖ ≤ Σ_k ‖v_k‖`. -/
lemma nrm_sum_le (hw : ∀ x, 0 ≤ w x) {κ : Type*} (t : Finset κ) (v : κ → ι → ℂ) :
    nrm w (∑ k ∈ t, v k) ≤ ∑ k ∈ t, nrm w (v k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [nrm, nsq]
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (nrm_add_le hw _ _).trans (add_le_add le_rfl ih)

/-- Per-slot input size `E_k(v)`. -/
def Ek (Λ : LiftSys ι w) (s : Bool) (ya yb : Fin d → ι → ℝ) (v : ι → ℂ) (k : Fin d) : ℝ :=
  nrm w (dg (fun x => ya k x - yStar d) v) + nrm w (dg (fun x => yb k x - yStar d) v) +
    nrm w (Λ.err s (ya k) v) + nrm w (Λ.err s (yb k) v)

/-- Lifted affine offsets `α y + β y' − c` (`α, β ≥ 0`, `α + β = 1`). -/
lemma nrm_Lr_aff_le (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool) {α β' : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β') (hαβ : α + β' = 1) (k1 k2 : ι → ℝ) (c : ℝ) (v : ι → ℂ) :
    nrm w (Λ.Lr s (fun x => α * k1 x + β' * k2 x + -c) v) ≤
      nrm w (dg (fun x => k1 x - c) v) + nrm w (dg (fun x => k2 x - c) v) +
        nrm w (Λ.err s k1 v) + nrm w (Λ.err s k2 v) := by
  rw [Λ.Lr_eq]
  have hdg : dg (fun x => α * k1 x + β' * k2 x + -c) v =
      (α : ℂ) • dg (fun x => k1 x - c) v + (β' : ℂ) • dg (fun x => k2 x - c) v := by
    funext x
    have e : α * k1 x + β' * k2 x + -c = α * (k1 x - c) + β' * (k2 x - c) := by
      linear_combination c * hαβ
    simp only [dg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    push_cast; ring
  have hα1 : α ≤ 1 := by linarith
  have hβ1 : β' ≤ 1 := by linarith
  have h1 : nrm w (dg (fun x => α * k1 x + β' * k2 x + -c) v) ≤
      nrm w (dg (fun x => k1 x - c) v) + nrm w (dg (fun x => k2 x - c) v) := by
    rw [hdg]
    refine (nrm_add_le hw _ _).trans ?_
    rw [nrm_smul, nrm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hα,
      Real.norm_of_nonneg hβ]
    have := nrm_nonneg (w := w) (dg (fun x => k1 x - c) v)
    have := nrm_nonneg (w := w) (dg (fun x => k2 x - c) v)
    nlinarith
  have h2 := nrm_err_affine_le hw Λ s α β' (-c) k1 k2 v
  rw [abs_of_nonneg hα, abs_of_nonneg hβ] at h2
  have := nrm_nonneg (w := w) (Λ.err s k1 v)
  have := nrm_nonneg (w := w) (Λ.err s k2 v)
  have h3 := nrm_add_le hw (dg (fun x => α * k1 x + β' * k2 x + -c) v)
    (Λ.err s (fun x => α * k1 x + β' * k2 x + -c) v)
  nlinarith

section Lift

variable (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} (hFC : LiftFC Λ) (s : Bool)
  {κC : (Fin (d + d) → ℂ) → ℂ} {κR : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {r M : ℝ}
  (hT : TransHyp κC κR r M) {ya yb : Fin d → ι → ℝ}
  (ha : ∀ k x, ya k x ∈ Icc (0 : ℝ) 2) (hb : ∀ k x, yb k x ∈ Icc (0 : ℝ) 2)

include hT ha hb in
/-- **Lifted factorization**: `κ(ỹa, ỹb) = Σ_i C̃_i (ỹb_i − ỹa_i)`. -/
theorem lift_kappa_eq :
    Λ.L s (fun x => κC (ptX ya yb x)) =
      ∑ i, Λ.L s (fun x => Cc κC i (ptX ya yb x)) ∘ₗ (Λ.Lr s (yb i) - Λ.Lr s (ya i)) := by
  obtain ⟨U, hU, hRU, hκ⟩ := hT.holo
  have hsym : (fun x => κC (ptX ya yb x)) =
      ∑ i, (fun x => Cc κC i (ptX ya yb x)) * (cx (yb i) - cx (ya i)) := by
    funext x
    rw [Finset.sum_apply]
    rw [ptX, kappa_taylor hT.r_pos hU hRU hκ hT.bound hT.real hT.diag (fun k => ha k x)
      (fun k => hb k x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.sub_apply, cx]
    push_cast; rfl
  rw [hsym, Λ.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Λ.map_mul, Λ.map_sub]; rfl

include hw hFC hT ha hb in
/-- `‖C̃_i‖ ≤ K₀(r/2) · 2M/r`. -/
theorem lift_Cc_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ r / 8)
    (hea : ∀ k, OpLe w (Λ.err s (ya k)) β) (heb : ∀ k, OpLe w (Λ.err s (yb k)) β) (i : Fin d) :
    OpLe w (Λ.L s (fun x => Cc κC i (ptX ya yb x))) (K0 (lo2 d) (hi2 d) (r / 2) * (2 * M / r)) := by
  obtain ⟨U, hU, hRU, hκ⟩ := hT.holo
  exact LiftFC.family hw hFC s (half_pos hT.r_pos) hβ0 (by linarith) lo_le_hi2 (Xs ya yb)
    (Xs_box ha hb) (Xs_err Λ s hea heb) (Gc_family hT.r_pos hU hRU hκ hT.bound i)

include hw hFC hT ha hb in
/-- For fixed `t ∈ [0,1]`: `‖Φ(seg_t(ỹa, ỹb)) v‖ ≤ K_H · 2 Σ_k E_k(v)`. -/
theorem lift_Phi_le (hd : 2 ≤ d) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ r / 8)
    (hea : ∀ k, OpLe w (Λ.err s (ya k)) β) (heb : ∀ k, OpLe w (Λ.err s (yb k)) β)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : ι → ℂ) :
    nrm w (Λ.L s (fun x => PhiT κC (segT (ptX ya yb x) t)) v) ≤
      K0 (lo2 d) (hi2 d) (r / 2) * (d * (16 * M / r ^ 2)) * (2 * ∑ k, Ek Λ s ya yb v k) := by
  obtain ⟨U, hU, hRU, hκ⟩ := hT.holo
  set KH := K0 (lo2 d) (hi2 d) (r / 2) * (d * (16 * M / r ^ 2))
  set off : Fin (d + d) → ι → ℝ := fun l x => offT d t (fun k => ya k x) (fun k => yb k x) l
  have hsym : (fun x => PhiT κC (segT (ptX ya yb x) t)) =
      ∑ l, (fun x => Hc κC l t (ptX ya yb x)) * cx (off l) := by
    funext x
    rw [Finset.sum_apply, ptX, PhiT_taylor hT.r_pos hU hRU hκ hT.bound hd hT.real hT.const
      (fun k => ha k x) (fun k => hb k x) ht]
    rfl
  have hop : Λ.L s (fun x => PhiT κC (segT (ptX ya yb x) t)) v =
      ∑ l, Λ.L s (fun x => Hc κC l t (ptX ya yb x)) (Λ.Lr s (off l) v) := by
    rw [hsym, Λ.map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Λ.mul_apply]; rfl
  have hH : ∀ l, OpLe w (Λ.L s (fun x => Hc κC l t (ptX ya yb x))) KH := fun l =>
    LiftFC.family hw hFC s (half_pos hT.r_pos) hβ0 (by linarith) lo_le_hi2 (Xs ya yb)
      (Xs_box ha hb) (Xs_err Λ s hea heb) (Hf_family hT.r_pos hU hRU hκ hT.bound hd l ht)
  have hoff : ∀ k, nrm w (Λ.Lr s (off (Fin.castAdd d k)) v) ≤ Ek Λ s ya yb v k ∧
      nrm w (Λ.Lr s (off (Fin.natAdd d k)) v) ≤ Ek Λ s ya yb v k := by
    intro k
    constructor
    · have e : off (Fin.castAdd d k) = fun x => 1 * ya k x + 0 * yb k x + -yStar d := by
        funext x; simp only [off, offT, Fin.append_left]
      rw [e]; exact nrm_Lr_aff_le hw Λ s zero_le_one le_rfl (by ring) _ _ _ v
    · have e : off (Fin.natAdd d k) = fun x => (1 - t) * ya k x + t * yb k x + -yStar d := by
        funext x; simp only [off, offT, Fin.append_right]
      rw [e]; exact nrm_Lr_aff_le hw Λ s (by linarith [ht.2]) ht.1 (by ring) _ _ _ v
  have hKH : 0 ≤ KH := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hT.bound _ (qst_mem hd hT.r_pos.le))
    have := K0_nonneg (half_pos hT.r_pos).le (lo_le_hi2 (d := d))
    have := hT.r_pos
    positivity
  rw [hop]
  refine (nrm_sum_le hw _ _).trans ?_
  calc ∑ l, nrm w (Λ.L s (fun x => Hc κC l t (ptX ya yb x)) (Λ.Lr s (off l) v))
      ≤ ∑ l, KH * nrm w (Λ.Lr s (off l) v) := sum_le_sum fun l _ => hH l _
    _ = KH * (∑ k, nrm w (Λ.Lr s (off (Fin.castAdd d k)) v) +
          ∑ k, nrm w (Λ.Lr s (off (Fin.natAdd d k)) v)) := by
        rw [← mul_sum, Fin.sum_univ_add]
    _ ≤ KH * (∑ k, Ek Λ s ya yb v k + ∑ k, Ek Λ s ya yb v k) :=
        mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum fun k _ => (hoff k).1)
          (sum_le_sum fun k _ => (hoff k).2)) hKH
    _ = KH * (2 * ∑ k, Ek Λ s ya yb v k) := by ring

include hw hFC hT ha hb in
/-- **The transverse sum factors through the offsets**: `‖(Σ_i C̃_i) v‖ ≤ K_H · 2 Σ_k E_k(v)`. -/
theorem lift_sumC_le (hd : 2 ≤ d) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ r / 8)
    (hea : ∀ k, OpLe w (Λ.err s (ya k)) β) (heb : ∀ k, OpLe w (Λ.err s (yb k)) β) (v : ι → ℂ) :
    nrm w (Λ.L s (fun x => ∑ i, Cc κC i (ptX ya yb x)) v) ≤
      K0 (lo2 d) (hi2 d) (r / 2) * (d * (16 * M / r ^ 2)) * (2 * ∑ k, Ek Λ s ya yb v k) := by
  obtain ⟨U, hU, hRU, hκ⟩ := hT.holo
  have hr := hT.r_pos
  have hsym : (fun x => ∑ i, Cc κC i (ptX ya yb x)) =
      fun x => ∫ t in (0 : ℝ)..1, PhiT κC (segT (ptX ya yb x) t) := by
    funext x
    exact sumC_eq hr hU hRU hκ hT.bound (pr2_mem (fun k => ha k x) (fun k => hb k x)
      (by linarith))
  rw [hsym]
  refine lift_integral_bound hw Λ s (fun t x => PhiT κC (segT (ptX ya yb x) t)) (fun x => ?_) v
    fun t ht => lift_Phi_le hw hFC s hT ha hb hd hβ0 hβ hea heb ht v
  have hz := pr2_mem (fun k => ha k x) (fun k => hb k x) (by linarith : (0 : ℝ) ≤ r / 2)
  exact (analyticOnNhd_D1 hκ (v2 d)).continuousOn.comp (continuous_segPt _ _).continuousOn
    fun t ht => hRU (polyRect_mono (by linarith) (segT_mem hz ht))

end Lift

/-- Pointwise size: `|κ(y,y')| ≤ (2M/r) Σ_i |y'_i − y_i|` at real points of the box. -/
theorem kappa_pt_le {κC : (Fin (d + d) → ℂ) → ℂ} {κR : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {r M : ℝ} (hT : TransHyp κC κR r M) {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') :
    ‖κC (pr2 y y')‖ ≤ 2 * M / r * ∑ i, |y' i - y i| := by
  obtain ⟨U, hU, hRU, hκ⟩ := hT.holo
  have hr := hT.r_pos
  have hz := pr2_mem hy hy' (by linarith : (0 : ℝ) ≤ r / 2)
  rw [kappa_taylor hr hU hRU hκ hT.bound hT.real hT.diag hy hy', mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 2 * M / r) (f := fun t => Gc κC i t (pr2 y y')) (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
      exact Gc_bound hr hU hRU hκ hT.bound i ht' hz)
  simpa [Cc] using this

end CriticalCounting.Walks.Prop31.Sec8

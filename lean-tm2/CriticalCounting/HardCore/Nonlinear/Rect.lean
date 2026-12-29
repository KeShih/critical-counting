import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The Cauchy integral formula on a rectangle

Paper, §2: "Take fixed rectangular complex contours around `[0, 2]` inside a domain of
analyticity of `F`. ... Integrate the product Cauchy formula for `F`."

This file provides the one-variable input: the Cauchy integral formula over the boundary of a
rectangle (Mathlib has the Cauchy–Goursat theorem for rectangles, and the Cauchy integral
formula for circles only).

* `rectInt f z w` — the boundary integral `∮_{∂R} f(ζ) dζ` of the rectangle with opposite corners
  `z`, `w`, written exactly as in Mathlib's `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
  (positively oriented when `z.re < w.re` and `z.im < w.im`).
* `rectBdry z w` — the boundary (union of the four sides).
* `rectInt_inv_sub`: `∮_{∂R} (ζ − y)⁻¹ dζ = 2πi` for `y` in the open rectangle (explicit
  primitives `log (ζ − y)` on three sides and `log (y − ζ)` on the left side).
* `rectInt_cauchy`: **Cauchy integral formula** `∮_{∂R} (ζ − y)⁻¹ f(ζ) dζ = 2πi f(y)` for `f`
  holomorphic on an open set containing the closed rectangle and `y` in the open rectangle
  (Cauchy–Goursat applied to `dslope f y`).
* Linearity on boundary-continuous functions (`rectInt_add`, `rectInt_const_mul`), dependence on
  boundary values only (`rectInt_congr`), the bound `‖∮ f‖ ≤ B · perimeter` (`norm_rectInt_le`),
  and continuity of parametric boundary integrals (`continuousOn_rectInt`).

## Deviations

None in substance: the paper uses the Cauchy formula on rectangles without proof.
-/

noncomputable section

namespace CriticalCounting.Nonlinear

open Complex Set MeasureTheory intervalIntegral
open scoped Interval

/-- The boundary integral of `f` over the rectangle with opposite corners `z`, `w`. -/
def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-- The boundary of the rectangle with opposite corners `z`, `w`. -/
def rectBdry (z w : ℂ) : Set ℂ :=
  {ζ | (ζ.re ∈ uIcc z.re w.re ∧ (ζ.im = z.im ∨ ζ.im = w.im)) ∨
       (ζ.im ∈ uIcc z.im w.im ∧ (ζ.re = z.re ∨ ζ.re = w.re))}

/-- The perimeter of the rectangle. -/
def rectPerim (z w : ℂ) : ℝ := 2 * |w.re - z.re| + 2 * |w.im - z.im|

variable {z w : ℂ}

lemma bot_mem_rectBdry {x : ℝ} (hx : x ∈ uIcc z.re w.re) :
    ((x : ℂ) + z.im * I) ∈ rectBdry z w :=
  Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩

lemma top_mem_rectBdry {x : ℝ} (hx : x ∈ uIcc z.re w.re) :
    ((x : ℂ) + w.im * I) ∈ rectBdry z w :=
  Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩

lemma right_mem_rectBdry {y : ℝ} (hy : y ∈ uIcc z.im w.im) :
    ((w.re : ℂ) + y * I) ∈ rectBdry z w :=
  Or.inr ⟨by simpa using hy, Or.inr (by simp)⟩

lemma left_mem_rectBdry {y : ℝ} (hy : y ∈ uIcc z.im w.im) :
    ((z.re : ℂ) + y * I) ∈ rectBdry z w :=
  Or.inr ⟨by simpa using hy, Or.inl (by simp)⟩

lemma rectBdry_subset : rectBdry z w ⊆ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
  intro ζ hζ
  rw [mem_reProdIm]
  rcases hζ with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact ⟨h1, h2 ▸ left_mem_uIcc⟩
  · exact ⟨h1, h2 ▸ right_mem_uIcc⟩
  · exact ⟨h2 ▸ left_mem_uIcc, h1⟩
  · exact ⟨h2 ▸ right_mem_uIcc, h1⟩

lemma not_mem_rectBdry {y : ℂ} (hy1 : z.re < y.re) (hy2 : y.re < w.re) (hy3 : z.im < y.im)
    (hy4 : y.im < w.im) : y ∉ rectBdry z w := by
  rintro (⟨-, h | h⟩ | ⟨-, h | h⟩) <;> linarith

lemma ne_of_mem_rectBdry {y ζ : ℂ} (hy1 : z.re < y.re) (hy2 : y.re < w.re) (hy3 : z.im < y.im)
    (hy4 : y.im < w.im) (hζ : ζ ∈ rectBdry z w) : ζ ≠ y := by
  rintro rfl; exact not_mem_rectBdry hy1 hy2 hy3 hy4 hζ

/-! ### Elementary properties -/

lemma rectInt_congr {f g : ℂ → ℂ} (h : EqOn f g (rectBdry z w)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  have h1 : (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) = ∫ x : ℝ in z.re..w.re, g (x + z.im * I) :=
    integral_congr fun x hx => h (bot_mem_rectBdry hx)
  have h2 : (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) = ∫ x : ℝ in z.re..w.re, g (x + w.im * I) :=
    integral_congr fun x hx => h (top_mem_rectBdry hx)
  have h3 : (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) = ∫ y : ℝ in z.im..w.im, g (w.re + y * I) :=
    integral_congr fun y hy => h (right_mem_rectBdry hy)
  have h4 : (∫ y : ℝ in z.im..w.im, f (z.re + y * I)) = ∫ y : ℝ in z.im..w.im, g (z.re + y * I) :=
    integral_congr fun y hy => h (left_mem_rectBdry hy)
  rw [h1, h2, h3, h4]

lemma rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) :
    rectInt (fun ζ => c * f ζ) z w = c * rectInt f z w := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma rectInt_zero : rectInt (fun _ => 0) z w = 0 := by
  simp [rectInt]

section integrable

variable {f g : ℂ → ℂ}

lemma intervalIntegrable_bot (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re :=
  ContinuousOn.intervalIntegrable (hf.comp (by fun_prop : Continuous fun x : ℝ =>
    ((x : ℂ) + z.im * I)).continuousOn fun _ hx => bot_mem_rectBdry hx)

lemma intervalIntegrable_top (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re :=
  ContinuousOn.intervalIntegrable (hf.comp (by fun_prop : Continuous fun x : ℝ =>
    ((x : ℂ) + w.im * I)).continuousOn fun _ hx => top_mem_rectBdry hx)

lemma intervalIntegrable_right (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im :=
  ContinuousOn.intervalIntegrable (hf.comp (by fun_prop : Continuous fun y : ℝ =>
    ((w.re : ℂ) + y * I)).continuousOn fun _ hy => right_mem_rectBdry hy)

lemma intervalIntegrable_left (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im :=
  ContinuousOn.intervalIntegrable (hf.comp (by fun_prop : Continuous fun y : ℝ =>
    ((z.re : ℂ) + y * I)).continuousOn fun _ hy => left_mem_rectBdry hy)

lemma rectInt_add (hf : ContinuousOn f (rectBdry z w)) (hg : ContinuousOn g (rectBdry z w)) :
    rectInt (fun ζ => f ζ + g ζ) z w = rectInt f z w + rectInt g z w := by
  unfold rectInt
  rw [integral_add (intervalIntegrable_bot hf) (intervalIntegrable_bot hg),
    integral_add (intervalIntegrable_top hf) (intervalIntegrable_top hg),
    integral_add (intervalIntegrable_right hf) (intervalIntegrable_right hg),
    integral_add (intervalIntegrable_left hf) (intervalIntegrable_left hg)]
  ring

end integrable

/-- `‖∮_{∂R} f‖ ≤ B · perimeter` when `‖f‖ ≤ B` on the boundary. -/
lemma norm_rectInt_le {f : ℂ → ℂ} {B : ℝ} (hB : ∀ ζ ∈ rectBdry z w, ‖f ζ‖ ≤ B) :
    ‖rectInt f z w‖ ≤ B * rectPerim z w := by
  have e1 : ‖∫ x : ℝ in z.re..w.re, f (x + z.im * I)‖ ≤ B * |w.re - z.re| :=
    norm_integral_le_of_norm_le_const fun x hx =>
      hB _ (bot_mem_rectBdry (uIoc_subset_uIcc hx))
  have e2 : ‖∫ x : ℝ in z.re..w.re, f (x + w.im * I)‖ ≤ B * |w.re - z.re| :=
    norm_integral_le_of_norm_le_const fun x hx =>
      hB _ (top_mem_rectBdry (uIoc_subset_uIcc hx))
  have e3 : ‖∫ y : ℝ in z.im..w.im, f (w.re + y * I)‖ ≤ B * |w.im - z.im| :=
    norm_integral_le_of_norm_le_const fun y hy =>
      hB _ (right_mem_rectBdry (uIoc_subset_uIcc hy))
  have e4 : ‖∫ y : ℝ in z.im..w.im, f (z.re + y * I)‖ ≤ B * |w.im - z.im| :=
    norm_integral_le_of_norm_le_const fun y hy =>
      hB _ (left_mem_rectBdry (uIoc_subset_uIcc hy))
  unfold rectInt rectPerim
  set a := ∫ x : ℝ in z.re..w.re, f (x + z.im * I)
  set b := ∫ x : ℝ in z.re..w.re, f (x + w.im * I)
  set c := ∫ y : ℝ in z.im..w.im, f (w.re + y * I)
  set e := ∫ y : ℝ in z.im..w.im, f (z.re + y * I)
  calc ‖a - b + I * c - I * e‖ ≤ ‖a - b + I * c‖ + ‖I * e‖ := norm_sub_le _ _
    _ ≤ (‖a - b‖ + ‖I * c‖) + ‖I * e‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((‖a‖ + ‖b‖) + ‖I * c‖) + ‖I * e‖ := by gcongr; exact norm_sub_le _ _
    _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖ := by simp
    _ ≤ B * |w.re - z.re| + B * |w.re - z.re| + B * |w.im - z.im| + B * |w.im - z.im| := by
        gcongr
    _ = B * (2 * |w.re - z.re| + 2 * |w.im - z.im|) := by ring


/-! ### Parametric boundary integrals are continuous -/

/-- Continuity of a parametric integral along a path, for an integrand continuous on
`S × T` where the path stays in `T` (the integrand need not be continuous elsewhere). -/
lemma continuousOn_param_integral {X : Type*} [TopologicalSpace X] {S : Set X} {a b : ℝ}
    {T : Set ℂ} {γ : ℝ → ℂ} (hγ : Continuous γ) (hγT : ∀ t ∈ uIcc a b, γ t ∈ T)
    {H : X → ℂ → ℂ} (hH : ContinuousOn (fun p : X × ℂ => H p.1 p.2) (S ×ˢ T)) :
    ContinuousOn (fun x => ∫ t in a..b, H x (γ t)) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  set c : ℝ → ℝ := fun t => max (min a b) (min t (max a b)) with hcdef
  have hc : Continuous c := by fun_prop
  have hab : min a b ≤ max a b := min_le_max
  have hcmem : ∀ t, c t ∈ uIcc a b := fun t => by
    rw [uIcc, mem_Icc]
    exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcid : ∀ t ∈ uIcc a b, c t = t := fun t ht => by
    rw [uIcc, mem_Icc] at ht
    simp only [hcdef, min_eq_left ht.2, max_eq_right ht.1]
  have key : S.domRestrict (fun x => ∫ t in a..b, H x (γ t))
      = fun x : S => ∫ t in a..b, H x (γ (c t)) := by
    funext x
    simp only [Set.domRestrict_apply]
    exact integral_congr fun t ht => by simp only [hcid t ht]
  rw [key]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : S) t => H x (γ (c t)))
  have hcont : Continuous fun q : S × ℝ => ((q.1 : X), γ (c q.2)) := by fun_prop
  exact hH.comp_continuous hcont fun q => ⟨q.1.2, hγT _ (hcmem _)⟩

/-- Boundary integrals of a family continuous on `S × ∂R` depend continuously on the parameter. -/
lemma continuousOn_rectInt {X : Type*} [TopologicalSpace X] {S : Set X} {H : X → ℂ → ℂ}
    (hH : ContinuousOn (fun p : X × ℂ => H p.1 p.2) (S ×ˢ rectBdry z w)) :
    ContinuousOn (fun x => rectInt (H x) z w) S := by
  unfold rectInt
  have h1 := continuousOn_param_integral (a := z.re) (b := w.re)
    (γ := fun x : ℝ => (x : ℂ) + z.im * I) (by fun_prop) (fun _ hx => bot_mem_rectBdry hx) hH
  have h2 := continuousOn_param_integral (a := z.re) (b := w.re)
    (γ := fun x : ℝ => (x : ℂ) + w.im * I) (by fun_prop) (fun _ hx => top_mem_rectBdry hx) hH
  have h3 := continuousOn_param_integral (a := z.im) (b := w.im)
    (γ := fun y : ℝ => (w.re : ℂ) + y * I) (by fun_prop) (fun _ hy => right_mem_rectBdry hy) hH
  have h4 := continuousOn_param_integral (a := z.im) (b := w.im)
    (γ := fun y : ℝ => (z.re : ℂ) + y * I) (by fun_prop) (fun _ hy => left_mem_rectBdry hy) hH
  exact ((h1.sub h2).add (continuousOn_const.mul h3)).sub (continuousOn_const.mul h4)

/-! ### The winding number of a rectangle -/

lemma integral_inv_horiz (a b c : ℝ) (y : ℂ) (hc : c ≠ y.im) :
    ∫ x : ℝ in a..b, ((x : ℂ) + c * I - y)⁻¹
      = log ((b : ℂ) + c * I - y) - log ((a : ℂ) + c * I - y) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + c * I - y) ∈ slitPlane := fun x => by
    rw [mem_slitPlane_iff]; right
    have : ((x : ℂ) + c * I - y).im = c - y.im := by simp
    rw [this]; exact sub_ne_zero.mpr hc
  apply integral_eq_sub_of_hasDerivAt
  · intro x _
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) + c * I - y) 1 x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).add_const ((c : ℂ) * I)).sub_const y
    simpa [one_div] using h0.clog_real (hne x)
  · apply Continuous.intervalIntegrable
    exact Continuous.inv₀ (by fun_prop) fun x => slitPlane_ne_zero (hne x)

lemma integral_inv_vert_right (a b c : ℝ) (y : ℂ) (hc : y.re < c) :
    ∫ t : ℝ in a..b, I * ((c : ℂ) + t * I - y)⁻¹
      = log ((c : ℂ) + b * I - y) - log ((c : ℂ) + a * I - y) := by
  have hne : ∀ t : ℝ, ((c : ℂ) + t * I - y) ∈ slitPlane := fun t => by
    rw [mem_slitPlane_iff]; left
    have : ((c : ℂ) + t * I - y).re = c - y.re := by simp
    rw [this]; linarith
  apply integral_eq_sub_of_hasDerivAt
  · intro t _
    have h0 : HasDerivAt (fun t : ℝ => (c : ℂ) + t * I - y) I t := by
      simpa using ((((hasDerivAt_id t).ofReal_comp).mul_const I).const_add (c : ℂ)).sub_const y
    simpa [div_eq_mul_inv] using h0.clog_real (hne t)
  · apply Continuous.intervalIntegrable
    exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t => slitPlane_ne_zero (hne t))

lemma integral_inv_vert_left (a b c : ℝ) (y : ℂ) (hc : c < y.re) :
    ∫ t : ℝ in a..b, I * ((c : ℂ) + t * I - y)⁻¹
      = log (-((c : ℂ) + b * I - y)) - log (-((c : ℂ) + a * I - y)) := by
  have hne : ∀ t : ℝ, -((c : ℂ) + t * I - y) ∈ slitPlane := fun t => by
    rw [mem_slitPlane_iff]; left
    have : (-((c : ℂ) + t * I - y)).re = y.re - c := by simp
    rw [this]; linarith
  have hne' : ∀ t : ℝ, ((c : ℂ) + t * I - y) ≠ 0 := fun t h => by
    have := slitPlane_ne_zero (hne t); rw [h, neg_zero] at this; exact this rfl
  apply integral_eq_sub_of_hasDerivAt
  · intro t _
    have h0 : HasDerivAt (fun t : ℝ => -((c : ℂ) + t * I - y)) (-I) t := by
      have h1 : HasDerivAt (fun t : ℝ => (c : ℂ) + t * I - y) I t := by
        simpa using ((((hasDerivAt_id t).ofReal_comp).mul_const I).const_add (c : ℂ)).sub_const y
      exact h1.neg
    exact (h0.clog_real (hne t)).congr_deriv (by rw [neg_div_neg_eq, div_eq_mul_inv])
  · apply Continuous.intervalIntegrable
    exact continuous_const.mul (Continuous.inv₀ (by fun_prop) hne')

lemma log_sub_log_neg_of_im_pos {u : ℂ} (h : 0 < u.im) : log u - log (-u) = Real.pi * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]

lemma log_neg_sub_log_of_im_neg {u : ℂ} (h : u.im < 0) : log (-u) - log u = Real.pi * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

/-- **The winding number of a rectangle**: `∮_{∂R} (ζ − y)⁻¹ dζ = 2πi` for `y` in the open
rectangle. -/
theorem rectInt_inv_sub {y : ℂ} (hy1 : z.re < y.re) (hy2 : y.re < w.re) (hy3 : z.im < y.im)
    (hy4 : y.im < w.im) : rectInt (fun ζ => (ζ - y)⁻¹) z w = 2 * Real.pi * I := by
  unfold rectInt
  beta_reduce
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    integral_inv_horiz _ _ _ _ hy3.ne, integral_inv_horiz _ _ _ _ hy4.ne',
    integral_inv_vert_right _ _ _ _ hy2, integral_inv_vert_left _ _ _ _ hy1]
  have hb : 0 < ((z.re : ℂ) + w.im * I - y).im := by simp; linarith
  have ha : ((z.re : ℂ) + z.im * I - y).im < 0 := by simp; linarith
  have e1 := log_sub_log_neg_of_im_pos hb
  have e2 := log_neg_sub_log_of_im_neg ha
  linear_combination e1 + e2

/-- **Cauchy integral formula on a rectangle**: for `f` holomorphic on an open set containing
the closed rectangle and `y` in the open rectangle, `∮_{∂R} (ζ − y)⁻¹ f(ζ) dζ = 2πi f(y)`. -/
theorem rectInt_cauchy {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hKU : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) (hf : DifferentiableOn ℂ f U) {y : ℂ}
    (hy1 : z.re < y.re) (hy2 : y.re < w.re) (hy3 : z.im < y.im) (hy4 : y.im < w.im) :
    rectInt (fun ζ => (ζ - y)⁻¹ * f ζ) z w = 2 * Real.pi * I * f y := by
  have hyK : y ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
    rw [mem_reProdIm]
    exact ⟨Set.mem_uIcc.mpr (Or.inl ⟨hy1.le, hy2.le⟩), Set.mem_uIcc.mpr (Or.inl ⟨hy3.le, hy4.le⟩)⟩
  have hg : DifferentiableOn ℂ (dslope f y) U :=
    (differentiableOn_dslope (hU.mem_nhds (hKU hyK))).mpr hf
  have h0 : rectInt (dslope f y) z w = 0 := by
    have := integral_boundary_rect_eq_zero_of_differentiableOn (dslope f y) z w (hg.mono hKU)
    rw [smul_eq_mul, smul_eq_mul] at this
    exact this
  have hsub : rectBdry z w ⊆ U := rectBdry_subset.trans hKU
  have heq : EqOn (fun ζ => (ζ - y)⁻¹ * f ζ) (fun ζ => dslope f y ζ + f y * (ζ - y)⁻¹)
      (rectBdry z w) := by
    intro ζ hζ
    have hne : ζ - y ≠ 0 := sub_ne_zero.mpr (ne_of_mem_rectBdry hy1 hy2 hy3 hy4 hζ)
    simp only
    rw [dslope_of_ne _ (sub_ne_zero.mp hne), slope_def_field]
    field_simp
    ring
  have hc1 : ContinuousOn (dslope f y) (rectBdry z w) := hg.continuousOn.mono hsub
  have hc2 : ContinuousOn (fun ζ => f y * (ζ - y)⁻¹) (rectBdry z w) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ =>
      sub_ne_zero.mpr (ne_of_mem_rectBdry hy1 hy2 hy3 hy4 hζ))
  rw [rectInt_congr heq, rectInt_add hc1 hc2, h0, rectInt_const_mul,
    rectInt_inv_sub hy1 hy2 hy3 hy4]
  ring

end CriticalCounting.Nonlinear

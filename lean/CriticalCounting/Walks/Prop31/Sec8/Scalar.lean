import CriticalCounting.HardCore.Forecast.RealDefect

/-!
# Sec8/Scalar: chord slopes (B3 S8.1–S8.4), scalar part

Lane L8 of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §8, "Comparing two
recursions", tex 620–626):

> Let `y,y'` be the two child tuples, with angles in `[0,A_0]`. Put `a_i(y) = -d ∂_i F(y)` and
> `b_i = ∫_0^1 a_i((1-t)y+ty') dt`, `B_0^2 = E_i((y_i-y_*)^2+(y'_i-y_*)^2)`. From (eq:derivative),
> `E_i a_i^2 ≤ 1 - c E_i(y_i-y_*)^2` … Integrating on the segment and applying Jensen gives
> `E_i b_i^2 ≤ 1 - c' B_0^2`. … Also `1 - b̄ + max_i |1-b_i|^2 ≲ B_0^2` by smoothness and
> maximality of `b̄` at neutrality.

Objects (reused from the old development): `slope y i = a_i(y) = d tanh F(y) tanh y_i`
(`AngularLoss.slope`), `secant y y' i = b_i(y,y')` (`AngularLoss.RealPair.secant`), `energy`,
`slotAvg = E_i`, `Box = [0,2]^d`.

Main statements:
* `B0sq`, `cP d = c' = 1/(6 gapDen d)`, `C1 d = 2d(5d+4)`;
* `secant_ms_le` (S8.3(c)): `E_i b_i² ≤ 1 - c' B_0²`;
* `secant_dev_le` (S8.3(d)): `E_i (b_i-1)² ≤ 4d² B_0²`;
* `mean_secant_bounds` (S8.3(e)): `0 ≤ 1 - b̄ ≤ C1 · B_0²`;
* `secant_le_d`, `secant_nonneg'` (S8.3(b)): `0 ≤ b_i ≤ d`;
* `secant_self` (S8.14(f)): `b(z,z) = a(z)`;
* `energy_le_four` (S8.3(f)): `B_0² ≤ 8` on `Box²`;
* `var`, `center`, `var_eq_ms_sub_sq`, `var_le_ms_sub`, `var_eq_pairs`;
* `Ymin`, `angF_ge_Ymin`: `F(y) ≥ Y_min` on `Box`;
* `var_slope_le`, `var_slope_ge` (S8.4): `c_a Var z ≤ Var a(z) ≤ d² Var z` on `Box`;
* `slope_ge_lin`, `secant_ge_lin`: `a_i(z) ≥ c_b z_i`, `b_i ≥ c_b (y_i+y'_i)/2` on `Box`.

Deviation (no weakening): the constant of S8.3(e) is `C1 = 2d(5d+4)` (proved via
`slope_mean_drift` integrated along the segment), smaller than the blueprint's `4d³+10d²+8d`;
`c_b = d tanh(Y_min)/3` (via `tanh x ≥ x/(1+x)`), `c_a = d² tanh²(Y_min)/cosh⁴ 2`.
-/

noncomputable section

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

variable {d : ℕ}

/-- `B_0² = energy y + energy y'`. -/
def B0sq (y y' : Fin d → ℝ) : ℝ := energy y + energy y'

/-- `c' = 1/(6 gapDen d)`, the loss constant of the chord slopes. -/
def cP (d : ℕ) : ℝ := 1 / (6 * gapDen d)

/-- `C_1 = 2d(5d+4)`. -/
def C1 (d : ℕ) : ℝ := 2 * d * (5 * d + 4)

/-- Slot variance `Var_i v = E_i (v_i - v̄)²`. -/
def var (v : Fin d → ℝ) : ℝ := slotAvg fun i => (v i - slotAvg v) ^ 2

/-- Centering `π v = v - v̄ 𝟏`. -/
def center (v : Fin d → ℝ) : Fin d → ℝ := fun i => v i - slotAvg v

lemma B0sq_nonneg (y y' : Fin d → ℝ) : 0 ≤ B0sq y y' :=
  add_nonneg (energy_nonneg y) (energy_nonneg y')

lemma cP_pos (hd : 2 ≤ d) : 0 < cP d := by
  unfold cP; have := gapDen_pos hd; positivity

lemma C1_pos (hd : 2 ≤ d) : 0 < C1 d := by
  unfold C1; have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  positivity

lemma d_pos (hd : 2 ≤ d) : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)

lemma two_le_d (hd : 2 ≤ d) : (2 : ℝ) ≤ d := by exact_mod_cast hd

/-! ### Slot averages -/

lemma slotAvg_center (hd : 2 ≤ d) (v : Fin d → ℝ) : slotAvg (center v) = 0 := by
  unfold center
  rw [slotAvg_sub, slotAvg_const hd]; ring

lemma slotAvg_sq_sub (hd : 2 ≤ d) (v : Fin d → ℝ) (c : ℝ) :
    slotAvg (fun i => (v i - c) ^ 2) =
      slotAvg (fun i => v i ^ 2) - 2 * c * slotAvg v + c ^ 2 := by
  have h : (fun i => (v i - c) ^ 2) = fun i => (v i ^ 2 - (2 * c) * v i) + c ^ 2 := by
    funext i; ring
  rw [h, slotAvg_add, slotAvg_sub, slotAvg_mul, slotAvg_const hd]

lemma var_eq_ms_sub_sq (hd : 2 ≤ d) (v : Fin d → ℝ) :
    var v = slotAvg (fun i => v i ^ 2) - slotAvg v ^ 2 := by
  unfold var; rw [slotAvg_sq_sub hd]; ring

lemma var_le_ms_sub (hd : 2 ≤ d) (v : Fin d → ℝ) (c : ℝ) :
    var v ≤ slotAvg (fun i => (v i - c) ^ 2) := by
  rw [var_eq_ms_sub_sq hd, slotAvg_sq_sub hd]
  nlinarith [sq_nonneg (slotAvg v - c)]

lemma var_nonneg (v : Fin d → ℝ) : 0 ≤ var v := slotAvg_sq_nonneg _

lemma ms_center (v : Fin d → ℝ) :
    slotAvg (fun i => center v i ^ 2) = var v := rfl

lemma slotAvg_def (v : Fin d → ℝ) : slotAvg v = (∑ i, v i) / d := rfl

/-- `Var_i v = (1/(2d²)) Σ_{i,j} (v_i - v_j)²`. -/
lemma var_eq_pairs (hd : 2 ≤ d) (v : Fin d → ℝ) :
    var v = (∑ i, ∑ j, (v i - v j) ^ 2) / (2 * (d : ℝ) ^ 2) := by
  have hd0 := d_pos hd
  rw [var_eq_ms_sub_sq hd]
  unfold slotAvg
  have h : ∑ i, ∑ j, (v i - v j) ^ 2 =
      2 * (d : ℝ) * ∑ i, v i ^ 2 - 2 * (∑ i, v i) ^ 2 := by
    have : ∀ i, ∑ j, (v i - v j) ^ 2 =
        (d : ℝ) * v i ^ 2 - 2 * v i * ∑ j, v j + ∑ j, v j ^ 2 := by
      intro i
      have e : (fun j => (v i - v j) ^ 2) = fun j => (v i ^ 2 - 2 * v i * v j) + v j ^ 2 := by
        funext j; ring
      rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      simp
    rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_sub_distrib]
    have e1 : ∑ i, (d : ℝ) * v i ^ 2 = d * ∑ i, v i ^ 2 := by rw [mul_sum]
    have e2 : ∑ i, 2 * v i * ∑ j, v j = 2 * (∑ i, v i) * ∑ j, v j := by
      rw [← sum_mul, ← mul_sum]
    have e3 : ∑ _i : Fin d, ∑ j, v j ^ 2 = d * ∑ j, v j ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e1, e2, e3]; ring
  rw [h]
  field_simp

lemma var_mono_pairs (hd : 2 ≤ d) {v w : Fin d → ℝ} {k : ℝ}
    (h : ∀ i j, (v i - v j) ^ 2 ≤ k * (w i - w j) ^ 2) : var v ≤ k * var w := by
  rw [var_eq_pairs hd, var_eq_pairs hd, mul_div_assoc', mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun i _ => by rw [mul_sum]; exact sum_le_sum fun j _ => h i j

lemma var_smul (hd : 2 ≤ d) (κ : ℝ) (v : Fin d → ℝ) :
    var (fun i => κ * v i) = κ ^ 2 * var v := by
  rw [var_eq_pairs hd, var_eq_pairs hd, mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

/-! ### Chord slopes -/

lemma slope_le_d (hd : 2 ≤ d) (y : Fin d → ℝ) (i : Fin d) : AngularLoss.slope y i ≤ d := by
  unfold AngularLoss.slope
  have h1 : tanh (angF (lamC d) y) * tanh (y i) ≤ 1 := by
    have ha := abs_tanh_lt_one (angF (lamC d) y)
    have hb := abs_tanh_lt_one (y i)
    have := abs_mul (tanh (angF (lamC d) y)) (tanh (y i))
    have h2 : |tanh (angF (lamC d) y)| * |tanh (y i)| ≤ 1 :=
      mul_le_one₀ ha.le (abs_nonneg _) hb.le
    linarith [le_abs_self (tanh (angF (lamC d) y) * tanh (y i))]
  have := mul_le_mul_of_nonneg_left h1 (d_pos hd).le
  linarith

lemma secant_le_d (hd : 2 ≤ d) (y y' : Fin d → ℝ) (i : Fin d) : secant y y' i ≤ d := by
  have h := av_mono (slope_cont y y' i) (continuous_const (y := (d : ℝ)))
    (fun t _ => slope_le_d hd (move y y' t) i)
  rw [av_const] at h
  exact h

/-- S8.14(f): `b(z,z) = a(z)`. -/
lemma secant_self (z : Fin d → ℝ) (i : Fin d) : secant z z i = AngularLoss.slope z i := by
  have : ∀ t, move z z t = z := fun t => by
    funext j; rw [move_apply]; unfold diff; ring
  simp only [secant, this, av_const]

lemma slotAvg_secant (y y' : Fin d → ℝ) :
    slotAvg (secant y y') = av (fun t => slotAvg (AngularLoss.slope (move y y' t))) := by
  rw [av_slot (fun t i => AngularLoss.slope (move y y' t) i) (fun i => slope_cont y y' i)]
  rfl

/-- S8.3(c): `E_i b_i² ≤ 1 - c' B_0²`. -/
lemma secant_ms_le (hd : 2 ≤ d) {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') :
    slotAvg (fun i => secant y y' i ^ 2) ≤ 1 - cP d * B0sq y y' := by
  have h := secant_gap hd hy hy'
  unfold ms at h; unfold cP B0sq
  calc _ ≤ 1 - (energy y + energy y') / (6 * gapDen d) := h
    _ = _ := by ring

/-- S8.3(d): `E_i (b_i-1)² ≤ 4d² B_0²`. -/
lemma secant_dev_le (hd : 2 ≤ d) (y y' : Fin d → ℝ) :
    slotAvg (fun i => (secant y y' i - 1) ^ 2) ≤ 4 * (d : ℝ) ^ 2 * B0sq y y' :=
  secant_deviation hd y y'

/-- S8.3(e): `0 ≤ 1 - b̄ ≤ C_1 B_0²` (via the pointwise drift bound `slope_mean_drift`). -/
theorem mean_secant_bounds (hd : 2 ≤ d) (y y' : Fin d → ℝ) :
    0 ≤ 1 - slotAvg (secant y y') ∧ 1 - slotAvg (secant y y') ≤ C1 d * B0sq y y' := by
  rw [slotAvg_secant]
  have hc : Continuous (fun t => slotAvg (AngularLoss.slope (move y y' t))) :=
    slot_cont (fun t i => AngularLoss.slope (move y y' t) i) (fun i => slope_cont y y' i)
  constructor
  · have h := av_mono hc (continuous_const (y := (1 : ℝ)))
      (fun t _ => by linarith [(slope_mean_drift hd (move y y' t)).1])
    rw [av_const] at h; linarith
  · have h := av_mono (continuous_const (y := 1 - C1 d * B0sq y y')) hc
      (fun t ht => by
        have h1 := (slope_mean_drift hd (move y y' t)).2
        have h2 := move_energy y y' ht
        have h3 : 2 * (d : ℝ) * (5 * d + 4) * energy (move y y' t) ≤
            C1 d * B0sq y y' := by
          unfold C1 B0sq
          exact mul_le_mul_of_nonneg_left h2 (by have := d_pos hd; positivity)
        linarith)
    rw [av_const] at h; linarith

lemma energy_le_four (hd : 2 ≤ d) {y : Fin d → ℝ} (hy : Box y) : energy y ≤ 4 :=
  energy_box hd hy

lemma B0sq_le_eight (hd : 2 ≤ d) {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') :
    B0sq y y' ≤ 8 := by
  unfold B0sq; linarith [energy_box hd hy, energy_box hd hy']

lemma secant_nonneg' (hd : 2 ≤ d) {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') (i : Fin d) :
    0 ≤ secant y y' i := secant_nonneg hd hy hy' i

lemma slotAvg_secant_nonneg (hd : 2 ≤ d) {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') :
    0 ≤ slotAvg (secant y y') :=
  div_nonneg (sum_nonneg fun i _ => secant_nonneg hd hy hy' i) (Nat.cast_nonneg _)

/-! ### The lower angle `Y_min` and slope bounds on the box -/

/-- `Y_min = arsinh(√λ (cosh 2)^{-d})`. -/
def Ymin (d : ℕ) : ℝ := arsinh (√(lamC d) * ((cosh 2)⁻¹) ^ d)

lemma Ymin_pos (hd : 2 ≤ d) : 0 < Ymin d := by
  unfold Ymin
  apply arsinh_pos_iff.mpr
  have := sqrt_pos.mpr (lamC_pos hd)
  have := cosh_pos (2 : ℝ)
  positivity

lemma cosh_le_cosh_two {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) : cosh x ≤ cosh 2 := by
  rw [cosh_le_cosh, abs_of_nonneg hx.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact hx.2

lemma angF_ge_Ymin (hd : 2 ≤ d) {y : Fin d → ℝ} (hy : Box y) : Ymin d ≤ angF (lamC d) y := by
  unfold Ymin angF
  apply arsinh_le_arsinh.mpr
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [← Fin.prod_const]
  exact prod_le_prod (fun i _ => (inv_pos.mpr (cosh_pos 2)).le)
    (fun i _ => inv_anti₀ (cosh_pos _) (cosh_le_cosh_two (hy i)))

lemma tanh_nonneg' {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr hx) (cosh_pos _).le

lemma tanh_mono {x y : ℝ} (h : x ≤ y) : tanh x ≤ tanh y := by
  have hc1 := cosh_pos x
  have hc2 := cosh_pos y
  have he : sinh (y - x) = cosh x * cosh y * (tanh y - tanh x) := by
    rw [sinh_sub, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    field_simp
  have hs : 0 ≤ sinh (y - x) := sinh_nonneg_iff.mpr (by linarith)
  rw [he] at hs
  have := nonneg_of_mul_nonneg_right hs (mul_pos hc1 hc2)
  linarith

/-- `tanh x ≥ x/(1+x)` for `x ≥ 0`. -/
lemma tanh_ge_div (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ≤ tanh x := by
  have he : tanh x = (exp (2 * x) - 1) / (exp (2 * x) + 1) := by
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
    have h1 : exp (2 * x) = exp x * exp x := by rw [← exp_add]; ring_nf
    have h2 : exp (-x) = (exp x)⁻¹ := exp_neg x
    rw [h1, h2]
    have := exp_pos x
    field_simp
  rw [he, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [add_one_le_exp (2 * x)]

/-- `tanh x ≥ x/3` on `[0,2]`. -/
lemma tanh_ge_third {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) : x / 3 ≤ tanh x := by
  refine le_trans ?_ (tanh_ge_div x hx.1)
  rw [div_le_div_iff₀ (by norm_num) (by linarith [hx.1])]
  nlinarith [hx.1, hx.2]

/-- `c_b = d tanh(Y_min)/3`. -/
def cb (d : ℕ) : ℝ := d * tanh (Ymin d) / 3

lemma cb_pos (hd : 2 ≤ d) : 0 < cb d := by
  unfold cb; have := Warm.tanh_positive (Ymin_pos hd); have := d_pos hd; positivity

/-- `a_i(z) ≥ c_b z_i` on the box. -/
lemma slope_ge_lin (hd : 2 ≤ d) {z : Fin d → ℝ} (hz : Box z) (i : Fin d) :
    cb d * z i ≤ AngularLoss.slope z i := by
  unfold AngularLoss.slope cb
  have h1 : tanh (Ymin d) ≤ tanh (angF (lamC d) z) := tanh_mono (angF_ge_Ymin hd hz)
  have h2 := tanh_ge_third (hz i)
  have h3 : 0 ≤ tanh (Ymin d) := (Warm.tanh_positive (Ymin_pos hd)).le
  have h4 : 0 ≤ z i := (hz i).1
  have hd0 := (d_pos hd).le
  calc (d : ℝ) * tanh (Ymin d) / 3 * z i = (d * tanh (Ymin d)) * (z i / 3) := by ring
    _ ≤ (d * tanh (angF (lamC d) z)) * tanh (z i) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hd0) h2 (by positivity)
        (mul_nonneg hd0 (h3.trans h1))

/-- `b_i(y,y') ≥ c_b (y_i + y'_i)/2` on the box. -/
lemma secant_ge_lin (hd : 2 ≤ d) {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') (i : Fin d) :
    cb d * ((y i + y' i) / 2) ≤ secant y y' i := by
  have hlin : Continuous (fun t : ℝ => cb d * (y i + t * (y' i - y i))) :=
    continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
  have h := av_mono hlin (slope_cont y y' i)
    (fun t ht => by
      have := slope_ge_lin hd (move_box hy hy' ht) i
      rw [move_apply] at this; unfold diff at this; exact this)
  refine le_trans (le_of_eq ?_) h
  have e : (fun t : ℝ => cb d * (y i + t * (y' i - y i))) =
      fun t => cb d * y i + (cb d * (y' i - y i)) * t := by funext t; ring
  rw [e, av_add (f := fun _ => cb d * y i) (g := fun t => (cb d * (y' i - y i)) * t)
    continuous_const (continuous_const.mul continuous_id), av_const,
    av_mul (cb d * (y' i - y i)) (fun t => t)]
  have : av (fun t => t) = 1 / 2 := by unfold av; rw [integral_id]; norm_num
  rw [this]; ring

/-! ### S8.4: variance of the slopes -/

/-- `c_a = d² tanh²(Y_min)/cosh⁴ 2`. -/
def cA (d : ℕ) : ℝ := (d : ℝ) ^ 2 * tanh (Ymin d) ^ 2 / cosh 2 ^ 4

lemma cA_pos (hd : 2 ≤ d) : 0 < cA d := by
  unfold cA; have := Warm.tanh_positive (Ymin_pos hd); have := cosh_pos (2 : ℝ)
  have := d_pos hd; positivity

lemma slope_eq_smul (z : Fin d → ℝ) :
    AngularLoss.slope z = fun i => ((d : ℝ) * tanh (angF (lamC d) z)) * tanh (z i) := rfl

lemma tanh_sub_sq_ge {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    (x - y) ^ 2 ≤ cosh 2 ^ 4 * (tanh x - tanh y) ^ 2 := by
  have hc1 := cosh_pos x
  have hc2 := cosh_pos y
  have he : sinh (x - y) = cosh x * cosh y * (tanh x - tanh y) := by
    rw [sinh_sub, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    field_simp
  have h1 : |x - y| ≤ |sinh (x - y)| := by
    rcases le_total 0 (x - y) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (sinh_nonneg_iff.mpr h)]
      exact self_le_sinh_iff.mpr h
    · rw [abs_of_nonpos h, abs_of_nonpos (sinh_nonpos_iff.mpr h)]
      have := self_le_sinh_iff.mpr (neg_nonneg.mpr h)
      rw [sinh_neg] at this; linarith
  have h2 : |sinh (x - y)| ≤ cosh 2 ^ 2 * |tanh x - tanh y| := by
    rw [he, abs_mul, abs_mul, abs_of_pos hc1, abs_of_pos hc2, sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (cosh_le_cosh_two hx) (cosh_le_cosh_two hy) hc2.le (cosh_pos 2).le)
      (abs_nonneg _)
  have h3 := h1.trans h2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs, mul_pow, sq_abs, ← pow_mul] at h4
  exact h4

/-- S8.4 (upper): `Var_i a(z) ≤ d² Var_i z`. -/
theorem var_slope_le (hd : 2 ≤ d) (z : Fin d → ℝ) : var (AngularLoss.slope z) ≤ (d : ℝ) ^ 2 * var z := by
  rw [slope_eq_smul, var_smul hd]
  have hκ : ((d : ℝ) * tanh (angF (lamC d) z)) ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (tanh_sq_le_one _)
  have hv : var (fun i => tanh (z i)) ≤ 1 * var z :=
    var_mono_pairs hd fun i j => by rw [one_mul]; exact tanh_sq_dist _ _
  rw [one_mul] at hv
  exact mul_le_mul hκ hv (var_nonneg _) (sq_nonneg _)

/-- S8.4 (lower): `c_a Var_i z ≤ Var_i a(z)` on the box. -/
theorem var_slope_ge (hd : 2 ≤ d) {z : Fin d → ℝ} (hz : Box z) :
    cA d * var z ≤ var (AngularLoss.slope z) := by
  rw [slope_eq_smul, var_smul hd]
  have hc4 : 0 < cosh 2 ^ 4 := by have := cosh_pos (2 : ℝ); positivity
  have hv : var z ≤ cosh 2 ^ 4 * var (fun i => tanh (z i)) :=
    var_mono_pairs hd fun i j => tanh_sub_sq_ge (hz i) (hz j)
  have hκ : (d : ℝ) ^ 2 * tanh (Ymin d) ^ 2 ≤ ((d : ℝ) * tanh (angF (lamC d) z)) ^ 2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h0 := (Warm.tanh_positive (Ymin_pos hd)).le
    exact pow_le_pow_left₀ h0 (tanh_mono (angF_ge_Ymin hd hz)) 2
  unfold cA
  calc (d : ℝ) ^ 2 * tanh (Ymin d) ^ 2 / cosh 2 ^ 4 * var z
      ≤ (d : ℝ) ^ 2 * tanh (Ymin d) ^ 2 / cosh 2 ^ 4 *
          (cosh 2 ^ 4 * var (fun i => tanh (z i))) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (d : ℝ) ^ 2 * tanh (Ymin d) ^ 2 * var (fun i => tanh (z i)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hκ (var_nonneg _)

end CriticalCounting.Walks.Prop31.Sec8
